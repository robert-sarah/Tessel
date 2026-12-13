(* interp.ml — Tessel runtime: evaluator, kernels with schedules,
   algebraic-effect handlers, structured concurrency, comptime. *)

open Ast
open Value

(* ------------------------------------------------------------------ *)
(* Control flow                                                       *)
(* ------------------------------------------------------------------ *)

exception TPanic of string
exception TReturn of value
exception TBreak of value option
exception TContinue

type _ Effect.t += TOp : string * value list -> value Effect.t

(* ------------------------------------------------------------------ *)
(* Scopes                                                             *)
(* ------------------------------------------------------------------ *)

type scope = {
  vals : (string, value) Hashtbl.t;
  parent : scope option;
}

let new_scope ?parent () = { vals = Hashtbl.create 16; parent }

let rec lookup (sc : scope) (name : string) : value option =
  match Hashtbl.find_opt sc.vals name with
  | Some v -> Some v
  | None -> (match sc.parent with Some p -> lookup p name | None -> None)

let rec lookup_mut (sc : scope) (name : string) : (string, value) Hashtbl.t option =
  if Hashtbl.mem sc.vals name then Some sc.vals
  else match sc.parent with
    | Some p -> lookup_mut p name
    | None -> None

let bind (sc : scope) name v = Hashtbl.replace sc.vals name v

let flatten_scope (sc : scope) : (string, value) Hashtbl.t =
  let tbl = Hashtbl.create 32 in
  let rec go s =
    Hashtbl.iter (fun k v -> if not (Hashtbl.mem tbl k) then Hashtbl.replace tbl k v) s.vals;
    match s.parent with Some p -> go p | None -> ()
  in
  go sc;
  tbl

(* ------------------------------------------------------------------ *)
(* Program tables                                                     *)
(* ------------------------------------------------------------------ *)

type fundef = { fd_kind : fnkind; fd_decl : fn_decl; fd_body : block; fd_async : bool }

let funcs : (string, fundef) Hashtbl.t = Hashtbl.create 64
let consts : (string, value) Hashtbl.t = Hashtbl.create 32
let variants_rt : (string, string) Hashtbl.t = Hashtbl.create 64   (* variant -> enum *)
let effect_ops : (string, string) Hashtbl.t = Hashtbl.create 16    (* op -> effect *)
let schedules : (string, sched_clause list) Hashtbl.t = Hashtbl.create 8
let pipelines : (string, string list) Hashtbl.t = Hashtbl.create 8

let is_effect_op name = Hashtbl.mem effect_ops name

(* register top-level items of a module *)
let register ?(prefix = "") (items : item list) : unit =
  let qname n = if prefix = "" then n else prefix ^ "::" ^ n in
  List.iter
    (fun (it : item) ->
      match it.it with
      | DeclFn (kind, d, body) ->
          Hashtbl.replace funcs (qname d.fname)
            { fd_kind = kind; fd_decl = d; fd_body = body; fd_async = d.fasync }
      | DeclEnum (name, _, variants) ->
          List.iter (fun v -> Hashtbl.replace variants_rt v.vd_name (qname name)) variants
      | DeclEffect (name, ops) ->
          List.iter (fun op -> Hashtbl.replace effect_ops op.es_name name) ops
      | DeclPipeline (name, _, steps) ->
          Hashtbl.replace pipelines (qname name) steps
      | DeclSchedule (name, clauses) ->
          let prev = try Hashtbl.find schedules name with Not_found -> [] in
          Hashtbl.replace schedules name (prev @ clauses)
      | DeclConst (name, _, _) ->
          Hashtbl.replace consts (qname name) VUnit  (* evaluated later *)
      | DeclImpl (trait, ty, items) ->
          let ty_name =
            match ty with
            | TName (p, _) -> List.hd (List.rev p)
            | TStr -> "String"
            | _ -> "Self"
          in
          List.iter
            (function
              | IIMethod (_, d, body) ->
                  Hashtbl.replace funcs (ty_name ^ "::" ^ d.fname)
                    { fd_kind = FKFn; fd_decl = d; fd_body = body; fd_async = d.fasync };
                  (match trait with
                   | Some tpath ->
                       let tname = String.concat "::" tpath in
                       Hashtbl.replace funcs (tname ^ "::" ^ ty_name ^ "::" ^ d.fname)
                         { fd_kind = FKFn; fd_decl = d; fd_body = body; fd_async = d.fasync }
                   | None -> ())
              | _ -> ())
            items
      | _ -> ())
    items

(* ------------------------------------------------------------------ *)
(* Evaluation context                                                 *)
(* ------------------------------------------------------------------ *)

type tctx = {
  comptime : bool;
  mutable boundary : string option;        (* active kernel boundary policy *)
  mutable spawns : Thread.t list ref list;  (* structured concurrency stack *)
  mutable no_bounds : bool;                (* inside unsafe { } *)
  mutable depth : int;
}

let create_ctx () =
  { comptime = false; boundary = None; spawns = []; no_bounds = false; depth = 0 }

(* ------------------------------------------------------------------ *)
(* Value helpers                                                      *)
(* ------------------------------------------------------------------ *)

let zero_of_tensor (t : tensor) : value =
  match t.tdata with
  | TFloats _ -> VFloat (0.0, Ast.NF32)
  | TInts _ -> VInt (0L, Ast.NI32)
  | TBools _ -> VBool false
  | TChars _ -> VChar 0

let apply_boundary (policy : string) (i : int) (n : int) : int option =
  if i >= 0 && i < n then Some i
  else
    match policy with
    | "clamp" -> Some (max 0 (min (n - 1) i))
    | "wrap" ->
        let m = ((i mod n) + n) mod n in
        Some m
    | "reflect" ->
        if n = 1 then Some 0
        else begin
          let period = 2 * n - 2 in
          let m = ((i mod period) + period) mod period in
          Some (if m < n then m else period - m)
        end
    | "zero_pad" -> None
    | _ -> Some (max 0 (min (n - 1) i))

(* ------------------------------------------------------------------ *)
(* Numbers                                                            *)
(* ------------------------------------------------------------------ *)

let is_float_v = function VFloat _ -> true | _ -> false

let num_kind_of = function
  | VInt (_, k) -> k
  | VFloat (_, k) -> k
  | _ -> Ast.NI32

let arith (op : binop) (a : value) (b : value) : value =
  match a, b with
  | VInt (x, kx), VInt (y, ky) ->
      let k = if kx = Ast.NUsize then ky else kx in
      (match op with
       | Add -> VInt (Int64.add x y, k)
       | Sub -> VInt (Int64.sub x y, k)
       | Mul -> VInt (Int64.mul x y, k)
       | Div -> if y = 0L then raise (TPanic "division by zero") else VInt (Int64.div x y, k)
       | Mod -> if y = 0L then raise (TPanic "division by zero") else VInt (Int64.rem x y, k)
       | Pow -> VInt (Int64.of_float (Float.pow (Int64.to_float x) (Int64.to_float y)), k)
       | BitAnd -> VInt (Int64.logand x y, k)
       | BitOr -> VInt (Int64.logor x y, k)
       | BitXor -> VInt (Int64.logxor x y, k)
       | Shl -> VInt (Int64.shift_left x (Int64.to_int y), k)
       | Shr -> VInt (Int64.shift_right_logical x (Int64.to_int y), k)
       | _ -> raise (TPanic "invalid integer operation"))
  | VChar c, VInt (y, _) | VInt (y, _), VChar c ->
      let x = Int64.of_int c in
      (match op with
       | Add -> VChar (Int64.to_int (Int64.add x y))
       | Sub -> VChar (Int64.to_int (Int64.sub x y))
       | _ -> raise (TPanic "invalid char operation"))
  | _ ->
      let x = float_of_value a and y = float_of_value b in
      let k = match a, b with VFloat (_, k), _ -> k | _, VFloat (_, k) -> k | _ -> Ast.NF64 in
      (match op with
       | Add -> VFloat (x +. y, k)
       | Sub -> VFloat (x -. y, k)
       | Mul -> VFloat (x *. y, k)
       | Div -> if y = 0.0 then raise (TPanic "division by zero") else VFloat (x /. y, k)
       | Mod -> VFloat (mod_float x y, k)
       | Pow -> VFloat (Float.pow x y, k)
       | _ -> raise (TPanic "invalid float operation"))

let compare_values (op : binop) (a : value) (b : value) : value =
  let c =
    match a, b with
    | VInt (x, _), VInt (y, _) -> Int64.compare x y
    | VFloat (x, _), VFloat (y, _) -> Float.compare x y
    | VInt (x, _), VFloat (y, _) -> Float.compare (Int64.to_float x) y
    | VFloat (x, _), VInt (y, _) -> Float.compare x (Int64.to_float y)
    | VStr x, VStr y -> String.compare x y
    | VChar x, VChar y -> Int.compare x y
    | VBool x, VBool y -> Bool.compare x y
    | _ -> compare a b
  in
  VBool (match op with
    | Eq -> value_equal a b
    | Ne -> not (value_equal a b)
    | Lt -> c < 0
    | Le -> c <= 0
    | Gt -> c > 0
    | Ge -> c >= 0
    | _ -> false)

(* ------------------------------------------------------------------ *)
(* Iteration                                                          *)
(* ------------------------------------------------------------------ *)

let iter_values (v : value) : value list =
  match v with
  | VRange (VInt (lo, _), VInt (hi, _)) ->
      let acc = ref [] in
      let i = ref (Int64.to_int hi - 1) in
      while !i >= Int64.to_int lo do acc := VInt (Int64.of_int !i, Ast.NUsize) :: !acc; decr i done;
      !acc
  | VRange (a, b) ->
      let lo = int_of_value a and hi = int_of_value b in
      List.init (hi - lo) (fun i -> VInt (Int64.of_int (lo + i), Ast.NUsize))
  | VArray a -> Array.to_list a
  | VVec v -> vec_to_list v
  | VDeque v -> vec_to_list v
  | VSeq vs -> vs
  | VTensor t ->
      let k = tensor_numel t in
      List.init k (fun i -> tensor_get_value t i)
  | VStr s ->
      List.init (String.length s) (fun i -> VChar (Char.code s.[i]))
  | VMap m -> Hashtbl.fold (fun k _ acc -> k :: acc) m []
  | VBMap m -> List.map fst !m
  | VSet s -> Hashtbl.fold (fun k _ acc -> k :: acc) s []
  | VBSet s -> !s
  | _ -> raise (TPanic "value is not iterable")

(* ------------------------------------------------------------------ *)
(* Pattern matching                                                   *)
(* ------------------------------------------------------------------ *)

let rec match_pat (sc : scope) (pat : pat) (v : value) : bool =
  match pat.p, v with
  | PWild, _ -> true
  | PVar x, v -> bind sc x v; true
  | PUnit, VUnit -> true
  | PBool b, VBool b2 -> b = b2
  | PInt n, VInt (m, _) -> n = m
  | PInt n, VFloat (f, _) -> Int64.to_float n = f
  | PFloat f, VFloat (g, _) -> f = g
  | PFloat f, VInt (n, _) -> f = Int64.to_float n
  | PChar c, VChar d -> c = d
  | PStr s, VStr t -> s = t
  | PTuple ps, VTuple vs when List.length ps = List.length vs ->
      List.for_all2 (match_pat sc) ps vs
  | PArray ps, VArray vs when List.length ps = Array.length vs ->
      List.for_all2 (match_pat sc) ps (Array.to_list vs)
  | PArray ps, VVec v when List.length ps = v.vlen ->
      List.for_all2 (match_pat sc) ps (vec_to_list v)
  | PStruct (_, fields), VStruct (_, vfields) ->
      List.for_all
        (fun (fname, fpat) ->
          match List.assoc_opt fname !vfields with
          | Some fv -> match_pat sc fpat fv
          | None -> false)
        fields
  | PCtor (path, args), VEnum (_, name2, vargs) ->
      let name = List.hd (List.rev path) in
      if name = name2 && List.length args = List.length vargs then
        List.for_all2 (match_pat sc) args vargs
      else false
  | PRange (lo, hi), v ->
      let a = int_of_value (const_value_of lo) and b = int_of_value (const_value_of hi) in
      (match v with
       | VInt (n, _) -> Int64.to_int n >= a && Int64.to_int n <= b
       | VFloat (f, _) -> int_of_float f >= a && int_of_float f <= b
       | VChar c -> c >= a && c <= b
       | _ -> false)
  | POr (a, b), v ->
      (* try first alternative in a copy of the bindings *)
      let saved = Hashtbl.copy sc.vals in
      if match_pat sc a v then true
      else begin
        Hashtbl.reset sc.vals;
        Hashtbl.iter (fun k x -> Hashtbl.replace sc.vals k x) saved;
        match_pat sc b v
      end
  | _ -> false

and const_value_of (e : expr) : value =
  match e.e with
  | EInt (n, _) -> VInt (n, Ast.NI32)
  | EFloat (f, _) -> VFloat (f, Ast.NF64)
  | EChar c -> VChar c
  | _ -> raise (TPanic "range bounds must be constants")

(* ------------------------------------------------------------------ *)
(* Lvalues                                                            *)
(* ------------------------------------------------------------------ *)

let rec place_get ctx (sc : scope) (e : expr) : value =
  match e.e with
  | EVar v ->
      (match lookup sc v with
       | Some x -> x
       | None -> (match Hashtbl.find_opt consts v with
           | Some x -> x
           | None -> raise (TPanic (Printf.sprintf "unknown name '%s'" v))))
  | EIndex (recv, idxs) ->
      let r = eval ctx sc recv in
      index_get ctx r (List.map (eval ctx sc) idxs)
  | EField (recv, f) ->
      (match eval ctx sc recv with
       | VStruct (_, fields) ->
           (match List.assoc_opt f !fields with
            | Some v -> v
            | None -> raise (TPanic (Printf.sprintf "no field '%s'" f)))
       | _ -> raise (TPanic "field access on non-struct"))
  | _ -> eval ctx sc e

and place_set ctx (sc : scope) (e : expr) (v : value) : unit =
  match e.e with
  | EVar name ->
      (match lookup_mut sc name with
       | Some tbl -> Hashtbl.replace tbl name v
       | None -> Hashtbl.replace consts name v)
  | EIndex (recv, idxs) ->
      let r = eval ctx sc recv in
      index_set ctx r (List.map (eval ctx sc) idxs) v
  | EField (recv, f) ->
      let rv = eval ctx sc recv in
      (match rv with
       | VStruct (_n, fields) ->
           fields := List.map (fun (k, x) -> if k = f then (k, v) else (k, x)) !fields
       | _ -> raise (TPanic "field assignment on non-struct"))
  | _ -> raise (TPanic "invalid assignment target")

and index_get ctx (r : value) (idxs : value list) : value =
  match r with
  | VTensor t ->
      let dims = t.tdims in
      let nd = Array.length dims in
      if List.length idxs > nd then raise (TPanic "too many indices");
      let policy = ctx.boundary in
      let coords = Array.make nd 0 in
      let keep = Array.make nd true in
      let tile_dims = ref [] in
      List.iteri
        (fun i iv ->
          match iv with
          | VTile (start, size) ->
              coords.(i) <- start;
              tile_dims := (i, size) :: !tile_dims
          | v ->
              let c = int_of_value v in
              let c =
                match policy with
                | Some p ->
                    (match apply_boundary p c dims.(i) with
                     | Some c -> c
                     | None -> raise Exit)
                | None ->
                    if c < 0 || c >= dims.(i) then
                      raise (TPanic (Printf.sprintf "index %d out of bounds (dim %d = %d)" c i dims.(i)));
                    c
              in
              coords.(i) <- c;
              keep.(i) <- false)
        idxs;
      (try
         if !tile_dims = [] then begin
           let strides = tensor_strides dims in
           let flat = ref 0 in
           for i = 0 to nd - 1 do flat := !flat + coords.(i) * strides.(i) done;
           tensor_get_value t !flat
         end
         else begin
           (* tile slice: copy the selected region *)
           let out_dims =
             Array.of_list
               (List.filteri (fun i _ -> keep.(i)) (Array.to_list dims)
                |> fun l -> l)
           in
           let sizes = List.rev !tile_dims in
           let out_dims =
             Array.mapi (fun i d -> (match List.assoc_opt i (List.map (fun (i, s) -> (i, s)) sizes) with
                 | Some s -> min s (d - coords.(i))
                 | None -> d))
               (Array.of_list (List.filteri (fun i _ -> keep.(i)) (Array.to_list dims)))
           in
           ignore out_dims;
           let kept = ref [] in
           for i = 0 to nd - 1 do if keep.(i) then kept := i :: !kept done;
           let kept = Array.of_list (List.rev !kept) in
           let od = Array.map (fun i ->
               match List.assoc_opt i (List.map (fun (i, s) -> (i, s)) sizes) with
               | Some s -> min s (dims.(i) - coords.(i))
               | None -> dims.(i)) kept
           in
           let out = tensor_make t.tdata od in
           let total = tensor_numel out in
           let o_strides = tensor_strides od in
           let i_strides = tensor_strides dims in
           for o = 0 to total - 1 do
             let oc = Array.make (Array.length kept) 0 in
             for k = 0 to Array.length kept - 1 do
               oc.(k) <- (o / o_strides.(k)) mod od.(k)
             done;
             let flat = ref 0 in
             for k = 0 to Array.length kept - 1 do
               flat := !flat + (coords.(kept.(k)) + oc.(k)) * i_strides.(kept.(k))
             done;
             tensor_set_value out o (tensor_get_value t !flat)
           done;
           VTensor out
         end
       with Exit -> zero_of_tensor t)
  | VArray a ->
      let i = int_of_value (List.hd idxs) in
      if i < 0 || i >= Array.length a then
        (match ctx.boundary with
         | Some "zero_pad" -> VInt (0L, Ast.NI32)
         | Some p -> a.(Option.get (apply_boundary p i (Array.length a)))
         | None -> raise (TPanic "index out of bounds"))
      else a.(i)
  | VVec v ->
      let i = int_of_value (List.hd idxs) in
      (match vec_get v i with
       | Some x -> x
       | None -> raise (TPanic "index out of bounds"))
  | VDeque v ->
      let i = int_of_value (List.hd idxs) in
      (match vec_get v i with Some x -> x | None -> raise (TPanic "index out of bounds"))
  | VStr s ->
      let i = int_of_value (List.hd idxs) in
      if i < 0 || i >= String.length s then raise (TPanic "index out of bounds")
      else VChar (Char.code s.[i])
  | VTuple ts ->
      let i = int_of_value (List.hd idxs) in
      (try List.nth ts i with _ -> raise (TPanic "tuple index out of bounds"))
  | _ -> raise (TPanic "value cannot be indexed")

and index_set ctx (r : value) (idxs : value list) (v : value) : unit =
  match r with
  | VTensor t ->
      let dims = t.tdims in
      let nd = Array.length dims in
      let strides = tensor_strides dims in
      let flat = ref 0 in
      List.iteri
        (fun i iv ->
          let c = int_of_value iv in
          if c < 0 || c >= dims.(i) then raise (TPanic "index out of bounds");
          flat := !flat + c * strides.(i))
        idxs;
      tensor_set_value t !flat v
  | VArray a -> a.(int_of_value (List.hd idxs)) <- v
  | VVec vec -> vec_set vec (int_of_value (List.hd idxs)) v
  | VDeque vec -> vec_set vec (int_of_value (List.hd idxs)) v
  | _ -> raise (TPanic "value cannot be indexed")

(* ------------------------------------------------------------------ *)
(* Function calls                                                     *)
(* ------------------------------------------------------------------ *)

and builtin_candidates name =
  let parts = String.split_on_char ':' name in
  let short = List.hd (List.rev parts) in
  let prefixes = [ ""; "std::"; "std::io::"; "std::fs::"; "std::net::"; "std::math::";
                   "std::thread::"; "std::time::"; "std::process::"; "std::tensor::";
                   "std::sync::"; "tensor::"; "math::"; "io::"; "fs::"; "net::";
                   "thread::"; "time::"; "process::" ] in
  let s = ref [ name; short ] in
  List.iter (fun pre -> s := (pre ^ name) :: (pre ^ short) :: !s) prefixes;
  !s

and call_by_name ctx (sc : scope) (name : string) (args : value list) : value =
  (* 1. local closures *)
  match lookup sc name with
  | Some (VClosure c) -> apply_closure ctx c args
  | Some (VCont k) -> (match args with [ v ] -> k v | _ -> raise (TPanic "continuation takes 1 argument"))
  | Some (VBuiltin _) | Some (VFuture _) | Some _ | None ->
      (* 2. enum constructors *)
      if Hashtbl.mem variants_rt name then begin
        let enum = Hashtbl.find variants_rt name in
        VEnum ([ enum ], name, args)
      end
      else if Hashtbl.mem funcs name then
        call_function ctx name (Hashtbl.find funcs name) args
      else if Hashtbl.mem pipelines name then
        call_pipeline ctx sc name args
      else begin
        (* 3. builtins *)
        let rec try_builtins = function
          | [] ->
              (* 4. effect operations *)
              if Hashtbl.mem effect_ops name then
                Effect.perform (TOp (name, args))
              else begin
                (* module-qualified user functions: try each prefix with the given name *)
                let rec try_user = function
                  | [] -> raise (TPanic (Printf.sprintf "unknown function '%s'" name))
                  | c :: rest ->
                      let full = c in
                      if Hashtbl.mem funcs full then call_function ctx full (Hashtbl.find funcs full) args
                      else try_user rest
                in
                try_user (builtin_candidates name)
              end
          | c :: rest ->
              match Builtins.invoke c args with
              | Some v -> v
              | None -> try_builtins rest
        in
        try_builtins (builtin_candidates name)
      end

and call_function ctx (name : string) (fd : fundef) (args : value list) : value =
  if fd.fd_async then begin
    (* async functions return a future; execution happens at .await *)
    let cenv = Hashtbl.create 8 in
    List.iter2 (fun (prm : param) v ->
      match prm.pname.p with
      | PVar x -> Hashtbl.replace cenv x v
      | _ -> ()) fd.fd_decl.fparams args;
    VFuture { cname = name; cparams = []; cbody = fd.fd_body; cenv }
  end
  else if fd.fd_kind = FKKernel then
    call_kernel ctx name fd args
  else begin
    let sc = new_scope () in
    bind_params sc fd.fd_decl.fparams args;
    if ctx.depth > 512 then raise (TPanic "stack overflow (recursion too deep)");
    let ctx = { ctx with depth = ctx.depth + 1 } in
    (try eval_block ctx sc fd.fd_body with TReturn v -> v)
  end

and bind_params (sc : scope) (params : param list) (args : value list) : unit =
  List.iter2
    (fun (prm : param) v ->
      match prm.pname with
      | { p = PVar x; _ } -> bind sc x v
      | p -> ignore (match_pat sc p v))
    params args

and apply_closure ctx (c : vclosure) (args : value list) : value =
  let sc = new_scope ~parent:{ vals = c.cenv; parent = None } () in
  if c.cparams <> [] then bind_params
      sc
      (List.map (fun n -> { pname = { p = PVar n; span = Span.dummy };
                            pty = TUnit; pown = None }) c.cparams)
      args;
  if ctx.depth > 512 then raise (TPanic "stack overflow (recursion too deep)");
  (try eval_block ctx sc c.cbody with TReturn v -> v)

and call_pipeline ctx (sc : scope) (name : string) (args : value list) : value =
  let steps = Hashtbl.find pipelines name in
  let v = ref (match args with [ a ] -> a | _ -> raise (TPanic "pipeline takes one argument")) in
  List.iter (fun step -> v := call_by_name ctx sc step [ !v ]) steps;
  !v

(* ------------------------------------------------------------------ *)
(* Kernels with schedules                                             *)
(* ------------------------------------------------------------------ *)

and sched_field (clauses : sched_clause list) (kernel : string) : sched_clause option =
  let by_name =
    List.find_opt (fun c -> c.sc_step = Some kernel) clauses
  in
  match by_name with
  | Some c -> Some c
  | None -> List.find_opt (fun c -> c.sc_step = None) clauses

and find_schedule (ctx : tctx) (kernel : string) : sched_clause =
  ignore ctx;
  let global = try Hashtbl.find schedules kernel with Not_found -> [] in
  match sched_field global kernel with
  | Some c -> c
  | None -> { sc_step = Some kernel; sc_target = SCPU; sc_fields = [] }

and sched_int fields name default =
  match List.assoc_opt name fields with
  | Some (SVInt n) -> n
  | _ -> default

and sched_ident fields name default =
  match List.assoc_opt name fields with
  | Some (SVIdent s) -> s
  | _ -> default

and sched_bool fields name default =
  match List.assoc_opt name fields with
  | Some (SVBool b) -> b
  | _ -> default

and sched_tile fields (rank : int) (dims : int array) : int array =
  match List.assoc_opt "tile" fields with
  | Some (SVTuple ns) ->
      let t = Array.make rank 1 in
      List.iteri (fun i v -> if i < rank then match v with SVInt n -> t.(i) <- n | _ -> ()) ns;
      Array.mapi (fun i n -> min n dims.(i)) t
  | Some (SVInt n) ->
      let t = Array.make rank n in
      Array.mapi (fun i n -> min n dims.(i)) t
  | _ -> Array.copy dims

(* grid iteration order: row_major | column_major | hilbert | morton *)
and grid_order (gdims : int array) (order : string) : int array list =
  let total = Array.fold_left ( * ) 1 gdims in
  let rank = Array.length gdims in
  let coords_of_linear i =
    let c = Array.make rank 0 in
    let x = ref i in
    for k = rank - 1 downto 0 do
      c.(k) <- !x mod gdims.(k);
      x := !x / gdims.(k)
    done;
    c
  in
  match order, rank with
  | "column_major", _ ->
      List.init total (fun i ->
        let c = Array.make rank 0 in
        let x = ref i in
        for k = 0 to rank - 1 do
          c.(k) <- !x mod gdims.(k);
          x := !x / gdims.(k)
        done;
        c)
  | ("hilbert" | "morton"), 2 ->
      let g0 = gdims.(0) and g1 = gdims.(1) in
      let n = max g0 g1 in
      let side = ref 1 in
      while !side < n do side := !side * 2 done;
      let coords = ref [] in
      let max_i = !side * !side in
      (if order = "morton" then begin
         for i = 0 to max_i - 1 do
           let x = ref 0 and y = ref 0 and t = ref i in
           let b = ref 0 in
           while !t > 0 do
             x := !x lor ((!t land 1) lsl !b);
             y := !y lor (((!t lsr 1) land 1) lsl !b);
             t := !t lsr 2;
             incr b
           done;
           if !x < g1 && !y < g0 then coords := [| !y; !x |] :: !coords
         done;
         List.rev !coords
       end
       else begin
         (* Hilbert curve d2xy *)
         let dist = ref 0 in
         while !dist < max_i do
           let x = ref 0 and y = ref 0 and t = ref !dist in
           let s = ref 1 in
           while !s < !side do
             let rx = (!t lsr 1) land 1 in
             let ry = (!t lxor rx) land 1 in
             (if ry = 0 then begin
                if rx = 1 then begin x := !s - 1 - !x; y := !s - 1 - !y end;
                let tmp = !x in x := !y; y := tmp
              end);
             x := !x + rx * !s;
             y := !y + ry * !s;
             t := !t lsr 2;
             s := !s * 2
           done;
           if !x < g1 && !y < g0 then coords := [| !y; !x |] :: !coords;
           incr dist
         done;
         List.rev !coords
       end)
  | _ ->
      List.init total coords_of_linear

and call_kernel ctx (name : string) (fd : fundef) (args : value list) : value =
  let sc = new_scope () in
  bind_params sc fd.fd_decl.fparams args;
  (* resolve output dimensions from argument tensors *)
  let dim_env = Hashtbl.create 8 in
  List.iter2
    (fun (prm : param) v ->
      match strip_ty prm.pty, v with
      | TTensor (_, dims), VTensor t ->
          List.iter2
            (fun d actual ->
              match d with
              | DVar n -> if not (Hashtbl.mem dim_env n) then Hashtbl.replace dim_env n actual
              | DImm _ -> ())
            dims (Array.to_list t.tdims)
      | _ -> ())
    fd.fd_decl.fparams args;
  let out_dims =
    match strip_ty fd.fd_decl.fret with
    | TTensor (_, dims) ->
        Array.of_list
          (List.map
             (fun d ->
               match d with
               | DImm n -> n
               | DVar v -> (try Hashtbl.find dim_env v with Not_found -> 1))
             dims)
    | _ -> [| 1 |]
  in
  let out = tensor_make (TFloats [||]) out_dims in
  bind sc "out" (VTensor out);
  let rank = Array.length out_dims in
  (* schedule *)
  let clause = find_schedule ctx name in
  let fields = clause.sc_fields in
  let target = sched_ident fields "target" (match clause.sc_target with
    | SCPU -> "cpu" | SGPU -> "cuda" | SIdent s -> s) in
  (match target with
   | "cpu" | "wasm" -> ()
   | t when List.mem t [ "cuda"; "vulkan"; "metal" ] ->
       raise (TPanic (Printf.sprintf
         "E-SCHED-001: target %s is not available in this build (no GPU backend)" t))
   | _ -> ());
  let boundary = sched_ident fields "boundary" "" in
  ctx.boundary <- (if boundary = "" then None else Some boundary);
  let order = sched_ident fields "order" "row_major" in
  let vectorize = sched_int fields "vectorize" 1 in
  let parallel = sched_ident fields "parallelize" "none" in
  let result =
    match fd.fd_body with
    | SExpr { e = EAssign ({ e = EIndex ({ e = EVar "out" }, idxs); _ }, rhs); _ } :: rest
      when idxs <> []
           && List.length idxs = rank
           && List.for_all (fun i -> match i.e with EVar _ -> true | _ -> false) idxs ->
        let idx_names =
          Array.of_list (List.map (fun i -> match i.e with EVar v -> v | _ -> "?") idxs)
        in
        (* bind index vars *)
        Array.iter (fun v -> bind sc v (VInt (0L, Ast.NUsize))) idx_names;
        let tiles = sched_tile fields rank out_dims in
        let gdims = Array.mapi (fun i d -> (d + tiles.(i) - 1) / tiles.(i)) out_dims in
        let grid = grid_order gdims order in
        let run_tile (origin : int array) =
          let extent =
            Array.mapi (fun i o -> min tiles.(i) (out_dims.(i) - o)) origin
          in
          let total = Array.fold_left ( * ) 1 extent in
          let strides = tensor_strides extent in
          let out_strides = tensor_strides out_dims in
          (* vectorized: innermost dimension processed in lane groups *)
          let vwidth = max 1 vectorize in
          let chunk_total = total in
          for linear = 0 to chunk_total - 1 do
            ignore (linear / vwidth);   (* lane grouping (vector width scheduling) *)
            let coord = Array.make rank 0 in
            for k = 0 to rank - 1 do
              coord.(k) <- (linear / strides.(k)) mod extent.(k)
            done;
            for k = 0 to rank - 1 do
              bind sc idx_names.(k) (VInt (Int64.of_int (origin.(k) + coord.(k)), Ast.NUsize))
            done;
            let v = eval ctx sc rhs in
            let flat = ref 0 in
            for k = 0 to rank - 1 do
              flat := !flat + (origin.(k) + coord.(k)) * out_strides.(k)
            done;
            tensor_set_value out !flat v
          done
        in
        (match parallel with
         | "threads" | "auto" when List.length grid > 1 ->
             let nthreads = min 8 (List.length grid) in
             let buckets = Array.make nthreads [] in
             List.iteri (fun i t ->
               let b = i mod nthreads in
               buckets.(b) <- t :: buckets.(b)) grid;
             let threads =
               Array.map
                 (fun bucket ->
                   Thread.create (fun () -> List.iter run_tile (List.rev bucket)) ())
                 buckets
             in
             Array.iter Thread.join threads
         | _ -> List.iter run_tile grid);
        ignore rest;
        VTensor out
    | body ->
        (* general kernel body with explicit loops / writes *)
        ignore (eval_block ctx sc body);
        VTensor out
  in
  ctx.boundary <- None;
  result

and strip_ty (t : ty) : ty =
  match t with
  | TOwned t | TBorrow t | TMut t -> strip_ty t
  | t -> t

(* ------------------------------------------------------------------ *)
(* Evaluation                                                         *)
(* ------------------------------------------------------------------ *)

and eval ctx (sc : scope) (e : expr) : value =
  match e.e with
  | EInt (n, k) -> VInt (n, (match k with Some k -> k | None -> Ast.NI32))
  | EFloat (f, k) -> VFloat (f, (match k with Some k -> k | None -> Ast.NF64))
  | EBool b -> VBool b
  | EChar c -> VChar c
  | EUnit -> VUnit
  | EStr (parts, holes) ->
      let buf = Buffer.create 32 in
      (match holes with
       | [] -> Buffer.add_string buf (List.hd parts)
       | _ ->
           let rec zip ps hs =
             match ps, hs with
             | p :: ps, h :: hs ->
                 Buffer.add_string buf p;
                 Buffer.add_string buf (flat_string_of_value (eval ctx sc h));
                 zip ps hs
             | [ last ], [] -> Buffer.add_string buf last
             | _ -> ()
           in
           zip parts holes);
      VStr (Buffer.contents buf)
  | EArray es -> VArray (Array.of_list (List.map (eval ctx sc) es))
  | ERepeat (v, n) ->
      let x = eval ctx sc v in
      let k = int_of_value (eval ctx sc n) in
      VArray (Array.make k x)
  | ETuple es -> VTuple (List.map (eval ctx sc) es)
  | EVar v ->
      (match lookup sc v with
       | Some x -> x
       | None ->
           (match Hashtbl.find_opt consts v with
            | Some x -> x
            | None ->
                if Hashtbl.mem variants_rt v then
                  VEnum ([ Hashtbl.find variants_rt v ], v, [])
                else if Hashtbl.mem funcs v then begin
                  let fd = Hashtbl.find funcs v in
                  VClosure { cname = v; cparams =
                    (match fd.fd_kind with
                     | _ -> List.filter_map (fun (p : param) ->
                         match p.pname.p with PVar x -> Some x | _ -> None) fd.fd_decl.fparams);
                    cbody = fd.fd_body; cenv = Hashtbl.create 1 }
                end
                else raise (TPanic (Printf.sprintf "unknown name '%s'" v))))
  | EPath path ->
      let name = String.concat "::" path in
      (match lookup sc name with
       | Some x -> x
       | None ->
           if Hashtbl.mem variants_rt (List.hd (List.rev path)) then
             VEnum ([ Hashtbl.find variants_rt (List.hd (List.rev path)) ], List.hd (List.rev path), [])
           else if Hashtbl.mem funcs name then begin
             let fd = Hashtbl.find funcs name in
             VClosure { cname = name;
                        cparams = List.filter_map (fun (p : param) ->
                          match p.pname.p with PVar x -> Some x | _ -> None) fd.fd_decl.fparams;
                        cbody = fd.fd_body; cenv = Hashtbl.create 1 }
           end
           else VBuiltin name)
  | ETyApp (f, _) -> eval ctx sc f
  | EBinop (op, a, b) ->
      (match op with
       | And -> if truthy (eval ctx sc a) then eval ctx sc b else VBool false
       | Or -> if truthy (eval ctx sc a) then VBool true else eval ctx sc b
       | _ ->
           let va = eval ctx sc a in
           let vb = eval ctx sc b in
           (match va, vb with
            | VTensor _, _ | _, VTensor _ ->
                let s = binop_to_string op in
                Builtins.tensor_binop s va vb
            | VStr x, VStr y when op = Add -> VStr (x ^ y)
            | VStr x, y when op = Add -> VStr (x ^ flat_string_of_value y)
            | x, VStr y when op = Add -> VStr (flat_string_of_value x ^ y)
            | _ ->
                (match op with
                 | Add | Sub | Mul | Div | Mod | Pow | BitAnd | BitOr | BitXor | Shl | Shr ->
                     arith op va vb
                 | _ -> compare_values op va vb)))
  | EUnop (op, a) ->
      let va = eval ctx sc a in
      (match op with
       | Neg ->
           (match va with
            | VInt (n, k) -> VInt (Int64.neg n, k)
            | VFloat (f, k) -> VFloat (-.f, k)
            | VTensor t ->
                let out = tensor_make t.tdata t.tdims in
                let k = tensor_numel t in
                for i = 0 to k - 1 do
                  tensor_set_float out i (-. tensor_get_float t i)
                done;
                VTensor out
            | _ -> raise (TPanic "cannot negate this value"))
       | Not -> VBool (not (truthy va))
       | BitNot ->
           (match va with VInt (n, k) -> VInt (Int64.lognot n, k) | _ -> raise (TPanic "cannot invert"))
       | RefOp -> va)
  | ERange (a, b) -> VRange (eval ctx sc a, eval ctx sc b)
  | ECall (f, args) ->
      let argv = List.map (eval ctx sc) args in
      (match f.e with
       | EVar name -> call_by_name ctx sc name argv
       | EPath path -> call_by_name ctx sc (String.concat "::" path) argv
       | ETyApp ({ e = EVar name; _ }, _) -> call_by_name ctx sc name argv
       | ETyApp ({ e = EPath path; _ }, _) -> call_by_name ctx sc (String.concat "::" path) argv
       | _ ->
           (match eval ctx sc f with
            | VClosure c -> apply_closure ctx c argv
            | VCont k -> (match argv with [ v ] -> k v | _ -> raise (TPanic "bad continuation call"))
            | VBuiltin name -> call_by_name ctx sc name argv
            | _ -> raise (TPanic "value is not callable")))
  | EIndex (recv, idxs) ->
      index_get ctx (eval ctx sc recv) (List.map (eval ctx sc) idxs)
  | EField (recv, f) -> place_get ctx sc e
  | EMethod (recv, m, args) ->
      let rv = eval ctx sc recv in
      let argv = List.map (eval ctx sc) args in
      (* Bencher: b.iter(|| ...) *)
      (match rv, m with
       | VStruct ("Bencher", fields), "iter" ->
           (match List.assoc_opt "iter" !fields, argv with
            | Some (VCont k), [ f ] -> ignore (k f); VUnit
            | Some (VClosure c), [ f ] -> ignore (apply_closure ctx c [ f ]); VUnit
            | _ -> raise (TPanic "Bencher.iter expects a closure"))
       | _ ->
      (* user-defined methods take self explicitly *)
      let self_tag =
        match rv with
        | VStruct (n, _) -> Some n
        | VStr _ -> Some "String"
        | _ -> None
      in
      let called_user =
        match self_tag with
        | Some tag when Hashtbl.mem funcs (tag ^ "::" ^ m) ->
            Some (call_function ctx (tag ^ "::" ^ m) (Hashtbl.find funcs (tag ^ "::" ^ m)) (rv :: argv))
        | _ -> None
      in
      (match called_user with
       | Some v -> v
       | None ->
           (match Builtins.invoke_method m rv argv with
            | Some v -> v
            | None -> raise (TPanic (Printf.sprintf "no method '%s' on this value" m)))))
  | EIf (cond, then_b, else_b) ->
      if truthy (eval ctx sc cond) then eval_block ctx sc then_b
      else (match else_b with Some b -> eval_block ctx sc b | None -> VUnit)
  | EMatch (scrut, arms) ->
      let v = eval ctx sc scrut in
      let rec try_arms = function
        | [] -> raise (TPanic "non-exhaustive match")
        | arm :: rest ->
            let asc = new_scope ~parent:sc () in
            if match_pat asc arm.arm_pat v then begin
              let ok_guard =
                match arm.arm_guard with
                | Some g -> truthy (eval ctx asc g)
                | None -> true
              in
              if ok_guard then eval ctx asc arm.arm_body else try_arms rest
            end
            else try_arms rest
      in
      try_arms arms
  | EWhile (cond, body) ->
      while truthy (eval ctx sc cond) do
        (try ignore (eval_block ctx sc body) with TBreak _ | TContinue -> ())
      done;
      VUnit
  | ELoop body ->
      let rec loop () =
        (try
           ignore (eval_block ctx sc body);
           loop ()
         with
         | TBreak (Some v) -> v
         | TBreak None -> VUnit
         | TContinue -> loop ())
      in
      loop ()
  | EFor (pat, iter, body) ->
      let it = eval ctx sc iter in
      let values = iter_values it in
      let continue_ = ref true in
      List.iter
        (fun v ->
          if !continue_ then begin
            let fsc = new_scope ~parent:sc () in
            if match_pat fsc pat v then begin
              try ignore (eval_block ctx fsc body)
              with
              | TBreak _ -> continue_ := false
              | TContinue -> ()
            end
          end)
        values;
      VUnit
  | EBreak v ->
      let v = match v with Some e -> Some (eval ctx sc e) | None -> None in
      raise (TBreak v)
  | EContinue -> raise TContinue
  | EReturn v ->
      let value = match v with Some e -> eval ctx sc e | None -> VUnit in
      raise (TReturn value)
  | EPipe (a, b) ->
      let va = eval ctx sc a in
      (match b.e with
       | EVar name -> call_by_name ctx sc name [ va ]
       | EPath path -> call_by_name ctx sc (String.concat "::" path) [ va ]
       | _ ->
           (match eval ctx sc b with
            | VClosure c -> apply_closure ctx c [ va ]
            | _ -> raise (TPanic "pipeline step is not callable")))
  | ETry v ->
      (match eval ctx sc v with
       | VEnum (_, "Ok", [ x ]) -> x
       | VEnum (_, "Err", [ err ]) -> raise (TReturn (VEnum ([ "Result" ], "Err", [ err ])))
       | _ -> raise (TPanic "'?' on a value that is not Result"))
  | ECast (v, t) ->
      let vv = eval ctx sc v in
      (match t with
       | TNum k when is_float_kind k -> VFloat (float_of_value vv, k)
       | TNum k -> VInt (num_as_int_local vv, k)
       | TChar -> VChar (int_of_value vv)
       | TBool -> VBool (truthy vv)
       | _ -> vv)
  | EAssign (lhs, rhs) ->
      let v = eval ctx sc rhs in
      place_set ctx sc lhs v;
      VUnit
  | EAssignOp (op, lhs, rhs) ->
      let cur = place_get ctx sc lhs in
      let rhs_v = eval ctx sc rhs in
      let v =
        match cur, rhs_v with
        | VTensor _, _ | _, VTensor _ -> Builtins.tensor_binop (binop_to_string op) cur rhs_v
        | VStr x, y when op = Add -> VStr (x ^ flat_string_of_value y)
        | _ -> arith op cur rhs_v
      in
      place_set ctx sc lhs v;
      VUnit
  | EStruct (path, fields) ->
      VStruct (List.hd (List.rev path), ref (List.map (fun (n, e) -> (n, eval ctx sc e)) fields))
  | EEnum (path, args) ->
      let name = List.hd (List.rev path) in
      let enum =
        if Hashtbl.mem variants_rt name then Hashtbl.find variants_rt name
        else List.hd path
      in
      VEnum ([ enum ], name, List.map (eval ctx sc) args)
  | EBlock b -> eval_block ctx sc b
  | EComp (kind, body, pat, iter) ->
      let values = iter_values (eval ctx sc iter) in
      let acc = ref None in
      List.iter
        (fun v ->
          let csc = new_scope ~parent:sc () in
          if match_pat csc pat v then begin
            let bv = eval ctx csc body in
            match !acc, kind with
            | None, _ -> acc := Some bv
            | Some a, CSum -> acc := Some (arith Add a bv)
            | Some a, CMin -> if compare_values Lt bv a |> truthy then acc := Some bv
            | Some a, CMax -> if compare_values Gt bv a |> truthy then acc := Some bv
            | Some a, CFold -> acc := Some bv
          end)
        values;
      (match !acc with
       | Some v -> v
       | None ->
           (match kind with
            | CSum -> VInt (0L, Ast.NI64)
            | CMin -> VFloat (Float.infinity, Ast.NF64)
            | CMax -> VFloat (neg_infinity, Ast.NF64)
            | CFold -> VUnit))
  | ECompInit (CFold, body, pat, iter, init) ->
      let values = iter_values (eval ctx sc iter) in
      let acc = ref (eval ctx sc init) in
      List.iter
        (fun v ->
          let csc = new_scope ~parent:sc () in
          bind csc "acc" !acc;
          if match_pat csc pat v then
            acc := eval ctx csc body)
        values;
      !acc
  | ECompInit (_, _, _, _, _) -> raise (TPanic "'init' is only allowed with fold")
  | ESpawn f ->
      let th = Thread.create (fun () -> try ignore (eval ctx sc f) with _ -> ()) () in
      (match ctx.spawns with
       | bucket :: _ -> bucket := th :: !bucket
       | [] -> ());
      VThread th
  | ELam (params, body) ->
      let cenv = flatten_scope sc in
      let names = List.map (fun p -> match p.p with PVar x -> x | _ -> "_") params in
      VClosure { cname = "<lambda>"; cparams = names;
                 cbody = [ SExpr body ]; cenv }
  | EScope body ->
      let bucket = ref [] in
      let saved = ctx.spawns in
      ctx.spawns <- bucket :: saved;
      let r = (try eval_block ctx sc body with exn -> ctx.spawns <- saved; raise exn) in
      ctx.spawns <- saved;
      List.iter Thread.join !bucket;
      r
  | EAwait v ->
      (match eval ctx sc v with
       | VFuture c -> apply_closure ctx c []
       | VClosure c -> apply_closure ctx c []
       | v -> v)
  | EComptime v ->
      let ctx = { ctx with comptime = true } in
      Builtins.comptime_mode := true;
      let r = (try eval ctx sc v
               with exn -> Builtins.comptime_mode := false; raise exn) in
      Builtins.comptime_mode := false;
      r
  | EUnsafe body ->
      let saved = ctx.no_bounds in
      ctx.no_bounds <- true;
      let r = (try eval_block ctx sc body with exn -> ctx.no_bounds <- saved; raise exn) in
      ctx.no_bounds <- saved;
      r
  | EHandleEff (scrut, arms) ->
      let find_arm (opname : string) =
        let eff = try Hashtbl.find effect_ops opname with Not_found -> opname in
        List.find_opt
          (fun arm -> List.mem opname arm.ea_op || List.mem eff arm.ea_op)
          arms
      in
      Effect.Deep.match_with
        (fun () -> eval ctx sc scrut)
        ()
        { Effect.Deep.retc = (fun v -> v);
          exnc = (fun e -> raise e);
          effc = (fun (type b) (eff : b Effect.t) ->
            match eff with
            | TOp (opname, opargs) ->
                (match find_arm opname with
                 | None -> None
                 | Some arm ->
                     Some (fun (k : (b, value) Effect.Deep.continuation) ->
                       let hsc = new_scope ~parent:sc () in
                       (match arm.ea_params with
                        | [ op_p; resume_p ] ->
                            let payload =
                              match opargs with [ a ] -> a | args -> VTuple args
                            in
                            bind hsc op_p payload;
                            bind hsc resume_p (VCont (fun v -> Effect.Deep.continue k v))
                        | _ -> ());
                       eval_block ctx hsc arm.ea_body))
            | _ -> None) }
  | EHandleSched (clauses, body) ->
      let saved = Hashtbl.create 4 in
      List.iter
        (fun c ->
          match c.sc_step with
          | Some step ->
              let prev = try Hashtbl.find schedules step with Not_found -> [] in
              Hashtbl.replace saved step prev;
              Hashtbl.replace schedules step [ c ]
          | None -> ())
        clauses;
      (* whole-block target: apply to every kernel call inside *)
      let global_override =
        match clauses with
        | [ { sc_step = None; _ } as c ] -> Some c
        | _ -> None
      in
      (match global_override with
       | Some c ->
           Hashtbl.iter (fun k v ->
             Hashtbl.replace saved k v;
             Hashtbl.replace schedules k [ c ])
             (Hashtbl.copy schedules)
       | None -> ());
      let r = (try eval_block ctx sc body
               with exn ->
                 Hashtbl.iter (fun k v -> Hashtbl.replace schedules k v) saved;
                 raise exn) in
      Hashtbl.iter (fun k v -> Hashtbl.replace schedules k v) saved;
      r
  | EStringify v ->
      VStr (Fmt.string_of_expr v)

and eval_block ctx (sc : scope) (b : block) : value =
  let bsc = new_scope ~parent:sc () in
  let rec go = function
    | [] -> VUnit
    | [ SExpr e ] -> eval ctx bsc e
    | [ SLet (pat, _, _, init) ] ->
        let v = eval ctx bsc init in
        (match pat with
         | { p = PVar x; _ } -> bind bsc x v
         | p -> ignore (match_pat bsc p v));
        VUnit
    | SLet (pat, _, _, init) :: rest ->
        let v = eval ctx bsc init in
        (match pat with
         | { p = PVar x; _ } -> bind bsc x v
         | p -> ignore (match_pat bsc p v));
        go rest
    | SExpr e :: rest ->
        ignore (eval ctx bsc e);
        go rest
  in
  go b

and num_as_int_local = function
  | VInt (n, _) -> n
  | VFloat (f, _) -> Int64.of_float f
  | VChar c -> Int64.of_int c
  | VBool b -> if b then 1L else 0L
  | _ -> 0L

(* ------------------------------------------------------------------ *)
(* Entry points                                                       *)
(* ------------------------------------------------------------------ *)

let call_top (name : string) (args : value list) : value =
  let ctx = create_ctx () in
  call_function ctx name (Hashtbl.find funcs name) args

let run_main () : unit =
  match Hashtbl.find_opt funcs "main" with
  | None -> raise (TPanic "no main function")
  | Some fd ->
      let ctx = create_ctx () in
      ignore (call_function ctx "main" fd [])

let run_test (name : string) (should_panic : bool) : bool =
  try
    ignore (call_top name []);
    not should_panic
  with
  | TPanic _ | Builtins.Bltin_panic _ -> should_panic

let run_bench (name : string) : float =
  (* Bencher value: provides .iter(|f| ...) *)
  let iterations = 200 in
  let b =
    VStruct ("Bencher", ref [ ("iter", VCont (fun f ->
      let start = Unix.gettimeofday () in
      for _ = 1 to iterations do
        match f with
        | VClosure c -> ignore (apply_closure (create_ctx ()) c [])
        | VCont k -> ignore (k VUnit)
        | _ -> ()
      done;
      VFloat ((Unix.gettimeofday () -. start) /. float_of_int iterations, Ast.NF64))) ])
  in
  let start = Unix.gettimeofday () in
  ignore (call_top name [ b ]);
  Unix.gettimeofday () -. start

let eval_const_expr (e : expr) : value =
  let ctx = create_ctx () in
  eval ctx (new_scope ()) e

(* interpret a single expression in a fresh scope (REPL) *)
let eval_toplevel_expr (sc : scope) (e : expr) : value =
  let ctx = create_ctx () in
  eval ctx sc e

let make_scope () = new_scope ()

(* install interpreter callbacks into the builtin layer *)
let () =
  List.iter (fun (v, e) -> Hashtbl.replace variants_rt v e)
    [ ("Some", "Option"); ("None", "Option"); ("Ok", "Result"); ("Err", "Result") ];
  Builtins.eval_apply :=
    (fun f args ->
      match f with
      | VClosure c -> apply_closure (create_ctx ()) c args
      | VCont k -> (match args with [ v ] -> k v | _ -> VUnit)
      | _ -> VUnit);
  Builtins.perform_op :=
    (fun name args -> Effect.perform (TOp (name, args)))
