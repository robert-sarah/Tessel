(* typecheck.ml — static analysis for Tessel:
   types & generics, tensor shapes, effect system, ownership, schedules. *)

open Ast

(* ------------------------------------------------------------------ *)
(* Diagnostics                                                        *)
(* ------------------------------------------------------------------ *)

let err code msg sp = Span.fail code msg sp

let rec string_of_ty (t : ty) : string =
  match t with
  | TUnit -> "()"
  | TBool -> "bool"
  | TChar -> "char"
  | TStr -> "String"
  | TNum k -> numkind_to_string k
  | TNat -> "Nat"
  | TSelf -> "Self"
  | TName ([], _) -> "?"
  | TName (p, []) -> String.concat "::" p
  | TName (p, args) ->
      String.concat "::" p ^ "<" ^ String.concat ", " (List.map string_of_ty args) ^ ">"
  | TTensor (t, dims) ->
      "Tensor<" ^ string_of_ty t ^ ", [" ^ String.concat ", " (List.map string_of_dim dims) ^ "]>"
  | TArray (t, _) -> "[" ^ string_of_ty t ^ "; N]"
  | TTuple ts -> "(" ^ String.concat ", " (List.map string_of_ty ts) ^ ")"
  | TFun (args, ret, effs) ->
      "fn(" ^ String.concat ", " (List.map string_of_ty args) ^ ") -> " ^ string_of_ty ret
      ^ (match effs with [] -> "" | _ -> " ! " ^ string_of_effs effs)
  | TBorrow t -> "borrow " ^ string_of_ty t
  | TOwned t -> "owned " ^ string_of_ty t
  | TMut t -> "mut " ^ string_of_ty t
  | TVar { contents = Link t } -> string_of_ty t
  | TVar r -> Printf.sprintf "'a%d" (match !r with Unbound n -> n | _ -> 0)

and string_of_dim = function
  | DImm n -> string_of_int n
  | DVar v -> v

and string_of_eff = function
  | EBase s -> s
  | EFail t -> "Fail<" ^ string_of_ty t ^ ">"
  | EEffVar v -> v

and string_of_effs es = "{" ^ String.concat ", " (List.map string_of_eff es) ^ "}"

(* ------------------------------------------------------------------ *)
(* Program tables                                                     *)
(* ------------------------------------------------------------------ *)

type fn_sig = {
  sg_name : string;
  sg_tvars : string list;
  sg_params : param list;
  sg_ret : ty;
  sg_effs : eff list;
  sg_bounds : tvar_bound list;
  sg_kind : fnkind;
  sg_async : bool;
  sg_span : span;
  mutable sg_inferred : eff list;       (* effects inferred from the body *)
  mutable sg_checked : bool;
}

type struct_info = {
  st_name : string;
  st_tvars : string list;
  st_fields : (string * ty) list;
  st_span : span;
}

type enum_info = {
  en_name : string;
  en_tvars : string list;
  en_variants : (string * ty list) list;
  en_span : span;
}

type trait_info = {
  tr_name : string;
  tr_tvars : string list;
  tr_methods : fn_decl list;
  tr_types : string list;
}

type impl_info = {
  im_trait : string list option;
  im_ty : ty;
  im_methods : (string * fn_decl * block) list;
  im_types : (string * ty) list;
  im_span : span;
}

type eff_info = {
  ef_name : string;
  ef_ops : eff_sig list;
}

type pipeline_info = {
  pl_name : string;
  pl_in : ty;
  pl_out : ty;
  pl_steps : string list;
  pl_effs : eff list;
}

type globals = {
  fns : (string, fn_sig) Hashtbl.t;
  structs : (string, struct_info) Hashtbl.t;
  enums : (string, enum_info) Hashtbl.t;
  variants : (string, string * enum_info) Hashtbl.t;   (* variant name -> enum *)
  traits : (string, trait_info) Hashtbl.t;
  mutable impls : impl_info list;
  effects : (string, eff_info) Hashtbl.t;
  consts : (string, ty * expr) Hashtbl.t;
  pipelines : (string, pipeline_info) Hashtbl.t;
  schedules : (string, sched_clause list) Hashtbl.t;
  tiles : (string, int list) Hashtbl.t;
  macros : (string, string list * block) Hashtbl.t;
  attrs : (string, attr list) Hashtbl.t;               (* fn name -> attrs *)
  tests : (string, bool) Hashtbl.t;                    (* #[test] fns -> should_panic *)
  benches : (string, unit) Hashtbl.t;
  aliases : (string, string list * ty) Hashtbl.t;      (* type aliases: tvars, body *)
}

let create_globals () = {
  fns = Hashtbl.create 64;
  structs = Hashtbl.create 32;
  enums = Hashtbl.create 32;
  variants = Hashtbl.create 64;
  traits = Hashtbl.create 16;
  impls = [];
  effects = Hashtbl.create 8;
  consts = Hashtbl.create 32;
  pipelines = Hashtbl.create 8;
  schedules = Hashtbl.create 8;
  tiles = Hashtbl.create 8;
  macros = Hashtbl.create 8;
  attrs = Hashtbl.create 32;
  tests = Hashtbl.create 16;
  benches = Hashtbl.create 8;
  aliases = Hashtbl.create 16;
}

(* ------------------------------------------------------------------ *)
(* Substitutions                                                      *)
(* ------------------------------------------------------------------ *)

type subst = {
  mutable dims : (string * tdim) list;   (* Nat variable bindings *)
  mutable effvars : (string * eff list) list;
}

let fresh_subst () = { dims = []; effvars = [] }

let rec apply_ty (s : subst) (t : ty) : ty =
  match t with
  | TName (p, args) -> TName (p, List.map (apply_ty s) args)
  | TTensor (t, dims) -> TTensor (apply_ty s t, List.map (apply_dim s) dims)
  | TArray (t, e) -> TArray (apply_ty s t, e)
  | TTuple ts -> TTuple (List.map (apply_ty s) ts)
  | TFun (a, r, e) -> TFun (List.map (apply_ty s) a, apply_ty s r, List.map (apply_eff s) e)
  | TBorrow t -> TBorrow (apply_ty s t)
  | TOwned t -> TOwned (apply_ty s t)
  | TMut t -> TMut (apply_ty s t)
  | TVar { contents = Link t } -> apply_ty s t
  | t -> t

and apply_dim (s : subst) (d : tdim) : tdim =
  match d with
  | DVar v -> (try apply_dim s (List.assoc v s.dims) with Not_found -> d)
  | d -> d

and apply_eff (s : subst) (e : eff) : eff =
  match e with
  | EEffVar v -> (try List.assoc v s.effvars |> List.hd with Not_found -> e)
  | EFail t -> EFail (apply_ty s t)
  | e -> e

let apply_effs (s : subst) (es : eff list) : eff list =
  List.concat_map
    (fun (e : eff) ->
      match e with
      | EEffVar v -> (try List.assoc v s.effvars with Not_found -> [ e ])
      | EFail t -> [ EFail (apply_ty s t) ]
      | e -> [ e ])
    es

(* ------------------------------------------------------------------ *)
(* Local context                                                      *)
(* ------------------------------------------------------------------ *)

type binding = {
  b_ty : ty;
  b_mut : bool;
  b_owned : bool;         (* owned value: can be moved *)
  b_borrowed : bool;      (* borrow param: cannot be moved *)
  b_is_nat : bool;
}

type lctx = {
  g : globals;
  locals : (string, binding) Hashtbl.t;
  mutable moved : (string, unit) Hashtbl.t;
  mutable natvars : (string, unit) Hashtbl.t;
  mutable self_ty : ty option;
  mutable fn_ret : ty;
  mutable in_kernel : bool;
  mutable effs : eff list;
  mutable cur_mod : string;
  mutable in_loop : bool;
  mutable in_comptime : bool;
}

let create_lctx g = {
  g;
  locals = Hashtbl.create 32;
  moved = Hashtbl.create 16;
  natvars = Hashtbl.create 8;
  self_ty = None;
  fn_ret = TUnit;
  in_kernel = false;
  effs = [];
  cur_mod = "";
  in_loop = false;
  in_comptime = false;
}

let add_eff ctx e =
  if not (List.mem e ctx.effs) then ctx.effs <- e :: ctx.effs

let add_effs ctx es = List.iter (add_eff ctx) es

(* numeric literal variables, defaulted at the end of each function *)
type litvar = { lv : tv ref; lv_float : bool; lv_span : span }
let litvars : litvar list ref = ref []

let fresh_lit sp is_float =
  let t = fresh_tv () in
  litvars := { lv = (match t with TVar r -> r | _ -> assert false); lv_float = is_float; lv_span = sp } :: !litvars;
  t

let default_litvars () =
  List.iter
    (fun { lv; lv_float; _ } ->
      match !lv with
      | Unbound _ -> lv := Link (TNum (if lv_float then NF64 else NI32))
      | Link _ -> ())
    !litvars;
  litvars := []

(* ------------------------------------------------------------------ *)
(* Unification                                                        *)
(* ------------------------------------------------------------------ *)

let is_numeric_ty = function
  | TNum _ | TNat -> true
  | TVar { contents = Link t } -> (match t with TNum _ | TNat -> true | _ -> false)
  | _ -> false

let rec strip = function
  | TOwned t | TBorrow t | TMut t -> strip t
  | TVar { contents = Link t } -> strip t
  | t -> t

let is_copy_ty t =
  match strip t with
  | TUnit | TBool | TChar | TNum _ | TNat | TFun _ -> true
  | _ -> false

let rec occurs (r : tv ref) (t : ty) : bool =
  match t with
  | TVar r2 -> r == r2 || (match !r2 with Link t -> occurs r t | Unbound _ -> false)
  | TName (_, args) -> List.exists (occurs r) args
  | TTensor (t, _) -> occurs r t
  | TArray (t, _) -> occurs r t
  | TTuple ts -> List.exists (occurs r) ts
  | TFun (a, r2, _) -> List.exists (occurs r) a || occurs r r2
  | TBorrow t | TOwned t | TMut t -> occurs r t
  | _ -> false

let is_litvar (r : tv ref) =
  List.exists (fun { lv; _ } -> lv == r) !litvars

let rec unify (sp : span) (s : subst) (t1 : ty) (t2 : ty) : unit =
  let t1 = apply_ty s t1 and t2 = apply_ty s t2 in
  match t1, t2 with
  | TVar { contents = Link a }, b -> unify sp s a b
  | a, TVar { contents = Link b } -> unify sp s a b
  | TVar r, TVar r2 when r == r2 -> ()
  | TVar r, t | t, TVar r ->
      if occurs r t then err "E-TYPE-001" "cannot construct infinite type" sp;
      (match t with
       | TVar _ -> ()
       | _ ->
           if is_litvar r && not (is_numeric_ty t) && t <> TNat then
             err "E-TYPE-001"
               (Printf.sprintf "numeric literal used where %s is expected" (string_of_ty t)) sp);
      r := Link t
  | TUnit, TUnit | TBool, TBool | TChar, TChar | TStr, TStr | TNat, TNat | TSelf, TSelf -> ()
  | TNum a, TNum b when a = b -> ()
  | TNum _, TNat | TNat, TNum _ -> ()    (* Nat coerces to numeric at use sites *)
  | TName (p1, a1), TName (p2, a2) when p1 = p2 ->
      if List.length a1 <> List.length a2 then
        err "E-TYPE-001"
          (Printf.sprintf "wrong number of type arguments: %s vs %s" (string_of_ty t1) (string_of_ty t2))
          sp;
      List.iter2 (unify sp s) a1 a2
  | TTensor (e1, d1), TTensor (e2, d2) ->
      if List.length d1 <> List.length d2 then
        err "E-SHAPE-001"
          (Printf.sprintf "incompatible tensor ranks: [%s] vs [%s]"
             (String.concat ", " (List.map string_of_dim d1))
             (String.concat ", " (List.map string_of_dim d2)))
          sp;
      unify sp s e1 e2;
      List.iter2 (unify_dim sp s) d1 d2
  | TArray (e1, _), TArray (e2, _) -> unify sp s e1 e2
  | TTuple a1, TTuple a2 when List.length a1 = List.length a2 ->
      List.iter2 (unify sp s) a1 a2
  | TFun (a1, r1, e1), TFun (a2, r2, e2) when List.length a1 = List.length a2 ->
      List.iter2 (unify sp s) a1 a2;
      unify sp s r1 r2;
      List.iter2 (unify_eff sp s) e1 e2
  | TBorrow a, TBorrow b | TOwned a, TOwned b | TMut a, TMut b -> unify sp s a b
  | TOwned a, b | a, TOwned b | TBorrow a, b | a, TBorrow b | TMut a, b | a, TMut b ->
      unify sp s a b
  | _ ->
      err "E-TYPE-001"
        (Printf.sprintf "type mismatch: %s vs %s" (string_of_ty t1) (string_of_ty t2))
        sp

and unify_dim (sp : span) (s : subst) (d1 : tdim) (d2 : tdim) : unit =
  let d1 = apply_dim s d1 and d2 = apply_dim s d2 in
  match d1, d2 with
  | DImm a, DImm b when a = b -> ()
  | DVar a, DVar b when a = b -> ()
  | DVar v, d | d, DVar v ->
      (match d with
       | DImm _ -> s.dims <- (v, d) :: s.dims
       | DVar v2 ->
           (* bind the second to the first *)
           if v = v2 then ()
           else if List.mem_assoc v2 s.dims then unify_dim sp s (DVar v) (List.assoc v2 s.dims)
           else s.dims <- (v2, DVar v) :: s.dims)
  | DImm a, DImm b ->
      err "E-SHAPE-001"
        (Printf.sprintf "incompatible shapes: dimension %d vs %d" a b) sp

and unify_eff (sp : span) (s : subst) (e1 : eff) (e2 : eff) : unit =
  match e1, e2 with
  | EEffVar v, e | e, EEffVar v ->
      if List.mem_assoc v s.effvars then ()
      else s.effvars <- (v, [ e ]) :: s.effvars
  | EBase a, EBase b when a = b -> ()
  | EFail a, EFail b -> unify sp s a b
  | _ ->
      err "E-EFFECT-001"
        (Printf.sprintf "effect mismatch: %s vs %s" (string_of_eff e1) (string_of_eff e2)) sp

(* effect subset: every inferred effect must be covered by declared *)
let eff_covers (s : subst) (declared : eff list) (inferred : eff list) : bool =
  let declared = apply_effs s declared in
  let inferred = apply_effs s inferred in
  List.for_all
    (fun e ->
      List.mem e declared
      || (match e with
          | EBase _ -> false
          | EFail _ -> List.exists (function EFail _ -> true | _ -> false) declared
          | EEffVar v -> List.exists (function EEffVar w -> v = w | _ -> false) declared))
    inferred

let effs_of_sub (es : eff list) (remove : eff list) : eff list =
  List.filter (fun e -> not (List.mem e remove)) es

(* ------------------------------------------------------------------ *)
(* Type resolution (aliases, Self)                                     *)
(* ------------------------------------------------------------------ *)

let rec resolve_ty (ctx : lctx) (t : ty) : ty =
  match t with
  | TName ([ n ], args) when Hashtbl.mem ctx.g.aliases n ->
      let (tvars, body) = Hashtbl.find ctx.g.aliases n in
      let pairs =
        try List.combine tvars args with Invalid_argument _ -> []
      in
      let rec subst t =
        match t with
        | TName ([ v ], []) when List.mem_assoc v pairs -> List.assoc v pairs
        | TName (p, a) -> TName (p, List.map subst a)
        | TTensor (t, d) -> TTensor (subst t, d)
        | TArray (t, e) -> TArray (subst t, e)
        | TTuple ts -> TTuple (List.map subst ts)
        | TFun (a, r, e) -> TFun (List.map subst a, subst r, e)
        | TBorrow t -> TBorrow (subst t)
        | TOwned t -> TOwned (subst t)
        | TMut t -> TMut (subst t)
        | t -> t
      in
      resolve_ty ctx (subst body)
  | TSelf ->
      (match ctx.self_ty with
       | Some t -> resolve_ty ctx t
       | None -> err "E-TYPE-001" "'Self' outside of an impl block" Span.dummy)
  | TName (p, args) when List.length p = 1 && Hashtbl.mem ctx.g.structs (List.hd p) ->
      let st = Hashtbl.find ctx.g.structs (List.hd p) in
      if st.st_tvars <> [] && List.length args <> List.length st.st_tvars then
        err "E-TYPE-001"
          (Printf.sprintf "type %s expects %d type arguments, got %d"
             st.st_name (List.length st.st_tvars) (List.length args))
          Span.dummy;
      TName (p, List.map (resolve_ty ctx) args)
  | TName ([ n ], []) when Hashtbl.mem ctx.g.structs n ->
      let st = Hashtbl.find ctx.g.structs n in
      if st.st_tvars <> [] then
        err "E-TYPE-001" (Printf.sprintf "type %s expects type arguments" n) Span.dummy;
      t
  | TName (p, args) -> TName (p, List.map (resolve_ty ctx) args)
  | TTensor (t, dims) -> TTensor (resolve_ty ctx t, dims)
  | TArray (t, e) -> TArray (resolve_ty ctx t, e)
  | TTuple ts -> TTuple (List.map (resolve_ty ctx) ts)
  | TFun (a, r, e) -> TFun (List.map (resolve_ty ctx) a, resolve_ty ctx r, e)
  | TBorrow t -> TBorrow (resolve_ty ctx t)
  | TOwned t -> TOwned (resolve_ty ctx t)
  | TMut t -> TMut (resolve_ty ctx t)
  | t -> t

(* ------------------------------------------------------------------ *)
(* Instantiation of generic signatures                                *)
(* ------------------------------------------------------------------ *)

let instantiate_tvars (names : string list) : (string * ty) list * subst =
  let s = fresh_subst () in
  let map = List.map (fun n -> (n, fresh_tv ())) names in
  (map, s)

let ty_of_generic (map : (string * ty) list) (t : ty) : ty =
  let rec go t =
    match t with
    | TName ([ n ], []) when List.mem_assoc n map -> List.assoc n map
    | TName (p, args) -> TName (p, List.map go args)
    | TTensor (t, dims) -> TTensor (go t, dims)
    | TArray (t, e) -> TArray (go t, e)
    | TTuple ts -> TTuple (List.map go ts)
    | TFun (a, r, e) -> TFun (List.map go a, go r, e)
    | TBorrow t -> TBorrow (go t)
    | TOwned t -> TOwned (go t)
    | TMut t -> TMut (go t)
    | t -> t
  in
  go t

(* ------------------------------------------------------------------ *)
(* Builtin signatures                                                  *)
(* ------------------------------------------------------------------ *)

let tnum k = TNum k
let tname n args = TName ([ n ], args)

let builtin_sigs : (string * fn_sig) list ref = ref []

let mk_sig name tvars params ret effs =
  { sg_name = name; sg_tvars = tvars; sg_params = params; sg_ret = ret;
    sg_effs = effs; sg_bounds = []; sg_kind = FKFn; sg_async = false;
    sg_span = Span.dummy; sg_inferred = []; sg_checked = true }

let p nm t = { pname = { p = PVar nm; span = Span.dummy }; pty = t; pown = None }
let pown nm t o = { pname = { p = PVar nm; span = Span.dummy }; pty = t; pown = Some o }

let io = [ EBase "IO"; EBase "Alloc" ]
let alloc = [ EBase "Alloc" ]
let tnim_i32 () = TNum NI32
let tnim_usize () = TNum NUsize

let init_builtins () =
  if !builtin_sigs <> [] then () else begin
  let sigs = [
    (* tensors *)
    mk_sig "tensor::zeros" [ "T"; "N" ] [ p "dims" (TArray (TName (["T"],[]), { e = EVar "N"; t = None; span = Span.dummy })) ]
      (TTensor (TName (["T"],[]), [ DVar "N" ])) alloc;
    mk_sig "tensor::ones" [ "T"; "N" ] [ p "dims" (TArray (TName (["T"],[]), { e = EVar "N"; t = None; span = Span.dummy })) ]
      (TTensor (TName (["T"],[]), [ DVar "N" ])) alloc;
    mk_sig "tensor::randn" [ "N" ] [ p "dims" (TArray (tnum NF32, { e = EVar "N"; t = None; span = Span.dummy })) ]
      (TTensor (tnum NF32, [ DVar "N" ])) (EBase "Random" :: alloc);
    mk_sig "tensor::from_slice" [ "T" ]
      [ p "xs" (TArray (TName (["T"],[]), { e = EVar "N"; t = None; span = Span.dummy })) ]
      (TTensor (TName (["T"],[]), [ DVar "N" ])) alloc;
    mk_sig "matmul" [ "T" ]
      [ p "a" (TTensor (TName (["T"],[]), [ DVar "M"; DVar "K" ]));
        p "b" (TTensor (TName (["T"],[]), [ DVar "K"; DVar "N" ])) ]
      (TTensor (TName (["T"],[]), [ DVar "M"; DVar "N" ])) alloc;
    mk_sig "tensor::transpose" [ "T" ]
      [ p "t" (TTensor (TName (["T"],[]), [ DVar "M"; DVar "N" ])) ]
      (TTensor (TName (["T"],[]), [ DVar "N"; DVar "M" ])) alloc;
    (* io *)
    mk_sig "std::io::print" [] [ p "msg" TStr ] TUnit io;
    mk_sig "std::io::println" [] [ p "msg" TStr ] TUnit io;
    mk_sig "std::io::read_file" [] [ p "path" TStr ] (tname "Result" [ TStr; TName (["IoError"],[]) ]) io;
    mk_sig "std::io::write_file" [] [ p "path" TStr; p "content" TStr ]
      (tname "Result" [ TUnit; TName (["IoError"],[]) ]) io;
    mk_sig "std::io::read_image" [] [ p "path" TStr ] (tname "Result" [ TName (["Image"],[]); TName (["IoError"],[]) ]) io;
    mk_sig "std::io::write_image" [] [ p "path" TStr; p "img" (TTensor (tnum NU8, [ DVar "H"; DVar "W"; DImm 3 ])) ]
      (tname "Result" [ TUnit; TName (["IoError"],[]) ]) io;
    mk_sig "std::io::stdin" [] [] TStr io;
    mk_sig "std::io::stdout" [] [] TStr io;
    (* fs *)
    mk_sig "std::fs::open" [] [ p "path" TStr ] (tname "Result" [ TName (["File"],[]); TName (["IoError"],[]) ]) [ EBase "FS"; EBase "Alloc" ];
    mk_sig "std::fs::read_dir" [] [ p "path" TStr ] (tname "Result" [ tname "Vec" [ TStr ]; TName (["IoError"],[]) ]) [ EBase "FS"; EBase "Alloc" ];
    mk_sig "std::fs::metadata" [] [ p "path" TStr ] (tname "Result" [ TName (["Metadata"],[]); TName (["IoError"],[]) ]) [ EBase "FS" ];
    mk_sig "std::fs::remove" [] [ p "path" TStr ] (tname "Result" [ TUnit; TName (["IoError"],[]) ]) [ EBase "FS" ];
    mk_sig "std::fs::rename" [] [ p "from" TStr; p "to" TStr ] (tname "Result" [ TUnit; TName (["IoError"],[]) ]) [ EBase "FS" ];
    (* net *)
    mk_sig "net::TcpListener::bind" [] [ p "addr" TStr ] (tname "Result" [ TName (["TcpListener"],[]); TName (["NetError"],[]) ]) [ EBase "Net"; EBase "Alloc" ];
    mk_sig "net::TcpStream::connect" [] [ p "addr" TStr ] (tname "Result" [ TName (["TcpStream"],[]); TName (["NetError"],[]) ]) [ EBase "Net"; EBase "Alloc" ];
    mk_sig "net::HttpServer::bind" [] [ p "addr" TStr ] (tname "Result" [ TName (["HttpServer"],[]); TName (["NetError"],[]) ]) [ EBase "Net"; EBase "Alloc" ];
    (* thread / sync *)
    mk_sig "thread::spawn" [ "T" ] [ p "f" (TFun ([], TName (["T"],[]), [])) ] (TName (["JoinHandle"], [ TName (["T"],[]) ])) [ EBase "Threads"; EBase "Alloc" ];
    mk_sig "thread::sleep" [] [ p "d" (TName (["Duration"],[])) ] TUnit [ EBase "IO" ];
    mk_sig "thread::current_id" [] [] (tnum NU64) [];
    mk_sig "channel" [ "T" ] [] (TTuple [ TName (["Sender"], [ TName (["T"],[]) ]); TName (["Receiver"], [ TName (["T"],[]) ]) ]) alloc;
    mk_sig "Mutex::new" [ "T" ] [ p "v" (TName (["T"],[])) ] (TName (["Mutex"], [ TName (["T"],[]) ])) alloc;
    (* time *)
    mk_sig "time::now" [] [] (TName (["Instant"],[])) [ EBase "IO" ];
    mk_sig "Duration::from_secs" [] [ p "n" (tnum NU64) ] (TName (["Duration"],[])) [];
    mk_sig "Duration::from_millis" [] [ p "n" (tnum NU64) ] (TName (["Duration"],[])) [];
    (* math *)
    mk_sig "math::sqrt" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::abs" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::pow" [] [ p "x" (tnum NF64); p "n" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::sin" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::cos" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::tan" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::exp" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::log" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::floor" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::ceil" [] [ p "x" (tnum NF64) ] (tnum NF64) [];
    mk_sig "math::pi" [] [] (tnum NF64) [];
    mk_sig "math::e" [] [] (tnum NF64) [];
    mk_sig "math::min" [ "T" ] [ p "a" (TName (["T"],[])); p "b" (TName (["T"],[])) ] (TName (["T"],[])) [];
    mk_sig "math::max" [ "T" ] [ p "a" (TName (["T"],[])); p "b" (TName (["T"],[])) ] (TName (["T"],[])) [];
    (* string *)
    mk_sig "String::new" [] [] TStr alloc;
    mk_sig "String::from" [] [ p "s" TStr ] TStr alloc;
    (* path *)
    mk_sig "Path::new" [] [ p "s" TStr ] (TName (["Path"],[])) alloc;
    (* collections *)
    mk_sig "Vec::new" [ "T" ] [] (tname "Vec" [ TName (["T"],[]) ]) alloc;
    mk_sig "HashMap::new" [ "K"; "V" ] [] (tname "HashMap" [ TName (["K"],[]); TName (["V"],[]) ]) alloc;
    mk_sig "BTreeMap::new" [ "K"; "V" ] [] (tname "BTreeMap" [ TName (["K"],[]); TName (["V"],[]) ]) alloc;
    mk_sig "HashSet::new" [ "T" ] [] (tname "HashSet" [ TName (["T"],[]) ]) alloc;
    mk_sig "BTreeSet::new" [ "T" ] [] (tname "BTreeSet" [ TName (["T"],[]) ]) alloc;
    mk_sig "VecDeque::new" [ "T" ] [] (tname "VecDeque" [ TName (["T"],[]) ]) alloc;
    (* process *)
    mk_sig "process::exit" [] [ p "code" (tnum NI32) ] TUnit [ EBase "IO" ];
    mk_sig "process::env::var" [] [ p "name" TStr ] (tname "Result" [ TStr; TName (["IoError"],[]) ]) [ EBase "IO"; EBase "Alloc" ];
    mk_sig "process::args" [] [] (tname "Vec" [ TStr ]) [ EBase "Alloc" ];
    mk_sig "process::Command::new" [] [ p "prog" TStr ] (TName (["Command"],[])) [ EBase "IO"; EBase "Alloc" ];
    (* language builtins *)
    mk_sig "assert" [] [ p "cond" TBool ] TUnit [];
    mk_sig "assert_eq" [ "T" ] [ p "a" (TName (["T"],[])); p "b" (TName (["T"],[])) ] TUnit [];
    mk_sig "assert_ne" [ "T" ] [ p "a" (TName (["T"],[])); p "b" (TName (["T"],[])) ] TUnit [];
    mk_sig "panic" [] [ p "msg" TStr ] TUnit [ EBase "Panic" ];
    mk_sig "fail" [ "E" ] [ p "err" (TName (["E"],[])) ] TUnit [ EFail (TName (["E"],[])) ];
    mk_sig "unreachable" [] [] TUnit [ EBase "Panic" ];
    mk_sig "todo" [] [] TUnit [ EBase "Panic" ];
    mk_sig "tiles" [] [ p "n" (tnum NUsize); p "size" (tnum NUsize) ] (tname "TileSeq" []) [];
  ] in
  let sigs = List.map (fun (sg : fn_sig) -> (sg.sg_name, sg)) sigs in
  (* aliases: bare names *)
  let all = ref [] in
  List.iter (fun (n, sg) -> all := (n, sg) :: !all) sigs;
  let add_alias alias full =
    match List.assoc_opt full sigs with
    | Some sg -> all := (alias, sg) :: !all
    | None -> ()
  in
  List.iter (fun (n, _) ->
    let short = match List.rev (String.split_on_char ':' n) with s :: _ when s <> "" -> s | _ -> n in
    add_alias short n;
    (match String.split_on_char ':' n with
     | "std" :: rest when rest <> [] ->
         let stripped = String.concat "::" (List.filter (fun x -> x <> "") rest) in
         add_alias stripped n
     | _ -> ()))
    sigs;
  builtin_sigs := List.rev !all
  end

(* builtin method signatures: (type name, method name) -> fn_sig *)
let builtin_methods : (string * string, fn_sig) Hashtbl.t = Hashtbl.create 64

let init_methods () =
  if Hashtbl.length builtin_methods > 0 then () else begin
  let reg ty name params ret effs =
    Hashtbl.replace builtin_methods (ty, name)
      (mk_sig name [ "T"; "K"; "V" ] params ret effs)
  in
  let self t = pown "self" t OBorrow in
  let selfmut t = pown "self" t OMut in
  let tstr = TStr in
  reg "String" "len" [ self tstr ] (tnum NUsize) [];
  reg "String" "is_empty" [ self tstr ] TBool [];
  reg "String" "split" [ self tstr; p "sep" TStr ] (tname "Vec" [ TStr ]) alloc;
  reg "String" "trim" [ self tstr ] TStr [];
  reg "String" "to_uppercase" [ self tstr ] TStr [];
  reg "String" "to_lowercase" [ self tstr ] TStr [];
  reg "String" "contains" [ self tstr; p "s" TStr ] TBool [];
  reg "String" "starts_with" [ self tstr; p "s" TStr ] TBool [];
  reg "String" "ends_with" [ self tstr; p "s" TStr ] TBool [];
  reg "String" "chars" [ self tstr ] (tname "Vec" [ TChar ]) alloc;
  reg "String" "to_string" [ self tstr ] TStr [];
  reg "String" "parse" [ self tstr ] (tname "Result" [ tnim_i32 (); TName (["IoError"],[]) ]) [];
  reg "String" "slice" [ self tstr; p "start" (tnum NUsize); p "end" (tnum NUsize) ] TStr [];
  reg "String" "replace" [ self tstr; p "from" TStr; p "to" TStr ] TStr [];
  (* Vec *)
  let tv = TName (["T"], []) in
  let vec_t = tname "Vec" [ tv ] in
  reg "Vec" "len" [ self vec_t ] (tnum NUsize) [];
  reg "Vec" "is_empty" [ self vec_t ] TBool [];
  reg "Vec" "push" [ selfmut vec_t; p "x" tv ] TUnit [];
  reg "Vec" "pop" [ selfmut vec_t ] (tname "Option" [ tv ]) [];
  reg "Vec" "get" [ self vec_t; p "i" (tnum NUsize) ] (tname "Option" [ tv ]) [];
  reg "Vec" "set" [ selfmut vec_t; p "i" (tnum NUsize); p "x" tv ] TUnit [];
  reg "Vec" "clear" [ selfmut vec_t ] TUnit [];
  reg "Vec" "insert" [ selfmut vec_t; p "i" (tnum NUsize); p "x" tv ] TUnit [];
  reg "Vec" "remove" [ selfmut vec_t; p "i" (tnum NUsize) ] tv [];
  reg "Vec" "contains" [ self vec_t; p "x" tv ] TBool [];
  reg "Vec" "iter" [ self vec_t ] (tname "Vec" [ tv ]) [];
  (* Tensor *)
  let tt = TTensor (TName (["T"],[]), [ DVar "N" ]) in
  reg "Tensor" "len" [ self tt ] (tnum NUsize) [];
  reg "Tensor" "dims" [ self tt ] (tname "Vec" [ tnim_usize () ]) [];
  reg "Tensor" "sum" [ self tt ] (TName (["T"],[])) [];
  reg "Tensor" "reshape" [ self tt; p "dims" (tname "Vec" [ tnim_usize () ]) ] tt alloc;
  reg "Tensor" "to_vec" [ self tt ] (tname "Vec" [ TName (["T"],[]) ]) alloc;
  reg "Tensor" "clone" [ self tt ] tt alloc;
  (* HashMap *)
  let hm = tname "HashMap" [ TName (["K"],[]); TName (["V"],[]) ] in
  reg "HashMap" "len" [ self hm ] (tnum NUsize) [];
  reg "HashMap" "is_empty" [ self hm ] TBool [];
  reg "HashMap" "insert" [ selfmut hm; p "k" (TName (["K"],[])); p "v" (TName (["V"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "HashMap" "get" [ self hm; p "k" (TName (["K"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "HashMap" "remove" [ selfmut hm; p "k" (TName (["K"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "HashMap" "contains_key" [ self hm; p "k" (TName (["K"],[])) ] TBool [];
  reg "HashMap" "keys" [ self hm ] (tname "Vec" [ TName (["K"],[]) ]) alloc;
  reg "HashMap" "values" [ self hm ] (tname "Vec" [ TName (["V"],[]) ]) alloc;
  reg "HashMap" "clear" [ selfmut hm ] TUnit [];
  (* BTreeMap *)
  let bm = tname "BTreeMap" [ TName (["K"],[]); TName (["V"],[]) ] in
  reg "BTreeMap" "len" [ self bm ] (tnum NUsize) [];
  reg "BTreeMap" "is_empty" [ self bm ] TBool [];
  reg "BTreeMap" "insert" [ selfmut bm; p "k" (TName (["K"],[])); p "v" (TName (["V"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "BTreeMap" "get" [ self bm; p "k" (TName (["K"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "BTreeMap" "remove" [ selfmut bm; p "k" (TName (["K"],[])) ] (tname "Option" [ TName (["V"],[]) ]) [];
  reg "BTreeMap" "contains_key" [ self bm; p "k" (TName (["K"],[])) ] TBool [];
  reg "BTreeMap" "keys" [ self bm ] (tname "Vec" [ TName (["K"],[]) ]) alloc;
  reg "BTreeMap" "values" [ self bm ] (tname "Vec" [ TName (["V"],[]) ]) alloc;
  (* HashSet / BTreeSet *)
  let hs = tname "HashSet" [ TName (["T"],[]) ] in
  reg "HashSet" "len" [ self hs ] (tnum NUsize) [];
  reg "HashSet" "insert" [ selfmut hs; p "x" (TName (["T"],[])) ] TBool [];
  reg "HashSet" "contains" [ self hs; p "x" (TName (["T"],[])) ] TBool [];
  reg "HashSet" "remove" [ selfmut hs; p "x" (TName (["T"],[])) ] TBool [];
  reg "HashSet" "to_vec" [ self hs ] (tname "Vec" [ TName (["T"],[]) ]) alloc;
  let bs = tname "BTreeSet" [ TName (["T"],[]) ] in
  reg "BTreeSet" "len" [ self bs ] (tnum NUsize) [];
  reg "BTreeSet" "insert" [ selfmut bs; p "x" (TName (["T"],[])) ] TBool [];
  reg "BTreeSet" "contains" [ self bs; p "x" (TName (["T"],[])) ] TBool [];
  reg "BTreeSet" "remove" [ selfmut bs; p "x" (TName (["T"],[])) ] TBool [];
  reg "BTreeSet" "to_vec" [ self bs ] (tname "Vec" [ TName (["T"],[]) ]) alloc;
  (* VecDeque *)
  let vd = tname "VecDeque" [ TName (["T"],[]) ] in
  reg "VecDeque" "len" [ self vd ] (tnum NUsize) [];
  reg "VecDeque" "push_back" [ selfmut vd; p "x" (TName (["T"],[])) ] TUnit [];
  reg "VecDeque" "push_front" [ selfmut vd; p "x" (TName (["T"],[])) ] TUnit [];
  reg "VecDeque" "pop_back" [ selfmut vd ] (tname "Option" [ TName (["T"],[]) ]) [];
  reg "VecDeque" "pop_front" [ selfmut vd ] (tname "Option" [ TName (["T"],[]) ]) [];
  reg "VecDeque" "get" [ self vd; p "i" (tnum NUsize) ] (tname "Option" [ TName (["T"],[]) ]) [];
  (* Path *)
  let pt = TName (["Path"],[]) in
  reg "Path" "exists" [ self pt ] TBool [ EBase "IO" ];
  reg "Path" "extension" [ self pt ] (tname "Option" [ TStr ]) [];
  reg "Path" "file_name" [ self pt ] (tname "Option" [ TStr ]) [];
  reg "Path" "parent" [ self pt ] (tname "Option" [ pt ]) [];
  reg "Path" "to_string" [ self pt ] TStr [];
  (* File *)
  let ft = TName (["File"],[]) in
  reg "File" "read_to_string" [ self ft ] (tname "Result" [ TStr; TName (["IoError"],[]) ]) [ EBase "IO"; EBase "Alloc" ];
  reg "File" "write_all" [ selfmut ft; p "s" TStr ] (tname "Result" [ TUnit; TName (["IoError"],[]) ]) [ EBase "IO" ];
  reg "File" "close" [ selfmut ft ] TUnit [ EBase "IO" ];
  (* Time *)
  let inst = TName (["Instant"],[]) in
  reg "Instant" "elapsed" [ self inst ] (TName (["Duration"],[])) [];
  reg "Instant" "duration_since" [ self inst; p "earlier" inst ] (TName (["Duration"],[])) [];
  let dur = TName (["Duration"],[]) in
  reg "Duration" "as_secs" [ self dur ] (tnum NU64) [];
  reg "Duration" "as_millis" [ self dur ] (tnum NU64) [];
  (* Command *)
  let cmd = TName (["Command"],[]) in
  reg "Command" "args" [ selfmut cmd; p "args" (tname "Vec" [ TStr ]) ] cmd [];
  reg "Command" "spawn" [ selfmut cmd ] (tname "Result" [ TUnit; TName (["IoError"],[]) ]) [ EBase "IO" ];
  reg "Command" "output" [ selfmut cmd ] (tname "Result" [ TStr; TName (["IoError"],[]) ]) [ EBase "IO"; EBase "Alloc" ];
  (* Channel *)
  let snd = TName (["Sender"], [ TName (["T"],[]) ]) in
  let rcv = TName (["Receiver"], [ TName (["T"],[]) ]) in
  reg "Sender" "send" [ self snd; p "v" (TName (["T"],[])) ] TUnit [ EBase "Threads" ];
  reg "Sender" "close" [ selfmut snd ] TUnit [ EBase "Threads" ];
  reg "Receiver" "recv" [ selfmut rcv ] (TName (["T"],[])) [ EBase "Threads" ];
  reg "Receiver" "try_recv" [ selfmut rcv ] (tname "Option" [ TName (["T"],[]) ]) [ EBase "Threads" ];
  (* Mutex *)
  let mx = TName (["Mutex"], [ TName (["T"],[]) ]) in
  reg "Mutex" "lock" [ selfmut mx ] (TName (["T"],[])) [ EBase "Threads" ];
  end
