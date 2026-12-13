(* value.ml — runtime values of Tessel *)

type numkind = Ast.numkind

type tdata =
  | TFloats of float array
  | TInts of int64 array
  | TBools of bool array
  | TChars of int array

type tensor = {
  mutable tdims : int array;
  tdata : tdata;
}

type vec = { mutable items : value array; mutable vlen : int }

and chan = {
  q : value Queue.t;
  cm : Mutex.t;
  cv : Condition.t;
  closed : bool ref;
}

and file_handle = {
  fic : in_channel option;
  foc : out_channel option;
  fpath : string;
}

and value =
  | VUnit
  | VBool of bool
  | VInt of int64 * numkind
  | VFloat of float * numkind
  | VChar of int
  | VStr of string
  | VArray of value array
  | VVec of vec
  | VTensor of tensor
  | VTuple of value list
  | VStruct of string * (string * value) list ref   (* reference semantics *)
  | VEnum of string list * string * value list
  | VClosure of vclosure
  | VFuture of vclosure
  | VBuiltin of string
  | VRange of value * value            (* iterator value *)
  | VSeq of value list                 (* finite sequence: tiles, results of iterators *)
  | VChan of chan
  | VFile of file_handle ref
  | VMap of (value, value) Hashtbl.t              (* HashMap<K,V> *)
  | VBMap of (value * value) list ref             (* BTreeMap<K,V> sorted *)
  | VSet of (value, unit) Hashtbl.t               (* HashSet<T> *)
  | VBSet of value list ref                       (* BTreeSet<T> sorted *)
  | VDeque of vec                                 (* VecDeque<T> *)
  | VCont of (value -> value)                     (* resume continuation *)
  | VCmd of string * string list ref
  | VInstant of float
  | VDuration of float
  | VMutex of value ref * Mutex.t
  | VThread of Thread.t
  | VTile of int * int                 (* start, size *)

and vclosure = {
  cname : string;
  cparams : string list;
  cbody : Ast.block;
  cenv : (string, value) Hashtbl.t;    (* captured environment (shared by reference) *)
}

(* ------------------------------------------------------------------ *)
(* Helpers                                                            *)
(* ------------------------------------------------------------------ *)

let vec_make () = { items = [||]; vlen = 0 }

let vec_push v x =
  if v.vlen = Array.length v.items then begin
    let cap = max 4 (Array.length v.items * 2) in
    let items = Array.make cap VUnit in
    Array.blit v.items 0 items 0 v.vlen;
    v.items <- items
  end;
  v.items.(v.vlen) <- x;
  v.vlen <- v.vlen + 1

let vec_get v i =
  if i < 0 || i >= v.vlen then None else Some v.items.(i)

let vec_set v i x =
  if i >= 0 && i < v.vlen then v.items.(i) <- x

let vec_to_list v = Array.to_list (Array.sub v.items 0 v.vlen)

let tensor_num_dims t = Array.length t.tdims

let tensor_numel t = Array.fold_left ( * ) 1 t.tdims

let tensor_strides dims =
  let n = Array.length dims in
  let s = Array.make n 1 in
  for i = n - 2 downto 0 do
    s.(i) <- s.(i + 1) * dims.(i + 1)
  done;
  s

let tensor_get_float (t : tensor) (i : int) : float =
  match t.tdata with
  | TFloats a -> a.(i)
  | TInts a -> Int64.to_float a.(i)
  | TBools a -> if a.(i) then 1.0 else 0.0
  | TChars a -> float_of_int a.(i)

let tensor_get_int (t : tensor) (i : int) : int64 =
  match t.tdata with
  | TInts a -> a.(i)
  | TFloats a -> Int64.of_float a.(i)
  | TBools a -> if a.(i) then 1L else 0L
  | TChars a -> Int64.of_int a.(i)

let tensor_set_float (t : tensor) (i : int) (v : float) =
  match t.tdata with
  | TFloats a -> a.(i) <- v
  | TInts a -> a.(i) <- Int64.of_float v
  | TBools a -> a.(i) <- v <> 0.0
  | TChars a -> a.(i) <- int_of_float v

let tensor_set_int (t : tensor) (i : int) (v : int64) =
  match t.tdata with
  | TInts a -> a.(i) <- v
  | TFloats a -> a.(i) <- Int64.to_float v
  | TBools a -> a.(i) <- v <> 0L
  | TChars a -> a.(i) <- Int64.to_int v

let tensor_get_value (t : tensor) (i : int) : value =
  match t.tdata with
  | TFloats a -> VFloat (a.(i), Ast.NF32)
  | TInts a -> VInt (a.(i), Ast.NI32)
  | TBools a -> VBool a.(i)
  | TChars a -> VChar a.(i)

let tensor_set_value (t : tensor) (i : int) (v : value) =
  match t.tdata, v with
  | TFloats a, VFloat (f, _) -> a.(i) <- f
  | TFloats a, VInt (n, _) -> a.(i) <- Int64.to_float n
  | TInts a, VInt (n, _) -> a.(i) <- n
  | TInts a, VFloat (f, _) -> a.(i) <- Int64.of_float f
  | TBools a, VBool b -> a.(i) <- b
  | TChars a, VChar c -> a.(i) <- c
  | _ -> failwith "tensor element type mismatch"

let tensor_make (kind : tdata) (dims : int array) : tensor =
  let n = Array.fold_left ( * ) 1 dims in
  let data =
    match kind with
    | TFloats _ -> TFloats (Array.make n 0.0)
    | TInts _ -> TInts (Array.make n 0L)
    | TBools _ -> TBools (Array.make n false)
    | TChars _ -> TChars (Array.make n 0)
  in
  { tdims = dims; tdata = data }

(* structural equality on data values (closures compare physically) *)
let rec value_equal (a : value) (b : value) : bool =
  match a, b with
  | VUnit, VUnit -> true
  | VBool x, VBool y -> x = y
  | VInt (x, _), VInt (y, _) -> x = y
  | VFloat (x, _), VFloat (y, _) -> x = y
  | VInt (x, _), VFloat (y, _) | VFloat (y, _), VInt (x, _) -> Int64.to_float x = y
  | VChar x, VChar y -> x = y
  | VStr x, VStr y -> x = y
  | VArray x, VArray y ->
      Array.length x = Array.length y && Array.for_all2 value_equal x y
  | VVec x, VVec y ->
      x.vlen = y.vlen
      && (try for i = 0 to x.vlen - 1 do if not (value_equal x.items.(i) y.items.(i)) then raise Exit done; true
          with Exit -> false)
  | VTensor x, VTensor y ->
      x.tdims = y.tdims
      && (let n = tensor_numel x in
          try for i = 0 to n - 1 do
            if not (value_equal (tensor_get_value x i) (tensor_get_value y i)) then raise Exit
          done; true
          with Exit -> false)
  | VTuple x, VTuple y ->
      List.length x = List.length y && List.for_all2 value_equal x y
  | VStruct (n1, f1), VStruct (n2, f2) ->
      n1 = n2 && List.length !f1 = List.length !f2
      && List.for_all2 (fun (k1, v1) (k2, v2) -> k1 = k2 && value_equal v1 v2) !f1 !f2
  | VEnum (p1, n1, a1), VEnum (p2, n2, a2) ->
      p1 = p2 && n1 = n2 && List.length a1 = List.length a2 && List.for_all2 value_equal a1 a2
  | VClosure c1, VClosure c2 -> c1 == c2
  | VFuture c1, VFuture c2 -> c1 == c2
  | VBuiltin x, VBuiltin y -> x = y
  | VRange (a1, b1), VRange (a2, b2) -> value_equal a1 a2 && value_equal b1 b2
  | VSeq x, VSeq y -> List.length x = List.length y && List.for_all2 value_equal x y
  | VChan x, VChan y -> x == y
  | VFile x, VFile y -> x == y
  | VMap a, VMap b -> a == b
  | VBMap a, VBMap b -> a == b
  | VSet a, VSet b -> a == b
  | VBSet a, VBSet b -> a == b
  | VDeque a, VDeque b -> a == b
  | VCont a, VCont b -> a == b
  | VInstant x, VInstant y -> x = y
  | VDuration x, VDuration y -> x = y
  | VTile (a1, s1), VTile (a2, s2) -> a1 = a2 && s1 = s2
  | _ -> false

let value_hash (v : value) : int = Hashtbl.hash v

let rec string_of_value (v : value) : string =
  match v with
  | VUnit -> "()"
  | VBool b -> string_of_bool b
  | VInt (n, _) -> Int64.to_string n
  | VFloat (f, _) ->
      if Float.is_integer f && Float.abs f < 1e15 then Printf.sprintf "%.1f" f
      else string_of_float f
  | VChar c ->
      if c < 0x110000 then
        Printf.sprintf "'%s'" (String.escaped (String.make 1 (Char.chr (c land 0xFF))))
      else Printf.sprintf "'\\u{%x}'" c
  | VStr s -> Printf.sprintf "%S" s
  | VArray a ->
      "[" ^ String.concat ", " (Array.to_list (Array.map string_of_value a)) ^ "]"
  | VVec v ->
      "[" ^ String.concat ", " (List.map string_of_value (vec_to_list v)) ^ "]"
  | VTensor t ->
      let n = tensor_numel t in
      let dims = String.concat ", " (Array.to_list (Array.map string_of_int t.tdims)) in
      let count = min n 16 in
      let items = ref [] in
      for i = count - 1 downto 0 do
        items := string_of_value (tensor_get_value t i) :: !items
      done;
      let suffix = if n > 16 then ", ..." else "" in
      Printf.sprintf "Tensor<%s>[%s%s]" dims (String.concat ", " !items) suffix
  | VTuple ts ->
      "(" ^ String.concat ", " (List.map string_of_value ts) ^ ")"
  | VStruct (name, fields) ->
      let fs = String.concat ", " (List.map (fun (k, v) -> k ^ ": " ^ string_of_value v) !fields) in
      name ^ " { " ^ fs ^ " }"
  | VEnum (_, name, []) -> name
  | VEnum (_, name, args) ->
      name ^ "(" ^ String.concat ", " (List.map string_of_value args) ^ ")"
  | VClosure c -> Printf.sprintf "<fn %s>" c.cname
  | VFuture c -> Printf.sprintf "<future %s>" c.cname
  | VBuiltin b -> Printf.sprintf "<builtin %s>" b
  | VRange (a, b) -> string_of_value a ^ ".." ^ string_of_value b
  | VSeq vs -> "<seq[" ^ string_of_int (List.length vs) ^ "]>"
  | VChan _ -> "<channel>"
  | VFile f -> Printf.sprintf "<file %s>" !f.fpath
  | VMap m -> Printf.sprintf "HashMap{%d}" (Hashtbl.length m)
  | VBMap m -> Printf.sprintf "BTreeMap{%d}" (List.length !m)
  | VSet s -> Printf.sprintf "HashSet{%d}" (Hashtbl.length s)
  | VBSet s -> Printf.sprintf "BTreeSet{%d}" (List.length !s)
  | VDeque v -> Printf.sprintf "VecDeque[%d]" v.vlen
  | VCont _ -> "<continuation>"
  | VCmd (c, _) -> Printf.sprintf "<command %s>" c
  | VInstant t -> Printf.sprintf "<instant %.3f>" t
  | VDuration s -> Printf.sprintf "<duration %.3fs>" s
  | VMutex _ -> "<mutex>"
  | VThread _ -> "<thread>"
  | VTile (start, size) -> Printf.sprintf "<tile %d..%d>" start (start + size)

(* value used for string concatenation (no quotes) *)
let rec flat_string_of_value (v : value) : string =
  match v with
  | VStr s -> s
  | VChar c when c < 0x110000 -> String.make 1 (Char.chr (c land 0xFF))
  | _ -> string_of_value v

let int_of_value (v : value) : int =
  match v with
  | VInt (n, _) -> Int64.to_int n
  | VFloat (f, _) -> int_of_float f
  | VBool true -> 1
  | VBool false -> 0
  | VChar c -> c
  | _ -> failwith "expected an integer value"

let int64_of_value (v : value) : int64 =
  match v with
  | VInt (n, _) -> n
  | VFloat (f, _) -> Int64.of_float f
  | VChar c -> Int64.of_int c
  | VBool b -> if b then 1L else 0L
  | _ -> failwith "expected a numeric value"

let float_of_value (v : value) : float =
  match v with
  | VFloat (f, _) -> f
  | VInt (n, _) -> Int64.to_float n
  | VChar c -> float_of_int c
  | VBool b -> if b then 1.0 else 0.0
  | _ -> failwith "expected a numeric value"

let truthy (v : value) : bool =
  match v with
  | VBool b -> b
  | _ -> failwith "expected a bool value"

(* Option / Result constructors *)
let v_some v = VEnum ([ "Option" ], "Some", [ v ])
let v_none = VEnum ([ "Option" ], "None", [])
let v_ok v = VEnum ([ "Result" ], "Ok", [ v ])
let v_err v = VEnum ([ "Result" ], "Err", [ v ])

let is_err = function VEnum (_, "Err", _) -> true | _ -> false
