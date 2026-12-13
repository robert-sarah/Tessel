(* builtins.ml — standard library of Tessel, implemented on the host runtime *)

open Value

(* the interpreter installs a closure-application function here so that
   builtins can call Tessel closures (thread::spawn, iter, etc.) *)
let eval_apply : (value -> value list -> value) ref =
  ref (fun _ _ -> failwith "interpreter not initialised")

(* effect operation dispatch: performs an algebraic effect (installed by interp) *)
let perform_op : (string -> value list -> value) ref =
  ref (fun name _ -> failwith ("unhandled effect " ^ name))

(* true while evaluating a comptime expression: effectful builtins are refused *)
let comptime_mode : bool ref = ref false

let pure_required name =
  if !comptime_mode then
    failwith (Printf.sprintf "%s: effect performed at comptime (must be pure)" name)

exception Bltin_panic of string

let panic msg = raise (Bltin_panic msg)

(* ------------------------------------------------------------------ *)
(* Small helpers                                                      *)
(* ------------------------------------------------------------------ *)

let v_int n = VInt (Int64.of_int n, Ast.NI32)
let v_usize n = VInt (Int64.of_int n, Ast.NUsize)
let v_float f = VFloat (f, Ast.NF64)
let v_bool b = VBool b
let v_str s = VStr s

let io_error name = VEnum ([ "IoError" ], name, [])

let value_compare a b = compare a b

let bset_insert (l : value list ref) (x : value) : bool =
  let rec go = function
    | [] -> false
    | y :: _ when value_compare x y = 0 -> true
    | y :: _ when value_compare x y < 0 -> false
    | _ :: rest -> go rest
  in
  if go !l then false
  else begin
    let rec ins = function
      | [] -> [ x ]
      | y :: rest when value_compare x y < 0 -> x :: y :: rest
      | y :: rest -> y :: ins rest
    in
    l := ins !l;
    true
  end

let bmap_insert (m : (value * value) list ref) (k : value) (v : value) : value option =
  let rec go = function
    | [] -> None
    | (k2, v2) :: rest when value_compare k k2 = 0 -> Some v2
    | (k2, _) :: _ when value_compare k k2 < 0 -> None
    | _ :: rest -> go rest
  in
  let old = go !m in
  let rec ins = function
    | [] -> [ (k, v) ]
    | (k2, v2) :: rest when value_compare k k2 = 0 -> (k, v) :: rest
    | (k2, v2) :: rest when value_compare k k2 < 0 -> (k, v) :: (k2, v2) :: rest
    | (k2, v2) :: rest -> (k2, v2) :: ins rest
  in
  m := ins !m;
  old

let bmap_remove (m : (value * value) list ref) (k : value) : value option =
  let rec go acc = function
    | [] -> None
    | (k2, v2) :: rest when value_compare k k2 = 0 -> m := List.rev_append acc rest; Some v2
    | e :: rest -> go (e :: acc) rest
  in
  go [] !m

let num_as_float = function
  | VInt (n, _) -> Int64.to_float n
  | VFloat (f, _) -> f
  | VChar c -> float_of_int c
  | VBool b -> if b then 1.0 else 0.0
  | _ -> failwith "expected a number"

let num_as_int = function
  | VInt (n, _) -> n
  | VFloat (f, _) -> Int64.of_float f
  | VChar c -> Int64.of_int c
  | VBool b -> if b then 1L else 0L
  | _ -> failwith "expected a number"

(* ------------------------------------------------------------------ *)
(* Tensor helpers                                                     *)
(* ------------------------------------------------------------------ *)

let tensor_of_arg v =
  match v with
  | VTensor t -> t
  | _ -> failwith "expected a tensor"

let dims_of_list (v : value) : int array =
  match v with
  | VArray a -> Array.map int_of_value a
  | VVec vec -> Array.of_list (List.map int_of_value (vec_to_list vec))
  | _ -> failwith "expected a list of dimensions"

let matmul (a : tensor) (b : tensor) : tensor =
  if Array.length a.tdims <> 2 || Array.length b.tdims <> 2 then
    failwith "matmul expects 2-D tensors";
  let m = a.tdims.(0) and k = a.tdims.(1) and k2 = b.tdims.(0) and n = b.tdims.(1) in
  if k <> k2 then
    panic (Printf.sprintf "E-SHAPE-001: incompatible shapes for matmul: [%d,%d] x [%d,%d]" m k k2 n);
  let out = tensor_make (TFloats [||]) [| m; n |] in
  for i = 0 to m - 1 do
    for j = 0 to n - 1 do
      let acc = ref 0.0 in
      for p = 0 to k - 1 do
        acc := !acc +. tensor_get_float a (i * k + p) *. tensor_get_float b (p * n + j)
      done;
      tensor_set_float out (i * n + j) !acc
    done
  done;
  out

let transpose (t : tensor) : tensor =
  if Array.length t.tdims <> 2 then failwith "transpose expects a 2-D tensor";
  let m = t.tdims.(0) and n = t.tdims.(1) in
  let out = tensor_make (TFloats [||]) [| n; m |] in
  for i = 0 to m - 1 do
    for j = 0 to n - 1 do
      tensor_set_value out (j * m + i) (tensor_get_value t (i * n + j))
    done
  done;
  out

(* elementwise tensor op with scalar broadcasting *)
let tensor_binop (op : string) (a : value) (b : value) : value =
  let elem_op x y =
    match op with
    | "+" -> x +. y | "-" -> x -. y | "*" -> x *. y
    | "/" -> if y = 0.0 then failwith "division by zero" else x /. y
    | "%" -> mod_float x y
    | _ -> failwith "unknown tensor op"
  in
  match a, b with
  | VTensor t, VTensor u when t.tdims = u.tdims ->
      let out = tensor_make (TFloats [||]) t.tdims in
      let n = tensor_numel t in
      for i = 0 to n - 1 do
        tensor_set_float out i (elem_op (tensor_get_float t i) (tensor_get_float u i))
      done;
      VTensor out
  | VTensor t, (VInt _ | VFloat _ | VChar _ | VBool _) ->
      let out = tensor_make (TFloats [||]) t.tdims in
      let sv = num_as_float b in
      let n2 = tensor_numel t in
      for i = 0 to n2 - 1 do
        tensor_set_float out i (elem_op (tensor_get_float t i) sv)
      done;
      VTensor out
  | (VInt _ | VFloat _ | VChar _ | VBool _), VTensor t ->
      let out = tensor_make (TFloats [||]) t.tdims in
      let sv = num_as_float a in
      let n2 = tensor_numel t in
      for i = 0 to n2 - 1 do
        tensor_set_float out i (elem_op sv (tensor_get_float t i))
      done;
      VTensor out
  | _ -> failwith "invalid operands for tensor operation"

(* ------------------------------------------------------------------ *)
(* Images (PPM P6 / PGM P5)                                           *)
(* ------------------------------------------------------------------ *)

let read_ppm (path : string) : value =
  pure_required "io::read_image";
  let ic = open_in_bin path in
  let read_token () =
    let b = Buffer.create 16 in
    let rec skip () =
      let c = input_char ic in
      if c = '#' then (while input_char ic <> '\n' do () done; skip ())
      else if c = ' ' || c = '\n' || c = '\t' || c = '\r' then skip ()
      else Buffer.add_char b c
    in
    let rec go () =
      try
        let c = input_char ic in
        if c = ' ' || c = '\n' || c = '\t' || c = '\r' then ()
        else (Buffer.add_char b c; go ())
      with End_of_file -> ()
    in
    skip (); go ();
    Buffer.contents b
  in
  let magic = read_token () in
  let w = int_of_string (read_token ()) in
  let h = int_of_string (read_token ()) in
  let maxv = if magic = "P6" || magic = "P5" then int_of_string (read_token ()) else 1 in
  ignore maxv;
  let channels = if magic = "P6" then 3 else 1 in
  let t = tensor_make (TInts [||]) [| h; w; channels |] in
  let n = w * h * channels in
  really_input_string ic 1 |> ignore;
  for i = 0 to n - 1 do
    let c = input_byte ic in
    tensor_set_int t i (Int64.of_int c)
  done;
  close_in ic;
  if magic <> "P6" && magic <> "P5" then failwith "unsupported image format (use PPM/PGM)";
  VTensor t

let write_ppm (path : string) (t : tensor) : unit =
  pure_required "io::write_image";
  let oc = open_out_bin path in
  let dims = t.tdims in
  let w = if Array.length dims > 1 then dims.(1) else dims.(0) in
  let h = dims.(0) in
  let channels = if Array.length dims > 2 then dims.(2) else 1 in
  Printf.fprintf oc (if channels = 3 then "P6\n%d %d\n255\n" else "P5\n%d %d\n255\n") w h;
  let n = tensor_numel t in
  for i = 0 to n - 1 do
    output_byte oc (Int64.to_int (tensor_get_int t i) land 0xFF)
  done;
  close_out oc

(* ------------------------------------------------------------------ *)
(* Method dispatch                                                    *)
(* ------------------------------------------------------------------ *)

let tag_of (v : value) : string =
  match v with
  | VStr _ -> "String"
  | VVec _ -> "Vec"
  | VDeque _ -> "VecDeque"
  | VTensor _ -> "Tensor"
  | VMap _ -> "HashMap"
  | VBMap _ -> "BTreeMap"
  | VSet _ -> "HashSet"
  | VBSet _ -> "BTreeSet"
  | VFile _ -> "File"
  | VCmd _ -> "Command"
  | VInstant _ -> "Instant"
  | VDuration _ -> "Duration"
  | VMutex _ -> "Mutex"
  | VChan _ -> "Sender"
  | VInt (_, k) -> Ast.numkind_to_string k
  | VFloat (_, k) -> Ast.numkind_to_string k
  | VBool _ -> "bool"
  | VChar _ -> "char"
  | VEnum (_, n, _) -> n
  | VStruct (n, _) -> n
  | _ -> "?"


(* ------------------------------------------------------------------ *)
(* Built-in functions                                                *)
(* ------------------------------------------------------------------ *)

let invoke (name : string) (args : value list) : value option =
  let n = List.length args in
  let arg i = List.nth args i in
  let ok v = Some v in
  match name, n with
  (* tensors *)
  | ("tensor::zeros" | "zeros"), 1 ->
      let dims = dims_of_list (arg 0) in
      ok (VTensor (tensor_make (TFloats [||]) dims))
  | ("tensor::ones" | "ones"), 1 ->
      let dims = dims_of_list (arg 0) in
      let t = tensor_make (TFloats [||]) dims in
      let k = tensor_numel t in
      for i = 0 to k - 1 do tensor_set_float t i 1.0 done;
      ok (VTensor t)
  | ("tensor::randn" | "randn"), 1 ->
      pure_required "randn";
      let dims = dims_of_list (arg 0) in
      let t = tensor_make (TFloats [||]) dims in
      let k = tensor_numel t in
      let state = Random.State.make_self_init () in
      for i = 0 to k - 1 do
        (* Box-Muller *)
        let u1 = max 1e-12 (Random.State.float state 1.0) in
        let u2 = Random.State.float state 1.0 in
        let z = sqrt (-2.0 *. log u1) *. cos (2.0 *. Float.pi *. u2) in
        tensor_set_float t i z
      done;
      ok (VTensor t)
  | ("tensor::from_slice" | "from_slice"), 1 ->
      let items =
        match arg 0 with
        | VVec v -> vec_to_list v
        | VArray a -> Array.to_list a
        | VTensor t ->
            let k = tensor_numel t in
            List.init k (fun i -> tensor_get_value t i)
        | _ -> failwith "from_slice expects a slice"
      in
      let t = tensor_make (TFloats [||]) [| List.length items |] in
      List.iteri (fun i v -> tensor_set_value t i v) items;
      ok (VTensor t)
  | "tensor::reshape", 2 ->
      let t = tensor_of_arg (arg 0) in
      let dims = dims_of_list (arg 1) in
      if Array.fold_left ( * ) 1 dims <> tensor_numel t then
        panic "E-SHAPE-001: reshape changes the number of elements";
      ok (VTensor { t with tdims = dims })
  | ("matmul" | "tensor::matmul"), 2 ->
      ok (VTensor (matmul (tensor_of_arg (arg 0)) (tensor_of_arg (arg 1))))
  | ("tensor::transpose" | "transpose"), 1 ->
      ok (VTensor (transpose (tensor_of_arg (arg 0))))
  (* io *)
  | ("std::io::print" | "io::print" | "print"), 1 ->
      pure_required "print";
      print_string (flat_string_of_value (arg 0)); flush stdout; ok VUnit
  | ("std::io::println" | "io::println" | "println"), 1 ->
      pure_required "println";
      print_endline (flat_string_of_value (arg 0)); ok VUnit
  | ("std::io::read_file" | "io::read_file" | "read_file"), 1 ->
      pure_required "read_file";
      let path = flat_string_of_value (arg 0) in
      (try
         let ic = open_in_bin path in
         let len = in_channel_length ic in
         let s = really_input_string ic len in
         close_in ic;
         ok (v_ok (VStr s))
       with Sys_error _ -> ok (v_err (io_error "NotFound")))
  | ("std::io::write_file" | "io::write_file" | "write_file"), 2 ->
      pure_required "write_file";
      let path = flat_string_of_value (arg 0) in
      (try
         let oc = open_out_bin path in
         output_string oc (flat_string_of_value (arg 1));
         close_out oc;
         ok (v_ok VUnit)
       with Sys_error _ -> ok (v_err (io_error "PermissionDenied")))
  | ("std::io::read_image" | "io::read_image" | "read_image"), 1 ->
      let path = flat_string_of_value (arg 0) in
      (try ok (v_ok (read_ppm path)) with _ -> ok (v_err (io_error "InvalidData")))
  | ("std::io::write_image" | "io::write_image" | "write_image"), 2 ->
      let path = flat_string_of_value (arg 0) in
      (try
         write_ppm path (tensor_of_arg (arg 1));
         ok (v_ok VUnit)
       with _ -> ok (v_err (io_error "PermissionDenied")))
  | ("std::io::stdin" | "io::stdin" | "stdin"), 0 ->
      pure_required "stdin";
      ok (VStr (read_line ()))
  | ("std::io::stdout" | "io::stdout" | "stdout"), 0 -> ok (VStr "<stdout>")
  (* fs *)
  | ("std::fs::open" | "fs::open" | "open_file"), 1 ->
      pure_required "fs::open";
      let path = flat_string_of_value (arg 0) in
      (try
         let oc = open_out_gen [ Open_wronly; Open_creat; Open_append; Open_binary ] 0o644 path in
         ok (v_ok (VFile (ref { fic = None; foc = Some oc; fpath = path })))
       with Sys_error _ -> ok (v_err (io_error "NotFound")))
  | ("std::fs::read_dir" | "fs::read_dir" | "read_dir"), 1 ->
      pure_required "fs::read_dir";
      let path = flat_string_of_value (arg 0) in
      (try
         let entries = Sys.readdir path in
         let v = vec_make () in
         Array.iter (fun e -> vec_push v (VStr e)) entries;
         ok (v_ok (VVec v))
       with Sys_error _ -> ok (v_err (io_error "NotFound")))
  | ("std::fs::metadata" | "fs::metadata"), 1 ->
      pure_required "fs::metadata";
      let path = flat_string_of_value (arg 0) in
      (try
         let st = Unix.stat path in
         ok (v_ok (VStruct ("Metadata", ref [ ("size", v_int st.Unix.st_size);
                                          ("is_dir", VBool (st.Unix.st_kind = Unix.S_DIR)) ])))
       with Unix.Unix_error _ -> ok (v_err (io_error "NotFound")))
  | ("std::fs::remove" | "fs::remove" | "remove_file"), 1 ->
      pure_required "fs::remove";
      let path = flat_string_of_value (arg 0) in
      (try Sys.remove path; ok (v_ok VUnit)
       with Sys_error _ -> ok (v_err (io_error "NotFound")))
  | ("std::fs::rename" | "fs::rename" | "rename_file"), 2 ->
      pure_required "fs::rename";
      (try
         Sys.rename (flat_string_of_value (arg 0)) (flat_string_of_value (arg 1));
         ok (v_ok VUnit)
       with Sys_error _ -> ok (v_err (io_error "NotFound")))
  (* net *)
  | ("net::TcpListener::bind" | "TcpListener::bind"), 1 ->
      pure_required "net";
      let addr = flat_string_of_value (arg 0) in
      let host, port =
        match String.split_on_char ':' addr with
        | [ h; p ] -> (h, int_of_string p)
        | [ p ] -> ("0.0.0.0", int_of_string p)
        | _ -> failwith "bind expects host:port"
      in
      let entry = try Unix.gethostbyname host with Not_found -> Unix.gethostbyname "0.0.0.0" in
      let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
      Unix.setsockopt sock Unix.SO_REUSEADDR true;
      Unix.bind sock (Unix.ADDR_INET (entry.Unix.h_addr_list.(0), port));
      Unix.listen sock 16;
      ok (v_ok (VStruct ("TcpListener", ref [ ("fd", VInt (Int64.of_int (Obj.magic sock), Ast.NI32)) ])))
  | ("net::TcpStream::connect" | "TcpStream::connect"), 1 ->
      pure_required "net";
      let addr = flat_string_of_value (arg 0) in
      let host, port =
        match String.split_on_char ':' addr with
        | [ h; p ] -> (h, int_of_string p)
        | _ -> failwith "connect expects host:port"
      in
      (try
         let entry = Unix.gethostbyname host in
         let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
         Unix.connect sock (Unix.ADDR_INET (entry.Unix.h_addr_list.(0), port));
         ok (v_ok (VStruct ("TcpStream", ref [ ("fd", VInt (Int64.of_int (Obj.magic sock), Ast.NI32)) ])))
       with Unix.Unix_error (e, _, _) ->
         ok (v_err (io_error (if e = Unix.ECONNREFUSED then "ConnectionRefused" else "Other"))))
  | ("net::HttpServer::bind" | "HttpServer::bind"), 1 ->
      pure_required "net";
      let addr = flat_string_of_value (arg 0) in
      let host, port =
        match String.split_on_char ':' addr with
        | [ h; p ] -> (h, int_of_string p)
        | _ -> failwith "bind expects host:port"
      in
      let entry = try Unix.gethostbyname host with Not_found -> Unix.gethostbyname "0.0.0.0" in
      let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
      Unix.setsockopt sock Unix.SO_REUSEADDR true;
      Unix.bind sock (Unix.ADDR_INET (entry.Unix.h_addr_list.(0), port));
      Unix.listen sock 16;
      ok (v_ok (VStruct ("HttpServer", ref [ ("fd", VInt (Int64.of_int (Obj.magic sock), Ast.NI32)) ])))
  (* threads / sync *)
  | ("thread::spawn" | "spawn_thread"), 1 ->
      pure_required "thread::spawn";
      let f = arg 0 in
      let th = Thread.create (fun () -> try ignore (!eval_apply f []) with _ -> ()) () in
      ok (VThread th)
  | ("thread::sleep" | "sleep"), 1 ->
      pure_required "thread::sleep";
      let secs =
        match arg 0 with
        | VDuration d -> d
        | v -> num_as_float v
      in
      Thread.delay secs; ok VUnit
  | ("thread::current_id" | "current_id"), 0 ->
      ok (VInt (Int64.of_int (Thread.id (Thread.self ())), Ast.NU64))
  | ("channel" | "sync::channel"), 0 ->
      pure_required "channel";
      ok (VChan { q = Queue.create (); cm = Mutex.create (); cv = Condition.create ();
                  closed = ref false })
  | ("Mutex::new" | "sync::Mutex::new"), 1 ->
      ok (VMutex (ref (arg 0), Mutex.create ()))
  (* time *)
  | ("time::now" | "now"), 0 -> ok (VInstant (Unix.gettimeofday ()))
  | ("Duration::from_secs" | "from_secs"), 1 ->
      ok (VDuration (Int64.to_float (num_as_int (arg 0))))
  | ("Duration::from_millis" | "from_millis"), 1 ->
      ok (VDuration (Int64.to_float (num_as_int (arg 0)) /. 1000.0))
  (* math *)
  | ("math::sqrt" | "sqrt"), 1 -> ok (v_float (sqrt (num_as_float (arg 0))))
  | ("math::abs" | "abs"), 1 ->
      (match arg 0 with
       | VInt (i, k) -> ok (VInt (Int64.abs i, k))
       | v -> ok (v_float (abs_float (num_as_float v))))
  | ("math::pow" | "pow"), 2 -> ok (v_float (Float.pow (num_as_float (arg 0)) (num_as_float (arg 1))))
  | ("math::sin" | "sin"), 1 -> ok (v_float (sin (num_as_float (arg 0))))
  | ("math::cos" | "cos"), 1 -> ok (v_float (cos (num_as_float (arg 0))))
  | ("math::tan" | "tan"), 1 -> ok (v_float (tan (num_as_float (arg 0))))
  | ("math::exp" | "exp"), 1 -> ok (v_float (exp (num_as_float (arg 0))))
  | ("math::log" | "log"), 1 -> ok (v_float (log (num_as_float (arg 0))))
  | ("math::floor" | "floor"), 1 -> ok (v_float (floor (num_as_float (arg 0))))
  | ("math::ceil" | "ceil"), 1 -> ok (v_float (ceil (num_as_float (arg 0))))
  | ("math::pi" | "pi"), 0 -> ok (v_float Float.pi)
  | ("math::e" | "euler"), 0 -> ok (v_float (exp 1.0))
  | ("math::min" | "min2"), 2 ->
      ok (if value_compare (arg 0) (arg 1) <= 0 then arg 0 else arg 1)
  | ("math::max" | "max2"), 2 ->
      ok (if value_compare (arg 0) (arg 1) >= 0 then arg 0 else arg 1)
  (* strings / paths *)
  | ("String::new" | "string_new"), 0 -> ok (VStr "")
  | ("String::from" | "string_from"), 1 -> ok (VStr (flat_string_of_value (arg 0)))
  | ("Path::new" | "path_new"), 1 -> ok (VStr (flat_string_of_value (arg 0)))
  (* collections *)
  | ("Vec::new" | "vec_new"), 0 -> ok (VVec (vec_make ()))
  | ("HashMap::new" | "hashmap_new"), 0 -> ok (VMap (Hashtbl.create 8))
  | ("BTreeMap::new" | "btreemap_new"), 0 -> ok (VBMap (ref []))
  | ("HashSet::new" | "hashset_new"), 0 -> ok (VSet (Hashtbl.create 8))
  | ("BTreeSet::new" | "btreeset_new"), 0 -> ok (VBSet (ref []))
  | ("VecDeque::new" | "vecdeque_new"), 0 -> ok (VDeque (vec_make ()))
  (* process *)
  | ("process::exit" | "exit"), 1 ->
      pure_required "process::exit";
      exit (Int64.to_int (num_as_int (arg 0)))
  | ("process::env::var" | "env_var"), 1 ->
      pure_required "env::var";
      let name = flat_string_of_value (arg 0) in
      (try ok (v_ok (VStr (Sys.getenv name)))
       with Not_found -> ok (v_err (io_error "NotFound")))
  | ("process::args" | "program_args"), 0 ->
      let v = vec_make () in
      Array.iter (fun a -> vec_push v (VStr a)) Sys.argv;
      ok (VVec v)
  | ("process::Command::new" | "command_new"), 1 ->
      ok (VCmd (flat_string_of_value (arg 0), ref []))
  (* language builtins *)
  | ("assert" | "std::assert"), 1 ->
      if not (truthy (arg 0)) then panic "assertion failed";
      ok VUnit
  | ("assert_eq" | "std::assert_eq"), 2 ->
      if not (value_equal (arg 0) (arg 1)) then
        panic (Printf.sprintf "assertion failed: %s != %s"
                 (string_of_value (arg 0)) (string_of_value (arg 1)));
      ok VUnit
  | ("assert_ne" | "std::assert_ne"), 2 ->
      if value_equal (arg 0) (arg 1) then
        panic (Printf.sprintf "assertion failed: both values are %s" (string_of_value (arg 0)));
      ok VUnit
  | "panic", 1 -> panic (flat_string_of_value (arg 0))
  | "fail", 1 -> Some (!perform_op "Fail" [ arg 0 ])
  | "unreachable", 0 -> panic "unreachable code executed"
  | "todo", 0 -> panic "not yet implemented"
  | "tiles", 2 ->
      let total = int_of_value (arg 0) in
      let size = int_of_value (arg 1) in
      let v = ref [] in
      let start = ref 0 in
      while !start < total do
        let sz = min size (total - !start) in
        v := VTile (!start, sz) :: !v;
        start := !start + size
      done;
      ok (VSeq (List.rev !v))
  | _ -> None

(* ------------------------------------------------------------------ *)
(* Built-in methods                                                   *)
(* ------------------------------------------------------------------ *)

let invoke_method (name : string) (recv : value) (args : value list) : value option =
  let n = List.length args in
  let arg i = List.nth args i in
  let ok v = Some v in
  match name, n with
  (* String *)
  | "len", 0 -> (match recv with VStr s -> ok (v_usize (String.length s)) | VVec v -> ok (v_usize v.vlen) | VDeque v -> ok (v_usize v.vlen) | VTensor t -> ok (v_usize (tensor_numel t)) | VMap m -> ok (v_usize (Hashtbl.length m)) | VBMap m -> ok (v_usize (List.length !m)) | VSet s -> ok (v_usize (Hashtbl.length s)) | VBSet s -> ok (v_usize (List.length !s)) | _ -> None)
  | "is_empty", 0 ->
      (match recv with
       | VStr s -> ok (v_bool (s = ""))
       | VVec v -> ok (v_bool (v.vlen = 0))
       | VDeque v -> ok (v_bool (v.vlen = 0))
       | VMap m -> ok (v_bool (Hashtbl.length m = 0))
       | VBMap m -> ok (v_bool (!m = []))
       | _ -> None)
  | "split", 1 ->
      (match recv with
       | VStr s ->
           let parts = String.split_on_char (String.get (flat_string_of_value (arg 0)) 0) s in
           let v = vec_make () in
           List.iter (fun p -> vec_push v (VStr p)) parts;
           ok (VVec v)
       | _ -> None)
  | "trim", 0 -> (match recv with VStr s -> ok (VStr (String.trim s)) | _ -> None)
  | "to_uppercase", 0 -> (match recv with VStr s -> ok (VStr (String.uppercase_ascii s)) | _ -> None)
  | "to_lowercase", 0 -> (match recv with VStr s -> ok (VStr (String.lowercase_ascii s)) | _ -> None)
  | "contains", 1 ->
      (match recv with
       | VStr s -> ok (v_bool (let sub = flat_string_of_value (arg 0) in
                    let ls = String.length s and lsub = String.length sub in
                    let rec go i = i + lsub <= ls && (String.sub s i lsub = sub || go (i + 1)) in
                    lsub = 0 || go 0))
       | VVec v -> ok (v_bool (List.exists (fun x -> value_equal x (arg 0)) (vec_to_list v)))
       | VSet s -> ok (v_bool (Hashtbl.mem s (arg 0)))
       | VBSet s -> ok (v_bool (bset_insert (ref []) (arg 0) |> fun _ ->
                    List.exists (fun x -> value_compare x (arg 0) = 0) !s))
       | _ -> None)
  | "starts_with", 1 ->
      (match recv with
       | VStr s -> let p = flat_string_of_value (arg 0) in
           ok (v_bool (String.length s >= String.length p
                       && String.sub s 0 (String.length p) = p))
       | _ -> None)
  | "ends_with", 1 ->
      (match recv with
       | VStr s -> let p = flat_string_of_value (arg 0) in
           let ls = String.length s and lp = String.length p in
           ok (v_bool (ls >= lp && String.sub s (ls - lp) lp = p))
       | _ -> None)
  | "chars", 0 ->
      (match recv with
       | VStr s ->
           let v = vec_make () in
           String.iter (fun c -> vec_push v (VChar (Char.code c))) s;
           ok (VVec v)
       | _ -> None)
  | "to_string", 0 -> ok (VStr (flat_string_of_value recv))
  | "parse", 0 ->
      (match recv with
       | VStr s ->
           (try ok (v_ok (VInt (Int64.of_string (String.trim s), Ast.NI32)))
            with _ -> ok (v_err (io_error "InvalidData")))
       | _ -> None)
  | "slice", 2 ->
      (match recv with
       | VStr s ->
           let a = int_of_value (arg 0) and b = int_of_value (arg 1) in
           let a = max 0 a and b = min (String.length s) b in
           ok (VStr (if b <= a then "" else String.sub s a (b - a)))
       | _ -> None)
  | "replace", 2 ->
      (match recv with
       | VStr s ->
           let src = flat_string_of_value (arg 0) and dst = flat_string_of_value (arg 1) in
           let ls = String.length s and lsrc = String.length src in
           let b = Buffer.create (String.length s) in
           let rec go i =
             if i >= ls then ()
             else if lsrc > 0 && i + lsrc <= ls && String.sub s i lsrc = src then
               (Buffer.add_string b dst; go (i + lsrc))
             else (Buffer.add_char b s.[i]; go (i + 1))
           in
           go 0;
           ok (VStr (Buffer.contents b))
       | _ -> None)
  (* Vec / VecDeque *)
  | "push", 1 ->
      (match recv with
       | VVec v -> vec_push v (arg 0); ok VUnit
       | VDeque v -> vec_push v (arg 0); ok VUnit
       | _ -> None)
  | "pop", 0 ->
      (match recv with
       | VVec v when v.vlen > 0 ->
           let x = v.items.(v.vlen - 1) in
           v.vlen <- v.vlen - 1; ok (v_some x)
       | VVec _ -> ok v_none
       | _ -> None)
  | "get", 1 ->
      (match recv with
       | VVec v -> (match vec_get v (int_of_value (arg 0)) with Some x -> ok (v_some x) | None -> ok v_none)
       | VDeque v -> (match vec_get v (int_of_value (arg 0)) with Some x -> ok (v_some x) | None -> ok v_none)
       | VMap m -> (match Hashtbl.find_opt m (arg 0) with Some x -> ok (v_some x) | None -> ok v_none)
       | VBMap m -> (match List.assoc_opt (arg 0) !m with Some x -> ok (v_some x) | None -> ok v_none)
       | _ -> None)
  | "set", 2 ->
      (match recv with
       | VVec v -> vec_set v (int_of_value (arg 0)) (arg 1); ok VUnit
       | _ -> None)
  | "clear", 0 ->
      (match recv with
       | VVec v -> v.vlen <- 0; ok VUnit
       | VDeque v -> v.vlen <- 0; ok VUnit
       | VMap m -> Hashtbl.clear m; ok VUnit
       | VBMap m -> m := []; ok VUnit
       | VSet s -> Hashtbl.clear s; ok VUnit
       | VBSet s -> s := []; ok VUnit
       | _ -> None)
  | "insert", 2 ->
      (match recv with
       | VMap m ->
           let old = Hashtbl.find_opt m (arg 0) in
           Hashtbl.replace m (arg 0) (arg 1);
           (match old with Some x -> ok (v_some x) | None -> ok v_none)
       | VBMap m ->
           let old = bmap_insert m (arg 0) (arg 1) in
           (match old with Some x -> ok (v_some x) | None -> ok v_none)
       | VSet s -> ok (v_bool (let existed = Hashtbl.mem s (arg 0) in
                    Hashtbl.replace s (arg 0) (); not existed))
       | VBSet s -> ok (v_bool (bset_insert s (arg 0)))
       | VVec v when n = 2 ->
           (* insert at position *)
           let i = int_of_value (arg 0) in
           let i = max 0 (min i v.vlen) in
           vec_push v (arg 1);
           for j = v.vlen - 1 downto i + 1 do v.items.(j) <- v.items.(j - 1) done;
           v.items.(i) <- arg 1;
           ok VUnit
       | _ -> None)
  | "remove", 1 ->
      (match recv with
       | VMap m ->
           (match Hashtbl.find_opt m (arg 0) with
            | Some x -> Hashtbl.remove m (arg 0); ok (v_some x)
            | None -> ok v_none)
       | VBMap m -> (match bmap_remove m (arg 0) with Some x -> ok (v_some x) | None -> ok v_none)
       | VSet s ->
           let existed = Hashtbl.mem s (arg 0) in
           Hashtbl.remove s (arg 0); ok (v_bool existed)
       | VBSet s ->
           let rec go acc = function
             | [] -> (s := List.rev acc; false)
             | y :: rest when value_compare y (arg 0) = 0 -> s := List.rev_append acc rest; true
             | y :: rest -> go (y :: acc) rest
           in
           ok (v_bool (go [] !s))
       | VVec v ->
           let i = int_of_value (arg 0) in
           if i < 0 || i >= v.vlen then ok v_none
           else begin
             let x = v.items.(i) in
             for j = i to v.vlen - 2 do v.items.(j) <- v.items.(j + 1) done;
             v.vlen <- v.vlen - 1;
             ok (v_some x)
           end
       | _ -> None)
  | "contains_key", 1 ->
      (match recv with
       | VMap m -> ok (v_bool (Hashtbl.mem m (arg 0)))
       | VBMap m -> ok (v_bool (List.mem_assoc (arg 0) !m))
       | _ -> None)
  | "keys", 0 ->
      (match recv with
       | VMap m -> let v = vec_make () in Hashtbl.iter (fun k _ -> vec_push v k) m; ok (VVec v)
       | VBMap m -> let v = vec_make () in List.iter (fun (k, _) -> vec_push v k) !m; ok (VVec v)
       | _ -> None)
  | "values", 0 ->
      (match recv with
       | VMap m -> let v = vec_make () in Hashtbl.iter (fun _ x -> vec_push v x) m; ok (VVec v)
       | VBMap m -> let v = vec_make () in List.iter (fun (_, x) -> vec_push v x) !m; ok (VVec v)
       | _ -> None)
  | "iter", 0 ->
      (match recv with
       | VVec v -> ok (VSeq (vec_to_list v))
       | VDeque v -> ok (VSeq (vec_to_list v))
       | VTensor t ->
           let k = tensor_numel t in
           ok (VSeq (List.init k (fun i -> tensor_get_value t i)))
       | _ -> None)
  | "to_vec", 0 ->
      (match recv with
       | VTensor t ->
           let k = tensor_numel t in
           let v = vec_make () in
           for i = 0 to k - 1 do vec_push v (tensor_get_value t i) done;
           ok (VVec v)
       | VSet s -> let v = vec_make () in Hashtbl.iter (fun k () -> vec_push v k) s; ok (VVec v)
       | VBSet s -> let v = vec_make () in List.iter (fun k -> vec_push v k) !s; ok (VVec v)
       | _ -> None)
  | "dims", 0 ->
      (match recv with
       | VTensor t ->
           let v = vec_make () in
           Array.iter (fun d -> vec_push v (v_usize d)) t.tdims;
           ok (VVec v)
       | _ -> None)
  | "sum", 0 ->
      (match recv with
       | VTensor t ->
           let k = tensor_numel t in
           (match t.tdata with
            | TInts _ ->
                let acc = ref 0L in
                for i = 0 to k - 1 do acc := Int64.add !acc (tensor_get_int t i) done;
                ok (VInt (!acc, Ast.NI64))
            | _ ->
                let acc = ref 0.0 in
                for i = 0 to k - 1 do acc := !acc +. tensor_get_float t i done;
                ok (v_float !acc))
       | _ -> None)
  | "reshape", 1 ->
      (match recv with
       | VTensor t ->
           let dims = dims_of_list (arg 0) in
           if Array.fold_left ( * ) 1 dims <> tensor_numel t then
             panic "E-SHAPE-001: reshape changes the number of elements";
           ok (VTensor { t with tdims = dims })
       | _ -> None)
  | "clone", 0 ->
      (match recv with
       | VTensor t ->
           let out = tensor_make t.tdata t.tdims in
           let k = tensor_numel t in
           for i = 0 to k - 1 do tensor_set_value out i (tensor_get_value t i) done;
           ok (VTensor out)
       | _ -> None)
  (* VecDeque extras *)
  | "push_back", 1 -> (match recv with VDeque v -> vec_push v (arg 0); ok VUnit | VVec v -> vec_push v (arg 0); ok VUnit | _ -> None)
  | "push_front", 1 ->
      (match recv with
       | VDeque v -> vec_push v (arg 0);
           for j = v.vlen - 1 downto 1 do v.items.(j) <- v.items.(j - 1) done;
           v.items.(0) <- arg 0; ok VUnit
       | _ -> None)
  | "pop_back", 0 ->
      (match recv with
       | VDeque v when v.vlen > 0 -> let x = v.items.(v.vlen - 1) in v.vlen <- v.vlen - 1; ok (v_some x)
       | VDeque _ -> ok v_none
       | _ -> None)
  | "pop_front", 0 ->
      (match recv with
       | VDeque v when v.vlen > 0 ->
           let x = v.items.(0) in
           for j = 0 to v.vlen - 2 do v.items.(j) <- v.items.(j + 1) done;
           v.vlen <- v.vlen - 1; ok (v_some x)
       | VDeque _ -> ok v_none
       | _ -> None)
  (* Path *)
  | "exists", 0 -> pure_required "exists"; ok (v_bool (Sys.file_exists (flat_string_of_value recv)))
  | "extension", 0 ->
      (match recv with
       | VStr s ->
           (match Filename.extension s with
            | "" -> ok v_none
            | e -> ok (v_some (VStr (String.sub e 1 (String.length e - 1)))))
       | _ -> None)
  | "file_name", 0 ->
      (match recv with
       | VStr s -> ok (v_some (VStr (Filename.basename s)))
       | _ -> None)
  | "parent", 0 ->
      (match recv with
       | VStr s -> ok (v_some (VStr (Filename.dirname s)))
       | _ -> None)
  (* File *)
  | "read_to_string", 0 ->
      (match recv with
       | VFile f ->
           pure_required "read_to_string";
           (match !f.fic with
            | Some ic ->
                (try
                   let len = in_channel_length ic in
                   ok (v_ok (VStr (really_input_string ic len)))
                 with _ -> ok (v_err (io_error "InvalidData")))
            | None ->
                (try
                   let ic = open_in_bin !f.fpath in
                   let len = in_channel_length ic in
                   let s = really_input_string ic len in
                   close_in ic; ok (v_ok (VStr s))
                 with _ -> ok (v_err (io_error "NotFound"))))
       | _ -> None)
  | "write_all", 1 ->
      (match recv with
       | VFile f ->
           pure_required "write_all";
           (match !f.foc with
            | Some oc -> output_string oc (flat_string_of_value (arg 0)); flush oc; ok (v_ok VUnit)
            | None -> ok (v_err (io_error "PermissionDenied")))
       | _ -> None)
  | "close", 0 ->
      (match recv with
       | VFile f ->
           (match !f.fic with Some ic -> close_in ic | None -> ());
           (match !f.foc with Some oc -> close_out oc | None -> ());
           ok VUnit
       | _ -> None)
  (* Instant / Duration *)
  | "elapsed", 0 ->
      (match recv with
       | VInstant t -> ok (VDuration (Unix.gettimeofday () -. t))
       | _ -> None)
  | "duration_since", 1 ->
      (match recv, arg 0 with
       | VInstant a, VInstant b -> ok (VDuration (abs_float (a -. b)))
       | _ -> None)
  | "as_secs", 0 -> (match recv with VDuration d -> ok (VInt (Int64.of_float d, Ast.NU64)) | _ -> None)
  | "as_millis", 0 -> (match recv with VDuration d -> ok (VInt (Int64.of_float (d *. 1000.0), Ast.NU64)) | _ -> None)
  (* Command *)
  | "args", 1 ->
      (match recv with
       | VCmd (_, acc) ->
           (match arg 0 with
            | VVec v -> acc := !acc @ List.map flat_string_of_value (vec_to_list v)
            | VArray a -> acc := !acc @ List.map flat_string_of_value (Array.to_list a)
            | v -> acc := !acc @ [ flat_string_of_value v ]);
           ok recv
       | _ -> None)
  | "spawn", 0 ->
      (match recv with
       | VCmd (prog, argsr) ->
           pure_required "Command::spawn";
           let argv = Array.of_list (prog :: !argsr) in
           let pid = Unix.create_process prog argv Unix.stdin Unix.stdout Unix.stderr in
           ignore pid;
           ok (v_ok VUnit)
       | _ -> None)
  | "output", 0 ->
      (match recv with
       | VCmd (prog, argsr) ->
           pure_required "Command::output";
           let argv = Array.of_list (prog :: !argsr) in
           let tmp = Filename.temp_file "tessel" ".out" in
           let oc = open_out tmp in
           let pid = Unix.create_process prog argv Unix.stdin (Unix.descr_of_out_channel oc) Unix.stderr in
           close_out oc;
           let _, status = Unix.waitpid [] pid in
           let ic = open_in_bin tmp in
           let out = really_input_string ic (in_channel_length ic) in
           close_in ic;
           Sys.remove tmp;
           (match status with
            | Unix.WEXITED 0 -> ok (v_ok (VStr out))
            | _ -> ok (v_err (io_error "Other")))
       | _ -> None)
  (* Sender / Receiver *)
  | "send", 1 ->
      (match recv with
       | VChan c ->
           if !(c.closed) then failwith "send on closed channel";
           Mutex.lock c.cm;
           Queue.push (arg 0) c.q;
           Condition.signal c.cv;
           Mutex.unlock c.cm;
           ok VUnit
       | _ -> None)
  | "close", 0 ->
      (match recv with
       | VChan c ->
           Mutex.lock c.cm; c.closed := true; Condition.broadcast c.cv; Mutex.unlock c.cm;
           ok VUnit
       | _ -> None)
  | "recv", 0 ->
      (match recv with
       | VChan c ->
           Mutex.lock c.cm;
           let rec wait () =
             if Queue.is_empty c.q then begin
               if !(c.closed) then (Mutex.unlock c.cm; failwith "recv on closed channel");
               Condition.wait c.cv c.cm;
               wait ()
             end
             else begin
               let v = Queue.pop c.q in
               Mutex.unlock c.cm;
               v
             end
           in
           ok (wait ())
       | _ -> None)
  | "try_recv", 0 ->
      (match recv with
       | VChan c ->
           Mutex.lock c.cm;
           let r = if Queue.is_empty c.q then v_none else v_some (Queue.pop c.q) in
           Mutex.unlock c.cm;
           ok r
       | _ -> None)
  (* Mutex *)
  | "lock", 0 ->
      (match recv with
       | VMutex (r, m) -> Mutex.lock m; let v = !r in Mutex.unlock m; ok v
       | _ -> None)
  | _ -> None
