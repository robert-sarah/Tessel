(* main.ml — tesselc command line *)

let usage () =
  print_endline {|tesselc — the Tessel compiler

USAGE:
  tesselc <command> <file.tes> [options]

COMMANDS:
  build <file> [--target=cpu|cuda|vulkan|metal|wasm] [-o out.tir]
                                    compile to TIR (typed IR)
  check <file>                      type/shape/effect/ownership check only
  run <file>                        check and execute (main function)
  ir <file> [-o out.tir]            print the TIR intermediate representation
  fmt <file> [--check] [-o out]     format source code
  test <file>                       run #[test] functions
  bench <file>                      run #[bench] functions
  repl                              interactive REPL
  help                              this message
|}

let get_flag name (args : string list) : string option =
  let prefix = name ^ "=" in
  List.fold_left
    (fun acc a ->
      if String.length a > String.length prefix && String.sub a 0 (String.length prefix) = prefix
      then Some (String.sub a (String.length prefix) (String.length a - String.length prefix))
      else acc)
    None args

let get_opt name (args : string list) : string option =
  let rec go = function
    | [] -> None
    | a :: v :: _ when a = name -> Some v
    | _ :: rest -> go rest
  in
  go args

let has_flag name (args : string list) = List.mem name args

let () =
  let args = Array.to_list Sys.argv in
  match args with
  | _ :: "help" :: _ | _ :: "--help" :: _ | [ _ ] -> usage ()
  | _ :: "repl" :: _ -> Driver.cmd_repl ()
  | _ :: cmd :: file :: rest when Filename.check_suffix file ".tes" || Sys.file_exists file ->
      (try
         match cmd with
         | "check" -> Driver.cmd_check file
         | "run" ->
             let target = get_flag "--target" rest in
             (match target with
              | Some t when List.mem t [ "cuda"; "vulkan"; "metal"; "wasm" ] ->
                  Printf.printf
                    "warning: target %s has no backend in this build; interpreting on CPU\n" t
              | _ -> ());
             Driver.cmd_run file
         | "build" ->
             let target = get_flag "--target" rest in
             (match target with
              | Some t when List.mem t [ "cuda"; "vulkan"; "metal" ] ->
                  Printf.eprintf
                    "error[E-SCHED-001]: target %s has no backend in this build (v1 targets CPU)\n" t;
                  exit 1
              | _ -> ());
             Driver.cmd_ir file (get_opt "-o" rest)
         | "ir" -> Driver.cmd_ir file (get_opt "-o" rest)
         | "fmt" -> Driver.cmd_fmt file (has_flag "--check" rest) (get_opt "-o" rest)
         | "test" -> Driver.cmd_test file
         | "bench" -> Driver.cmd_bench file
         | _ -> Printf.eprintf "unknown command '%s'\n" cmd; usage (); exit 1
       with
       | Span.Error (code, msg, sp) -> Driver.print_error (code, msg, sp); exit 1
       | Interp.TPanic msg | Builtins.Bltin_panic msg ->
           Printf.eprintf "panic: %s\n" msg; exit 1
       | Failure msg -> Printf.eprintf "error: %s\n" msg; exit 1)
  | _ :: cmd :: _ ->
      Printf.eprintf "expected a .tes file after '%s'\n" cmd;
      usage ();
      exit 1
  | _ -> usage ()
