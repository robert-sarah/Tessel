(* driver.ml — compilation pipeline, CLI commands, REPL *)

open Ast

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let print_error (code, msg, sp : string * string * Span.t) =
  Printf.eprintf "error[%s]: %s\n  --> %s\n" code msg (Span.to_string sp)

(* ------------------------------------------------------------------ *)
(* Module loading                                                     *)
(* ------------------------------------------------------------------ *)

type loaded = {
  l_prefix : string;          (* namespace: alias or file stem, "" for main *)
  l_items : item list;        (* raw items *)
}

let strip_ext f =
  try Filename.chop_extension f with Invalid_argument _ -> f

let stem_of path = strip_ext (Filename.basename path)

(* resolve an import to a file path, if it is a file import *)
let resolve_import ~(from : string) (src : import_src) : (string * string) option =
  match src with
  | ImpFile f ->
      let base = Filename.dirname from in
      let p = Filename.concat base f in
      Some (p, "")
  | ImpPath ("std" :: _) -> None
  | ImpPath [ pkg ] ->
      (* package module: ./tessel_packages/pkg/mod.tes is found via :: paths;
         a bare package import looks for pkg.tes *)
      let base = Filename.dirname from in
      let p = Filename.concat base (pkg ^ ".tes") in
      if Sys.file_exists p then Some (p, pkg) else None
  | ImpPath (pkg :: rest) ->
      let base = Filename.dirname from in
      let dir = Filename.concat base "tessel_packages" in
      let p = List.fold_left Filename.concat dir (pkg :: List.map (fun s -> s ^ ".tes") (List.tl rest @ [ "" ])) in
      let p =
        Filename.concat
          (List.fold_left Filename.concat dir (pkg :: List.tl rest))
          (List.hd (List.rev rest) ^ ".tes")
      in
      if Sys.file_exists p then Some (p, String.concat "_" (pkg :: rest))
      else begin
        let p2 = Filename.concat base (String.concat "_" (pkg :: rest) ^ ".tes") in
        if Sys.file_exists p2 then Some (p2, String.concat "_" (pkg :: rest)) else None
      end
  | ImpPath [] -> None

let rec load_module (visited : (string, unit) Hashtbl.t) (path : string) ~(prefix : string)
    ~(alias : string) : loaded list =
  let path = if Filename.is_relative path then path else path in
  if Hashtbl.mem visited path then []
  else begin
    Hashtbl.replace visited path ();
    let src = read_file path in
    let items = Parser.parse_file path src in
    let here = ref [ { l_prefix = (if alias <> "" then alias else prefix); l_items = items } ] in
    List.iter
      (fun (it : item) ->
        match it.it with
        | DeclImport (ImpFile f, spec) ->
            let alias =
              match spec with
              | Some (ImpAs a) -> a
              | _ -> stem_of f
            in
            let p = Filename.concat (Filename.dirname path) f in
            if not (Sys.file_exists p) then
              Span.fail "E-FILE-001" (Printf.sprintf "import file not found: %s" f) it.ispan
            else if Filename.extension f <> ".tes" then
              Span.fail "E-IMPORT-002"
                (Printf.sprintf "Tessel modules must use the .tes extension (got '%s')" f)
                it.ispan
            else
              here := !here @ load_module visited p ~prefix:alias ~alias
        | DeclImport (ImpPath _ as src, spec) ->
            (match resolve_import ~from:path src with
             | None -> ()
             | Some (p, def_alias) ->
                 let alias =
                   match spec with
                   | Some (ImpAs a) -> a
                   | _ -> if def_alias <> "" then def_alias else stem_of p
                 in
                 if Filename.extension p <> ".tes" then
                   Span.fail "E-IMPORT-002" "Tessel modules must use the .tes extension" it.ispan
                 else if Sys.file_exists p then
                   here := !here @ load_module visited p ~prefix:alias ~alias
                 else
                   Span.fail "E-IMPORT-002"
                     (Printf.sprintf "module not found: %s" (String.concat "::" (match src with ImpPath l -> l | _ -> [])))
                     it.ispan)
        | _ -> ())
      items;
    !here
  end

type program = {
  modules : (string * item list) list;
  g : Typecheck.globals;
}

let load_program (main_path : string) : program =
  let visited = Hashtbl.create 8 in
  let loaded = load_module visited main_path ~prefix:"" ~alias:"" in
  let modules = List.map (fun l -> (l.l_prefix, l.l_items)) loaded in
  (* macros are global *)
  let macros = Hashtbl.create 8 in
  List.iter
    (fun (_, items) ->
      List.iter
        (fun it -> match it.it with
           | DeclMacro (name, params, body) -> Hashtbl.replace macros name (params, body)
           | _ -> ())
        items)
    modules;
  let modules = List.map (fun (p, items) -> (p, Expand.expand_macros macros items)) modules in
  let g = Typecheck.create_globals () in
  Items.check_program g modules;
  { modules; g }

let load_checked main_path =
  let { modules; g } = load_program main_path in
  (* runtime registration *)
  List.iter (fun (prefix, items) -> Interp.register ~prefix items) modules;
  (* evaluate constants in order *)
  List.iter
    (fun (prefix, items) ->
      List.iter
        (fun it ->
          match it.it with
          | DeclConst (name, _, e) ->
              let key = if prefix = "" then name else prefix ^ "::" ^ name in
              let v =
                try Interp.eval_const_expr e
                with
                | Interp.TPanic msg -> raise (Interp.TPanic msg)
                | Failure msg -> raise (Interp.TPanic msg)
              in
              Hashtbl.replace Interp.consts key v
          | _ -> ())
        items)
    modules;
  { modules; g }

(* ------------------------------------------------------------------ *)
(* Commands                                                           *)
(* ------------------------------------------------------------------ *)

let cmd_check path =
  ignore (load_program path);
  print_endline "check: ok"

let cmd_run path =
  let _p = load_checked path in
  try
    Interp.run_main ()
  with
  | Interp.TPanic msg | Builtins.Bltin_panic msg ->
      Printf.eprintf "panic: %s\n" msg;
      exit 1
  | Failure msg ->
      Printf.eprintf "error: %s\n" msg;
      exit 1

let cmd_ir path (out : string option) =
  let p = load_program path in
  let items = List.concat_map snd p.modules in
  let text = Tir.emit items in
  match out with
  | Some f ->
      let oc = open_out f in
      output_string oc text;
      close_out oc;
      Printf.printf "ir written to %s\n" f
  | None -> print_string text

let cmd_fmt path (check_only : bool) (out : string option) =
  let src = read_file path in
  let items = Parser.parse_file path src in
  let formatted = Fmt.format_program items in
  if check_only then begin
    if formatted = src then print_endline "fmt: ok"
    else begin
      Printf.eprintf "fmt: %s needs formatting\n" path;
      exit 1
    end
  end
  else begin
    match out with
    | Some f ->
        let oc = open_out f in
        output_string oc formatted;
        close_out oc
    | None -> print_string formatted
  end

let cmd_test path =
  let p = load_checked path in
  let tests = Hashtbl.fold (fun k v acc -> (k, v) :: acc) p.g.Typecheck.tests [] in
  let tests = List.sort compare tests in
  if tests = [] then print_endline "test: no #[test] functions"
  else begin
    let passed = ref 0 and failed = ref 0 in
    List.iter
      (fun (name, should_panic) ->
        let ok =
          try Interp.run_test name should_panic
          with
          | Interp.TPanic _ | Builtins.Bltin_panic _ -> false
          | Failure _ -> false
        in
        if ok then begin
          incr passed;
          Printf.printf "test %s ... ok\n" name
        end
        else begin
          incr failed;
          Printf.printf "test %s ... FAILED\n" name
        end)
      tests;
    Printf.printf "\ntest result: %d passed; %d failed\n" !passed !failed;
    if !failed > 0 then exit 1
  end

let cmd_bench path =
  let p = load_checked path in
  let benches = Hashtbl.fold (fun k () acc -> k :: acc) p.g.Typecheck.benches [] in
  let benches = List.sort compare benches in
  if benches = [] then print_endline "bench: no #[bench] functions"
  else
    List.iter
      (fun name ->
        let secs = Interp.run_bench name in
        Printf.printf "bench %s: %.4f ms/op\n" name (secs *. 1000.0))
      benches

(* ------------------------------------------------------------------ *)
(* REPL                                                               *)
(* ------------------------------------------------------------------ *)

let first_token_kind (line : string) =
  try
    let toks = Lexer.tokenize "<repl>" line in
    match toks with
    | (Lexer.IDENT s, _) :: _ when List.mem s
        [ "fn"; "kernel"; "struct"; "enum"; "trait"; "impl"; "effect";
          "pipeline"; "schedule"; "tile"; "import"; "macro"; "const"; "type" ] -> `Decl
    | (Lexer.IDENT "let", _) :: _ -> `Decl
    | (Lexer.PUNCT "#", _) :: _ -> `Decl
    | (Lexer.PUNCT ":", _) :: _ -> `Meta
    | [] -> `Empty
    | _ -> `Expr
  with _ -> `Empty

let cmd_repl () =
  print_endline "Tessel REPL — :help for help, :quit to exit";
  let sc = Interp.make_scope () in
  let tctx = Typecheck.create_lctx (Typecheck.create_globals ()) in
  let buf = Buffer.create 64 in
  let running = ref true in
  while !running do
    print_string (if Buffer.length buf = 0 then "> " else "... ");
    flush stdout;
    let line = try input_line stdin with End_of_file -> running := false; "" in
    if !running then begin
      let trimmed = String.trim line in
      if trimmed = "" then ()
      else if Buffer.length buf = 0 && (String.length trimmed > 0 && trimmed.[0] = ':') then begin
        match trimmed with
        | ":quit" | ":q" -> running := false
        | ":help" | ":h" ->
            print_endline "  let x = 42        bind a value";
            print_endline "  x + 1             evaluate an expression";
            print_endline "  fn f() { ... }    declare items";
            print_endline "  :type <expr>      show the type of an expression";
            print_endline "  :quit             exit"
        | line when String.length line > 6 && String.sub line 0 6 = ":type " ->
            let e_src = String.sub line 6 (String.length line - 6) in
            (try
               let e = Parser.parse_hole "<repl>" (Span.make "<repl>" 1 1) |> fun _ ->
                 Parser.parse_hole e_src (Span.make "<repl>" 1 1)
               in
               ignore e
             with _ -> ());
            (try
               let e = Parser.parse_hole e_src (Span.make "<repl>" 1 1) in
               let t = Check.infer_expr tctx e in
               Printf.printf "%s : %s\n" e_src (Typecheck.string_of_ty t)
             with
             | Span.Error (code, msg, sp) -> print_error (code, msg, sp)
             | _ -> print_endline "error: cannot type this expression")
        | _ -> print_endline "unknown command (:help for help)"
      end
      else begin
        Buffer.add_string buf line;
        Buffer.add_char buf '\n';
        let text = Buffer.contents buf in
        let finished = ref false in
        let result = ref None in
        (try
           match first_token_kind text with
           | `Empty -> Buffer.clear buf; finished := true
           | `Expr ->
               let e = Parser.parse_hole text (Span.make "<repl>" 1 1) in
               result := Some ("expr", Obj.repr e);
               Buffer.clear buf;
               finished := true
           | `Decl | `Meta ->
               let items = Parser.parse_file "<repl>" text in
               result := Some ("items", Obj.repr items);
               Buffer.clear buf;
               finished := true
         with
         | Span.Error (_, msg, _) when not !finished ->
             if msg <> "" && String.length text > 0 then ()  (* wait for more input *)
         | _ -> ());
        if !finished then begin
          match !result with
          | Some ("expr", e) ->
              let e : expr = Obj.obj e in
              (try
                 let t = Check.infer_expr tctx e in
                 Typecheck.default_litvars ();
                 let v = Interp.eval_toplevel_expr sc e in
                 Printf.printf "%s : %s = %s\n"
                   (Fmt.string_of_expr e) (Typecheck.string_of_ty t) (Value.string_of_value v)
               with
               | Span.Error (code, msg, sp) -> print_error (code, msg, sp)
               | Interp.TPanic msg | Builtins.Bltin_panic msg -> Printf.printf "panic: %s\n" msg
               | Failure msg -> Printf.printf "error: %s\n" msg)
          | Some ("items", items) ->
              let items : item list = Obj.obj items in
              (try
                 List.iter
                   (fun it ->
                     match it.it with
                     | DeclConst (name, ty, e) ->
                         let t = Check.infer_expr tctx e in
                         Typecheck.default_litvars ();
                         let v = Interp.eval_const_expr e in
                         Hashtbl.replace Interp.consts name v;
                         Interp.bind sc name v;
                         (match ty with Some ty -> ignore ty | None -> ());
                         Typecheck.(
                           Hashtbl.replace tctx.locals name
                             { b_ty = t; b_mut = false; b_owned = false;
                               b_borrowed = false; b_is_nat = false });
                         Printf.printf "%s : %s = %s\n"
                           name (Typecheck.string_of_ty t) (Value.string_of_value v)
                     | DeclFn (_, d, _) ->
                         Interp.register [ it ];
                         Printf.printf "fn %s defined\n" d.fname
                     | _ ->
                         Interp.register [ it ];
                         print_endline "defined")
                   items
               with
               | Span.Error (code, msg, sp) -> print_error (code, msg, sp)
               | Interp.TPanic msg | Builtins.Bltin_panic msg -> Printf.printf "panic: %s\n" msg
               | Failure msg -> Printf.printf "error: %s\n" msg)
          | _ -> ()
        end
      end
    end
  done
