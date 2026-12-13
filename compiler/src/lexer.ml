(* lexer.ml — hand-written lexer for Tessel.
   Emits NEWLINE tokens at paren/bracket depth 0; the parser uses them as
   statement separators (semicolon insertion is decided by the parser). *)

open Ast

type token =
  | INT of int64 * numkind option
  | FLOAT of float * numkind option
  | STR of string list * (string * Span.t) list   (* parts, interpolation holes *)
  | CHARV of int
  | IDENT of string
  | PUNCT of string
  | NEWLINE
  | EOF

let keywords =
  [ "fn"; "kernel"; "pipeline"; "schedule"; "struct"; "enum"; "trait"; "impl";
    "tile"; "import"; "effect"; "let"; "mut"; "borrow"; "owned"; "where"; "if";
    "else"; "match"; "while"; "loop"; "for"; "in"; "break"; "continue"; "return";
    "handle"; "with"; "spawn"; "scope"; "async"; "await"; "comptime"; "macro";
    "true"; "false"; "pub"; "self"; "Self"; "as"; "unsafe"; "type"; "const" ]

let is_keyword s = List.mem s keywords

(* multi-char operators, longest first *)
let multi_ops =
  [ "**"; "<<"; ">>"; "<="; ">="; "=="; "!="; "&&"; "||"; "|>"; "->"; "=>";
    ".."; "::"; "+="; "-="; "*="; "/="; "%="; "&="; "|="; "^=" ]

let single_ops = "+-*/%<>=!?&|^~.,;:()[]{}#@"

type state = {
  src : string;
  file : string;
  mutable pos : int;
  mutable line : int;
  mutable col : int;
  mutable depth : int;         (* () [] nesting *)
  mutable last_nl : bool;      (* last emitted token was NEWLINE *)
}

let create file src =
  { src; file; pos = 0; line = 1; col = 1; depth = 0; last_nl = true }

let peek st = if st.pos < String.length st.src then st.src.[st.pos] else '\000'
let peek2 st = if st.pos + 1 < String.length st.src then st.src.[st.pos + 1] else '\000'
let advance st =
  if st.pos < String.length st.src then begin
    if st.src.[st.pos] = '\n' then (st.line <- st.line + 1; st.col <- 1)
    else st.col <- st.col + 1;
    st.pos <- st.pos + 1
  end

let span_here st = Span.make st.file st.line st.col

let is_digit c = c >= '0' && c <= '9'
let is_hex c = is_digit c || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
let is_ident_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_ident_char c = is_ident_start c || is_digit c

let is_newline c = c = '\n'

(* scan a string literal, handling escapes and {interpolation} holes *)
let scan_string st : token =
  let start = span_here st in
  advance st;                                     (* opening quote *)
  let parts = ref [] and holes = ref [] in
  let buf = Buffer.create 16 in
  let flush () = parts := Buffer.contents buf :: !parts; Buffer.clear buf in
  let continue = ref true in
  while !continue do
    let c = peek st in
    if c = '\000' then Span.fail "E-LEX-001" "unterminated string literal" (span_here st)
    else if c = '"' then (advance st; continue := false)
    else if c = '\\' then begin
      advance st;
      let e = peek st in
      (match e with
       | 'n' -> Buffer.add_char buf '\n'
       | 't' -> Buffer.add_char buf '\t'
       | 'r' -> Buffer.add_char buf '\r'
       | '0' -> Buffer.add_char buf '\000'
       | '\\' -> Buffer.add_char buf '\\'
       | '"' -> Buffer.add_char buf '"'
       | '\'' -> Buffer.add_char buf '\''
       | '{' -> Buffer.add_char buf '{'
       | '}' -> Buffer.add_char buf '}'
       | 'u' ->
           advance st;
           if peek st <> '{' then Span.fail "E-LEX-001" "expected \\u{...}" (span_here st);
           advance st;
           let hb = Buffer.create 8 in
           while peek st <> '}' && peek st <> '\000' do
             Buffer.add_char hb (peek st); advance st
           done;
           if peek st <> '}' then Span.fail "E-LEX-001" "unterminated \\u{...}" (span_here st);
           let code = int_of_string ("0x" ^ Buffer.contents hb) in
           Buffer.add_utf_8_uchar buf (Uchar.of_int code)
       | _ -> Span.fail "E-LEX-001" (Printf.sprintf "unknown escape \\%c" e) (span_here st));
      advance st
    end
    else if c = '{' then begin
      (* interpolation hole: capture raw source until matching '}' *)
      advance st;
      let hstart = span_here st in
      let depth = ref 1 and hb = Buffer.create 16 in
      let go = ref true in
      while !go do
        let d = peek st in
        if d = '\000' then Span.fail "E-LEX-001" "unterminated interpolation" (span_here st);
        if d = '{' then (incr depth; Buffer.add_char hb d; advance st)
        else if d = '}' then begin
          decr depth;
          if !depth = 0 then (advance st; go := false)
          else (Buffer.add_char hb d; advance st)
        end
        else if d = '"' then begin
          (* string inside interpolation: capture verbatim *)
          Buffer.add_char hb d; advance st;
          let s2 = ref true in
          while !s2 do
            let e2 = peek st in
            if e2 = '\000' then Span.fail "E-LEX-001" "unterminated string" (span_here st);
            Buffer.add_char hb e2; advance st;
            if e2 = '\\' then (Buffer.add_char hb (peek st); advance st)
            else if e2 = '"' then s2 := false
          done
        end
        else (Buffer.add_char hb d; advance st)
      done;
      flush ();
      holes := (Buffer.contents hb, hstart) :: !holes
    end
    else if is_newline c then Span.fail "E-LEX-001" "newline in string literal" (span_here st)
    else (Buffer.add_char buf c; advance st)
  done;
  flush ();
  STR (List.rev !parts, List.rev !holes)

let scan_char st : token =
  let sp = span_here st in
  advance st;                                     (* opening quote *)
  let c =
    if peek st = '\\' then begin
      advance st;
      let e = peek st in
      advance st;
      match e with
      | 'n' -> Char.code '\n' | 't' -> Char.code '\t' | 'r' -> Char.code '\r'
      | '0' -> 0 | '\\' -> Char.code '\\' | '\'' -> Char.code '\'' | '"' -> Char.code '"'
      | _ -> Span.fail "E-LEX-001" (Printf.sprintf "unknown escape \\%c" e) sp
    end else begin
      (* UTF-8 codepoint *)
      let u = String.get_utf_8_uchar st.src st.pos in
      if not (Uchar.utf_decode_is_valid u) then
        Span.fail "E-LEX-001" "invalid UTF-8 in char literal" sp;
      let cp = Uchar.to_int (Uchar.utf_decode_uchar u) in
      for _ = 1 to Uchar.utf_decode_length u do advance st done;
      cp
    end
  in
  if peek st <> '\'' then Span.fail "E-LEX-001" "unterminated char literal" sp;
  advance st;
  CHARV c

let scan_number st : token =
  let sp = span_here st in
  let start = st.pos in
  let is_float = ref false in
  if peek st = '0' && (peek2 st = 'x' || peek2 st = 'X') then begin
    advance st; advance st;
    while is_hex (peek st) || peek st = '_' do advance st done
  end
  else if peek st = '0' && (peek2 st = 'b' || peek2 st = 'B') then begin
    advance st; advance st;
    while peek st = '0' || peek st = '1' || peek st = '_' do advance st done
  end
  else if peek st = '0' && (peek2 st = 'o' || peek2 st = 'O') then begin
    advance st; advance st;
    while (peek st >= '0' && peek st <= '7') || peek st = '_' do advance st done
  end
  else begin
    while is_digit (peek st) || peek st = '_' do advance st done;
    (* decimal point: only if not followed by another '.' (range) *)
    if peek st = '.' && is_digit (peek2 st) then begin
      is_float := true;
      advance st;
      while is_digit (peek st) || peek st = '_' do advance st done
    end;
    if peek st = '.' && peek2 st = '.' then ()           (* range operator *)
    else if peek st = '.' && not (is_ident_start (peek2 st)) then begin
      (* trailing dot float like 1. *)
      is_float := true; advance st
    end;
    if peek st = 'e' || peek st = 'E' then begin
      let save = st.pos in
      advance st;
      if peek st = '+' || peek st = '-' then advance st;
      if is_digit (peek st) then begin
        is_float := true;
        while is_digit (peek st) do advance st done
      end
      else begin st.pos <- save; () (* leave 'e' to suffix scan *) end
    end
  end;
  let text = String.sub st.src start (st.pos - start) in
  let clean = String.concat "" (String.split_on_char '_' text) in
  (* suffix *)
  let suf_start = st.pos in
  while is_ident_char (peek st) do advance st done;
  let suffix = String.sub st.src suf_start (st.pos - suf_start) in
  let kind =
    if suffix = "" then None
    else match numkind_of_string suffix with
      | Some k -> Some k
      | None -> Span.fail "E-LEX-001" (Printf.sprintf "unknown numeric suffix '%s'" suffix) sp
  in
  if !is_float then begin
    let v = try float_of_string clean
            with _ -> Span.fail "E-LEX-001" (Printf.sprintf "invalid float literal '%s'" text) sp in
    FLOAT (v, kind)
  end
  else begin
    let v =
      try Int64.of_string clean
      with _ -> Span.fail "E-LEX-001" (Printf.sprintf "invalid integer literal '%s'" text) sp
    in
    INT (v, kind)
  end

let scan_ident st : token =
  let start = st.pos in
  while is_ident_char (peek st) do advance st done;
  let s = String.sub st.src start (st.pos - start) in
  IDENT s

(* Return the next token. NEWLINE is emitted at depth 0 and collapsed. *)
let rec next_token st : token * Span.t =
  let c = peek st in
  if c = '\000' then (EOF, span_here st)
  else if c = ' ' || c = '\t' || c = '\r' then (advance st; next_token st)
  else if is_newline c then begin
    let sp = span_here st in
    advance st;
    if st.depth > 0 then next_token st
    else if st.last_nl then next_token st
    else (st.last_nl <- true; (NEWLINE, sp))
  end
  else if c = '/' && peek2 st = '/' then begin
    while peek st <> '\n' && peek st <> '\000' do advance st done;
    next_token st
  end
  else if c = '/' && peek2 st = '*' then begin
    advance st; advance st;
    let stop = ref false in
    let nl = ref false in
    while not !stop do
      if peek st = '\000' then Span.fail "E-LEX-001" "unterminated block comment" (span_here st);
      if peek st = '\n' then nl := true;
      if peek st = '*' && peek2 st = '/' then (advance st; advance st; stop := true)
      else advance st
    done;
    if !nl && st.depth = 0 && not st.last_nl then begin
      st.last_nl <- true;
      (NEWLINE, span_here st)
    end
    else next_token st
  end
  else if c = '"' then (st.last_nl <- false; let t = scan_string st in (t, span_here st))
  else if c = '\'' then (st.last_nl <- false; let t = scan_char st in (t, span_here st))
  else if is_digit c then (st.last_nl <- false; let sp = span_here st in let t = scan_number st in (t, sp))
  else if is_ident_start c then
    let sp = span_here st in
    st.last_nl <- false;
    let t = scan_ident st in
    (t, sp)
  else begin
    let sp = span_here st in
    st.last_nl <- false;
    (* multi-char operators *)
    let two = String.make 1 c ^ String.make 1 (peek2 st) in
    if List.mem two multi_ops then begin
      advance st; advance st;
      (PUNCT two, sp)
    end
    else if String.contains single_ops c then begin
      advance st;
      (if c = '(' || c = '[' then st.depth <- st.depth + 1
       else if c = ')' || c = ']' then st.depth <- max 0 (st.depth - 1));
      (PUNCT (String.make 1 c), sp)
    end
    else
      Span.fail "E-LEX-001" (Printf.sprintf "unexpected character '%c'" c) sp
  end

let tokenize file src : (token * Span.t) list =
  let st = create file src in
  let acc = ref [] in
  let continue = ref true in
  while !continue do
    let (t, sp) = next_token st in
    acc := (t, sp) :: !acc;
    if t = EOF then continue := false
  done;
  List.rev !acc
