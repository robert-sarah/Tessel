(* parser.ml — recursive-descent parser for Tessel.
   NEWLINE tokens are statement separators; the parser decides semicolon
   insertion from context (expressions continue across newlines when a
   binary operator follows). *)

open Ast
open Lexer

type ps = {
  toks : (token * Span.t) array;
  mutable i : int;
  file : string;
}

let make_ps file toks = { toks = Array.of_list toks; i = 0; file }

let cur ps = fst ps.toks.(ps.i)
let cur_sp ps = snd ps.toks.(ps.i)
let peek_n ps n =
  let j = min (Array.length ps.toks - 1) (ps.i + n) in
  fst ps.toks.(j)
let advance ps = if ps.i < Array.length ps.toks - 1 then ps.i <- ps.i + 1

let err ps msg = Span.fail "E-PARSE-001" msg (cur_sp ps)

let is_punct ps s = match cur ps with PUNCT p -> p = s | _ -> false
let is_kw ps s = match cur ps with IDENT k -> is_keyword k && k = s | _ -> false
let is_ident ps = match cur ps with IDENT k -> not (is_keyword k) | _ -> false
let is_nl ps = match cur ps with NEWLINE -> true | _ -> false

let eat_punct ps s =
  if is_punct ps s then (advance ps) else err ps (Printf.sprintf "expected '%s'" s)

let eat_kw ps s =
  if is_kw ps s then (advance ps) else err ps (Printf.sprintf "expected '%s'" s)

let eat_ident ps =
  match cur ps with
  | IDENT s when not (is_keyword s) -> advance ps; s
  | IDENT s -> err ps (Printf.sprintf "expected identifier, got keyword '%s'" s)
  | _ -> err ps "expected identifier"

(* an identifier even if it is a keyword (used for effect names etc.) *)
let eat_any_ident ps =
  match cur ps with
  | IDENT s -> advance ps; s
  | _ -> err ps "expected identifier"

let skip_newlines ps = while is_nl ps do advance ps done

let rec skip_seps ps =
  (* statement/field separators: newline, ';' or ',' *)
  if is_nl ps || is_punct ps ";" || is_punct ps "," then (advance ps; skip_seps ps)

let eat_sep ps =
  if is_nl ps || is_punct ps ";" then (advance ps; skip_seps ps)
  else if is_punct ps "}" then ()
  else err ps "expected newline or ';' between statements"

(* ------------------------------------------------------------------ *)
(* Types                                                              *)
(* ------------------------------------------------------------------ *)

let rec parse_eff ps : eff =
  let name = eat_any_ident ps in
  if is_punct ps "<" then begin
    advance ps;
    let t = parse_ty ps in
    eat_punct ps ">";
    if name <> "Fail" then err ps (Printf.sprintf "effect '%s' takes no type argument" name);
    EFail t
  end
  else EBase name

and parse_effs ps : eff list =
  eat_punct ps "!";
  eat_punct ps "{";
  skip_newlines ps;
  let acc = ref [] in
  if not (is_punct ps "}") then begin
    acc := parse_eff ps :: !acc;
    while is_punct ps "," do
      advance ps; skip_newlines ps;
      if not (is_punct ps "}") then acc := parse_eff ps :: !acc
    done
  end;
  skip_newlines ps;
  eat_punct ps "}";
  List.rev !acc

and parse_dim ps : tdim =
  match cur ps with
  | INT (n, _) -> advance ps; DImm (Int64.to_int n)
  | IDENT s -> advance ps; DVar s
  | _ -> err ps "expected dimension (Nat literal or Nat parameter)"

and parse_dims ps : tdim list =
  eat_punct ps "[";
  skip_newlines ps;
  let acc = ref [] in
  if not (is_punct ps "]") then begin
    acc := parse_dim ps :: !acc;
    while is_punct ps "," do
      advance ps; skip_newlines ps;
      if not (is_punct ps "]") then acc := parse_dim ps :: !acc
    done
  end;
  eat_punct ps "]";
  List.rev !acc

and parse_ty ps : ty =
  let t = parse_ty_prefix ps in
  parse_ty_post ps t

and parse_ty_prefix ps : ty =
  match cur ps with
  | PUNCT "&" -> advance ps; TBorrow (parse_ty ps)
  | IDENT "borrow" -> advance ps; TBorrow (parse_ty ps)
  | IDENT "owned" -> advance ps; TOwned (parse_ty ps)
  | IDENT "mut" -> advance ps; TMut (parse_ty ps)
  | IDENT "fn" ->
      advance ps;
      eat_punct ps "(";
      let args = ref [] in
      skip_newlines ps;
      if not (is_punct ps ")") then begin
        args := parse_ty ps :: !args;
        while is_punct ps "," do advance ps; skip_newlines ps;
          if not (is_punct ps ")") then args := parse_ty ps :: !args
        done
      end;
      eat_punct ps ")";
      eat_punct ps "->";
      let ret = parse_ty ps in
      let effs = if is_punct ps "!" then parse_effs ps else [] in
      TFun (List.rev !args, ret, effs)
  | PUNCT "(" ->
      advance ps;
      if is_punct ps ")" then (advance ps; TUnit)
      else begin
        let first = parse_ty ps in
        if is_punct ps ")" then (advance ps; first)
        else begin
          let acc = ref [ first ] in
          while is_punct ps "," do
            advance ps; skip_newlines ps;
            if not (is_punct ps ")") then acc := parse_ty ps :: !acc
          done;
          eat_punct ps ")";
          TTuple (List.rev !acc)
        end
      end
  | PUNCT "[" ->
      advance ps;
      let t = parse_ty ps in
      eat_punct ps ";";
      let n = parse_expr ps ~allow_struct:false in
      eat_punct ps "]";
      TArray (t, n)
  | IDENT "Self" -> advance ps; TSelf
  | IDENT name when name = "bool" -> advance ps; TBool
  | IDENT name when name = "char" -> advance ps; TChar
  | IDENT name when name = "String" -> advance ps; TStr
  | IDENT name when name = "Nat" -> advance ps; TNat
  | IDENT name when numkind_of_string name <> None ->
      advance ps;
      (match numkind_of_string name with Some k -> TNum k | None -> assert false)
  | IDENT name ->
      advance ps;
      if name = "Tensor" && is_punct ps "<" then begin
        advance ps;
        let t = parse_ty ps in
        eat_punct ps ",";
        skip_newlines ps;
        let dims = parse_dims ps in
        skip_newlines ps;
        eat_punct ps ">";
        TTensor (t, dims)
      end
      else begin
        (* qualified name *)
        let path = ref [ name ] in
        while is_punct ps "::" && not (is_punct_ahead ps "<") do
          advance ps;
          let seg = eat_ident ps in
          path := seg :: !path
        done;
        let args =
          if is_punct ps "<" then begin
            advance ps; skip_newlines ps;
            let acc = ref [] in
            if not (is_punct ps ">") then begin
              acc := parse_ty ps :: !acc;
              while is_punct ps "," do advance ps; skip_newlines ps;
                if not (is_punct ps ">") then acc := parse_ty ps :: !acc
              done
            end;
            eat_punct ps ">";
            List.rev !acc
          end else []
        in
        TName (List.rev !path, args)
      end
  | _ -> err ps "expected a type"

and is_punct_ahead ps s =
  (* lookahead for ":: <" turbofish disambiguation *)
  match peek_n ps 1 with PUNCT p -> p = s | _ -> false

and parse_ty_post ps t = t   (* no postfix types *)

(* ------------------------------------------------------------------ *)
(* Expressions                                                        *)
(* ------------------------------------------------------------------ *)

and parse_expr ?(allow_struct=true) ps : expr =
  parse_assign ps allow_struct

and parse_assign ps allow_struct : expr =
  let sp = cur_sp ps in
  let lhs = parse_binary ps 0 allow_struct in
  let mk e = { e; t = None; span = sp } in
  match cur ps with
  | PUNCT "=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssign (lhs, r))
  | PUNCT "+=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (Add, lhs, r))
  | PUNCT "-=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (Sub, lhs, r))
  | PUNCT "*=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (Mul, lhs, r))
  | PUNCT "/=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (Div, lhs, r))
  | PUNCT "%=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (Mod, lhs, r))
  | PUNCT "&=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (BitAnd, lhs, r))
  | PUNCT "|=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (BitOr, lhs, r))
  | PUNCT "^=" -> advance ps; let r = parse_assign ps allow_struct in mk (EAssignOp (BitXor, lhs, r))
  | _ -> lhs

and bp_of = function
  | ".." -> 1
  | "|>" -> 2
  | "||" -> 3
  | "&&" -> 4
  | "|" -> 5
  | "^" -> 6
  | "&" -> 7
  | "==" | "!=" | "<" | "<=" | ">" | ">=" -> 8
  | "<<" | ">>" -> 9
  | "+" | "-" -> 10
  | "*" | "/" | "%" -> 11
  | _ -> 0

and binop_of = function
  | "+" -> Some Add | "-" -> Some Sub | "*" -> Some Mul | "/" -> Some Div
  | "%" -> Some Mod | "==" -> Some Eq | "!=" -> Some Ne | "<" -> Some Lt
  | "<=" -> Some Le | ">" -> Some Gt | ">=" -> Some Ge
  | "&&" -> Some And | "||" -> Some Or
  | "&" -> Some BitAnd | "|" -> Some BitOr | "^" -> Some BitXor
  | "<<" -> Some Shl | ">>" -> Some Shr
  | _ -> None

and parse_binary ps min_bp allow_struct : expr =
  let sp = cur_sp ps in
  let left = ref (parse_unary ps allow_struct) in
  let continue_ = ref true in
  while !continue_ do
    (* expressions continue across newlines when a binary operator follows *)
    let save = ps.i in
    skip_newlines ps;
    match cur ps with
    | PUNCT op when bp_of op > 0 && bp_of op >= min_bp ->
        let bp = bp_of op in
        advance ps;
        if op = ".." then begin
          let rhs = parse_binary ps (bp + 1) allow_struct in
          left := { e = ERange (!left, rhs); t = None; span = sp }
        end
        else if op = "|>" then begin
          let rhs = parse_binary ps (bp + 1) allow_struct in
          left := { e = EPipe (!left, rhs); t = None; span = sp }
        end
        else begin
          let bop =
            match binop_of op with
            | Some b -> b
            | None -> err ps (Printf.sprintf "unexpected operator '%s'" op)
          in
          let rhs = parse_binary ps (bp + 1) allow_struct in
          left := { e = EBinop (bop, !left, rhs); t = None; span = sp }
        end
    | PUNCT "**" ->
        (* handled in parse_unary *)
        ps.i <- save; continue_ := false
    | _ -> ps.i <- save; continue_ := false
  done;
  !left

and parse_unary ps allow_struct : expr =
  let sp = cur_sp ps in
  let mk e = { e; t = None; span = sp } in
  match cur ps with
  | PUNCT "-" -> advance ps; mk (EUnop (Neg, parse_unary ps allow_struct))
  | PUNCT "!" -> advance ps; mk (EUnop (Not, parse_unary ps allow_struct))
  | PUNCT "~" -> advance ps; mk (EUnop (BitNot, parse_unary ps allow_struct))
  | PUNCT "&" -> advance ps; mk (EUnop (RefOp, parse_unary ps allow_struct))
  | _ -> parse_power ps allow_struct

and parse_power ps allow_struct : expr =
  let sp = cur_sp ps in
  let base = parse_postfix ps allow_struct in
  if is_punct ps "**" then begin
    advance ps;
    let rhs = parse_unary ps allow_struct in
    { e = EBinop (Pow, base, rhs); t = None; span = sp }
  end
  else base

and parse_postfix ps allow_struct : expr =
  let sp = cur_sp ps in
  let e = ref (parse_primary ps allow_struct) in
  let continue_ = ref true in
  while !continue_ do
    match cur ps with
    | PUNCT "(" ->
        advance ps;
        let args = parse_args ps in
        e := { e = ECall (!e, args); t = None; span = sp }
    | PUNCT "[" ->
        advance ps;
        let idx = ref [] in
        skip_newlines ps;
        if not (is_punct ps "]") then begin
          idx := parse_expr ps ~allow_struct:false :: !idx;
          while is_punct ps "," do
            advance ps; skip_newlines ps;
            if not (is_punct ps "]") then idx := parse_expr ps ~allow_struct:false :: !idx
          done
        end;
        eat_punct ps "]";
        e := { e = EIndex (!e, List.rev !idx); t = None; span = sp }
    | PUNCT "." ->
        advance ps;
        if is_kw ps "await" then (advance ps; e := { e = EAwait !e; t = None; span = sp })
        else begin
          let f = eat_any_ident ps in
          if is_punct ps "(" then begin
            advance ps;
            let args = parse_args ps in
            e := { e = EMethod (!e, f, args); t = None; span = sp }
          end
          else e := { e = EField (!e, f); t = None; span = sp }
        end
    | PUNCT "?" -> advance ps; e := { e = ETry !e; t = None; span = sp }
    | IDENT "as" ->
        advance ps;
        let t = parse_ty ps in
        e := { e = ECast (!e, t); t = None; span = sp }
    | PUNCT "::" when is_punct_ahead ps "<" ->
        advance ps; advance ps;
        let acc = ref [] in
        skip_newlines ps;
        if not (is_punct ps ">") then begin
          acc := parse_ty ps :: !acc;
          while is_punct ps "," do advance ps; skip_newlines ps;
            if not (is_punct ps ">") then acc := parse_ty ps :: !acc
          done
        end;
        eat_punct ps ">";
        e := { e = ETyApp (!e, List.rev !acc); t = None; span = sp }
    | _ -> continue_ := false
  done;
  !e

and parse_args ps : expr list =
  skip_newlines ps;
  let acc = ref [] in
  if not (is_punct ps ")") then begin
    acc := parse_expr ps ~allow_struct:true :: !acc;
    while is_punct ps "," do
      advance ps; skip_newlines ps;
      if not (is_punct ps ")") then acc := parse_expr ps ~allow_struct:true :: !acc
    done
  end;
  skip_newlines ps;
  eat_punct ps ")";
  List.rev !acc

(* struct-literal lookahead: '{' IDENT (':' | ',' | '}') *)
and struct_lit_ahead ps : bool =
  match peek_n ps 1 with
  | PUNCT "{" ->
      (match peek_n ps 2 with
       | IDENT _ ->
           (match peek_n ps 3 with
            | PUNCT p -> p = ":" || p = "," || p = "}"
            | _ -> false)
       | PUNCT "}" -> true
       | _ -> false)
  | _ -> false

(* struct-literal lookahead when the cursor is ON the '{' *)
and struct_lit_at_brace ps : bool =
  match peek_n ps 1 with
  | PUNCT "}" -> true
  | IDENT _ ->
      (match peek_n ps 2 with
       | PUNCT p -> p = ":" || p = "," || p = "}"
       | _ -> false)
  | _ -> false

(* lambda lookahead: '|' ident (',' ident)* '|' *)
and lambda_ahead ps : bool =
  let rec check i =
    match peek_n ps i with
    | IDENT _ ->
        (match peek_n ps (i + 1) with
         | PUNCT "|" -> true
         | PUNCT "," -> check (i + 2)
         | _ -> false)
    | PUNCT "|" -> true
    | _ -> false
  in
  check 1

and parse_primary ps allow_struct : expr =
  let sp = cur_sp ps in
  let mk e = { e; t = None; span = sp } in
  match cur ps with
  | INT (n, k) -> advance ps; mk (EInt (n, k))
  | FLOAT (f, k) -> advance ps; mk (EFloat (f, k))
  | CHARV c -> advance ps; mk (EChar c)
  | STR (parts, holes) ->
      advance ps;
      let hole_exprs =
        List.map
          (fun (text, hsp) ->
            try parse_hole text hsp
            with Span.Error (code, msg, _) -> Span.fail code msg hsp)
          holes
      in
      mk (EStr (parts, hole_exprs))
  | PUNCT "||" ->
      (* lambda with no parameter: || expr *)
      advance ps;
      mk (ELam ([], parse_expr ps ~allow_struct:true))
  | PUNCT "|" when lambda_ahead ps ->
      advance ps;
      let params = ref [] in
      while not (is_punct ps "|") do
        let sp2 = cur_sp ps in
        params := { p = PVar (eat_ident ps); span = sp2 } :: !params;
        if is_punct ps "," then advance ps
      done;
      eat_punct ps "|";
      let body =
        if is_punct ps "{" then mk (EBlock (parse_block ps))
        else parse_expr ps ~allow_struct:true
      in
      mk (ELam (List.rev !params, body))
  | PUNCT "(" ->
      advance ps;
      if is_punct ps ")" then (advance ps; mk EUnit)
      else begin
        let first = parse_expr ps ~allow_struct:true in
        if is_punct ps ")" then (advance ps; first)
        else begin
          let acc = ref [ first ] in
          while is_punct ps "," do
            advance ps; skip_newlines ps;
            if not (is_punct ps ")") then acc := parse_expr ps ~allow_struct:true :: !acc
          done;
          eat_punct ps ")";
          mk (ETuple (List.rev !acc))
        end
      end
  | PUNCT "[" ->
      advance ps;
      skip_newlines ps;
      if is_punct ps "]" then (advance ps; mk (EArray []))
      else begin
        let first = parse_expr ps ~allow_struct:true in
        if is_punct ps ";" then begin
          advance ps;
          let n = parse_expr ps ~allow_struct:false in
          eat_punct ps "]";
          mk (ERepeat (first, n))
        end
        else begin
          let acc = ref [ first ] in
          while is_punct ps "," do
            advance ps; skip_newlines ps;
            if not (is_punct ps "]") then acc := parse_expr ps ~allow_struct:true :: !acc
          done;
          eat_punct ps "]";
          mk (EArray (List.rev !acc))
        end
      end
  | IDENT "true" -> advance ps; mk (EBool true)
  | IDENT "false" -> advance ps; mk (EBool false)
  | IDENT "if" -> parse_if ps
  | IDENT "match" -> parse_match ps
  | IDENT "while" ->
      advance ps;
      let cond = parse_expr ps ~allow_struct:false in
      let b = parse_block ps in
      mk (EWhile (cond, b))
  | IDENT "loop" ->
      advance ps;
      let b = parse_block ps in
      mk (ELoop b)
  | IDENT "for" ->
      advance ps;
      let p = parse_pat ps in
      eat_kw ps "in";
      let it = parse_expr ps ~allow_struct:false in
      let b = parse_block ps in
      mk (EFor (p, it, b))
  | IDENT "break" ->
      advance ps;
      let v =
        if is_nl ps || is_punct ps "}" || is_punct ps ";" || is_punct ps "," || is_punct ps ")" || cur ps = EOF
        then None
        else Some (parse_expr ps ~allow_struct:false)
      in
      mk (EBreak v)
  | IDENT "continue" -> advance ps; mk EContinue
  | IDENT "return" ->
      advance ps;
      let v =
        if is_nl ps || is_punct ps "}" || is_punct ps ";" || is_punct ps "," || is_punct ps ")" || cur ps = EOF
        then None
        else Some (parse_expr ps ~allow_struct:false)
      in
      mk (EReturn v)
  | IDENT "spawn" -> advance ps; mk (ESpawn (parse_expr ps ~allow_struct:false))
  | IDENT "comptime" -> advance ps; mk (EComptime (parse_expr ps ~allow_struct:false))
  | IDENT "unsafe" -> advance ps; let b = parse_block ps in mk (EUnsafe b)
  | IDENT "scope" -> advance ps; let b = parse_block ps in mk (EScope b)
  | IDENT "handle" -> parse_handle ps
  | IDENT "stringify" when is_punct_ahead ps "(" ->
      advance ps; advance ps;
      let e = parse_expr ps ~allow_struct:true in
      eat_punct ps ")";
      mk (EStringify e)
  | IDENT name ->
      (* comprehension sugar: sum/min/max/fold ( ... for ... ) *)
      if (name = "sum" || name = "min" || name = "max" || name = "fold") && is_punct_ahead ps "(" then begin
        let save = ps.i in
        advance ps; advance ps;
        let first = parse_expr ps ~allow_struct:true in
        if is_kw ps "for" then begin
          let kind = match name with
            | "sum" -> CSum | "min" -> CMin | "max" -> CMax | _ -> CFold in
          advance ps;
          let p = parse_pat ps in
          eat_kw ps "in";
          let it = parse_expr ps ~allow_struct:false in
          eat_punct ps ")";
          let init =
            if is_ident ps && (match cur ps with IDENT "init" -> true | _ -> false) then begin
              advance ps;
              Some (parse_expr ps ~allow_struct:false)
            end else None
          in
          (match kind, init with
           | CFold, Some i0 -> mk (ECompInit (kind, first, p, it, i0))
           | CFold, None -> err ps "fold requires 'init <expr>'"
           | _, Some _ -> err ps "'init' is only allowed with fold"
           | _, None -> mk (EComp (kind, first, p, it)))
        end
        else begin
          ps.i <- save;
          parse_ident_expr ps allow_struct name sp
        end
      end
      else parse_ident_expr ps allow_struct name sp
  | _ -> err ps "expected an expression"

and parse_ident_expr ps allow_struct name sp : expr =
  let mk e = { e; t = None; span = sp } in
  advance ps;   (* consume the identifier itself *)
  (* qualified name *)
  let path = ref [ name ] in
  let is_path = ref false in
  let save = ps.i in
  let ok = ref true in
  while !ok && is_punct ps "::" && not (is_punct_ahead ps "<") do
    advance ps;
    (match cur ps with
     | IDENT seg when not (is_keyword seg) -> advance ps; path := seg :: !path; is_path := true
     | _ -> ps.i <- save; path := [ name ]; is_path := false; ok := false)
  done;
  if !is_path then begin
    if is_punct ps "(" then begin
      advance ps;
      let args = parse_args ps in
      mk (ECall (mk (EPath (List.rev !path)), args))
    end
    else mk (EPath (List.rev !path))
  end
  else begin
    let e = mk (EVar name) in
    if allow_struct && is_punct ps "{" && struct_lit_at_brace ps then begin
      advance ps;
      let fields = parse_struct_fields ps in
      mk (EStruct ([ name ], fields))
    end
    else e
  end

and parse_struct_fields ps : (string * expr) list =
  skip_newlines ps;
  let acc = ref [] in
  if not (is_punct ps "}") then begin
    let parse_field () =
      let f = eat_ident ps in
      if is_punct ps ":" then (advance ps; let e = parse_expr ps ~allow_struct:true in (f, e))
      else (f, { e = EVar f; t = None; span = cur_sp ps })
    in
    acc := parse_field () :: !acc;
    while is_punct ps "," || is_punct ps ";" || is_nl ps do
      skip_seps ps;
      if is_punct ps "}" then ()
      else if is_ident ps || (match cur ps with IDENT _ -> true | _ -> false) then
        acc := parse_field () :: !acc
      else ()
    done
  end;
  skip_seps ps;
  eat_punct ps "}";
  List.rev !acc

and parse_if ps : expr =
  let sp = cur_sp ps in
  eat_kw ps "if";
  let cond = parse_expr ps ~allow_struct:false in
  let then_b = parse_block ps in
  let else_b =
    if is_kw ps "else" then begin
      advance ps;
      if is_kw ps "if" then Some [ SExpr (parse_if ps) ]
      else Some (parse_block ps)
    end
    else None
  in
  { e = EIf (cond, then_b, else_b); t = None; span = sp }

and parse_match ps : expr =
  let sp = cur_sp ps in
  eat_kw ps "match";
  let scrut = parse_expr ps ~allow_struct:false in
  eat_punct ps "{";
  skip_seps ps;
  let arms = ref [] in
  while not (is_punct ps "}") do
    let p = parse_pat ps in
    let guard =
      if is_kw ps "if" then (advance ps; Some (parse_expr ps ~allow_struct:false))
      else None
    in
    eat_punct ps "=>";
    let body = parse_expr ps ~allow_struct:true in
    arms := { arm_pat = p; arm_guard = guard; arm_body = body } :: !arms;
    if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
    else if not (is_punct ps "}") then err ps "expected ',' or newline between match arms"
  done;
  eat_punct ps "}";
  { e = EMatch (scrut, List.rev !arms); t = None; span = sp }

(* handle: effect handlers and schedule handlers *)
and parse_handle ps : expr =
  let sp = cur_sp ps in
  eat_kw ps "handle";
  let scrut = parse_expr ps ~allow_struct:false in
  eat_kw ps "with";
  (* schedule shape 1: with TARGET { fields } in block *)
  if (match cur ps with IDENT _ -> true | _ -> false) && is_punct_ahead ps "{" then begin
    let tgt = parse_sched_target ps in
    let fields = parse_sched_fields ps in
    eat_kw ps "in";
    let b = parse_block ps in
    { e = EHandleSched ([ { sc_step = None; sc_target = tgt; sc_fields = fields } ], b); t = None; span = sp }
  end
  else begin
    eat_punct ps "{";
    skip_seps ps;
    (* decide effect handler vs schedule handler by first arm shape *)
    let is_eff_arm =
      match peek_n ps 1, peek_n ps 2 with
      | PUNCT "=>", IDENT "fn" -> true
      | _ -> false
    in
    if is_eff_arm then begin
      let arms = ref [] in
      while not (is_punct ps "}") do
        let op = ref [ eat_any_ident ps ] in
        while is_punct ps "::" do advance ps; op := eat_any_ident ps :: !op done;
        eat_punct ps "=>";
        eat_kw ps "fn";
        eat_punct ps "(";
        let params = ref [] in
        if not (is_punct ps ")") then begin
          params := eat_ident ps :: !params;
          while is_punct ps "," do advance ps; params := eat_ident ps :: !params done
        end;
        eat_punct ps ")";
        let body = parse_block ps in
        arms := { ea_op = List.rev !op; ea_params = List.rev !params; ea_body = body } :: !arms;
        if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
        else if not (is_punct ps "}") then err ps "expected ',' between handler arms"
      done;
      eat_punct ps "}";
      { e = EHandleEff (scrut, List.rev !arms); t = None; span = sp }
    end
    else begin
      let clauses = ref [] in
      while not (is_punct ps "}") do
        let step = eat_ident ps in
        eat_punct ps "=>";
        let tgt = parse_sched_target ps in
        let fields = parse_sched_fields ps in
        clauses := { sc_step = Some step; sc_target = tgt; sc_fields = fields } :: !clauses;
        if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
        else if not (is_punct ps "}") then err ps "expected ',' between schedule clauses"
      done;
      eat_punct ps "}";
      eat_kw ps "in";
      let b = parse_block ps in
      { e = EHandleSched (List.rev !clauses, b); t = None; span = sp }
    end
  end

and parse_sched_target ps : sched_target =
  let name = eat_any_ident ps in
  match name with
  | "CPU" -> SCPU
  | "GPU" -> SGPU
  | _ -> SIdent name

and parse_sched_fields ps : (string * sched_value) list =
  eat_punct ps "{";
  skip_seps ps;
  let rec parse_val () =
    match cur ps with
    | INT (n, _) -> advance ps; SVInt (Int64.to_int n)
    | IDENT "true" -> advance ps; SVBool true
    | IDENT "false" -> advance ps; SVBool false
    | IDENT s -> advance ps; SVIdent s
    | PUNCT "(" ->
        advance ps;
        let acc = ref [ parse_val () ] in
        while is_punct ps "," do advance ps; acc := parse_val () :: !acc done;
        eat_punct ps ")";
        SVTuple (List.rev !acc)
    | _ -> err ps "expected schedule value"
  in
  let acc = ref [] in
  while not (is_punct ps "}") do
    let f = eat_any_ident ps in
    eat_punct ps ":";
    let v = parse_val () in
    acc := (f, v) :: !acc;
    if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
    else if not (is_punct ps "}") then err ps "expected ',' or newline between schedule fields"
  done;
  eat_punct ps "}";
  List.rev !acc

(* ------------------------------------------------------------------ *)
(* Patterns                                                           *)
(* ------------------------------------------------------------------ *)

and parse_pat ps : pat =
  let sp = cur_sp ps in
  let p = parse_pat_atom ps in
  if is_punct ps ".." then begin
    advance ps;
    let hi = parse_expr ps ~allow_struct:false in
    ignore hi;
    (* range pattern: parse both bounds as expressions *)
    let lo = match p.p with
      | PInt n -> { e = EInt (n, None); t = None; span = sp }
      | PFloat f -> { e = EFloat (f, None); t = None; span = sp }
      | PVar v -> { e = EVar v; t = None; span = sp }
      | _ -> err ps "invalid range pattern lower bound"
    in
    let pat = { p = PRange (lo, hi); span = sp } in
    parse_pat_suffix ps pat
  end
  else parse_pat_suffix ps p

and parse_pat_suffix ps p : pat =
  let sp = p.span in
  if is_punct ps "|" then begin
    advance ps;
    let q = parse_pat ps in
    { p = POr (p, q); span = sp }
  end
  else p

and parse_pat_atom ps : pat =
  let sp = cur_sp ps in
  let mk p = { p; span = sp } in
  match cur ps with
  | IDENT "_" -> advance ps; mk PWild
  | INT (n, _) -> advance ps; mk (PInt n)
  | FLOAT (f, _) -> advance ps; mk (PFloat f)
  | CHARV c -> advance ps; mk (PChar c)
  | STR ([ s ], []) -> advance ps; mk (PStr s)
  | IDENT "true" -> advance ps; mk (PBool true)
  | IDENT "false" -> advance ps; mk (PBool false)
  | PUNCT "(" ->
      advance ps;
      if is_punct ps ")" then (advance ps; mk PUnit)
      else begin
        let first = parse_pat ps in
        if is_punct ps ")" then (advance ps; first)
        else begin
          let acc = ref [ first ] in
          while is_punct ps "," do advance ps; skip_newlines ps;
            if not (is_punct ps ")") then acc := parse_pat ps :: !acc
          done;
          eat_punct ps ")";
          mk (PTuple (List.rev !acc))
        end
      end
  | PUNCT "[" ->
      advance ps;
      let acc = ref [] in
      if not (is_punct ps "]") then begin
        acc := parse_pat ps :: !acc;
        while is_punct ps "," do advance ps;
          if not (is_punct ps "]") then acc := parse_pat ps :: !acc
        done
      end;
      eat_punct ps "]";
      mk (PArray (List.rev !acc))
  | IDENT name when not (is_keyword name) ->
      (* constructor or variable *)
      let is_ctor =
        (String.length name > 0 && Char.uppercase_ascii name.[0] = name.[0])
        || is_punct_ahead ps "::"
        || is_punct_ahead ps "("
      in
      if not is_ctor then (advance ps; mk (PVar name))
      else begin
        let path = ref [ name ] in
        advance ps;
        while is_punct ps "::" do
          advance ps;
          path := eat_ident ps :: !path
        done;
        let path = List.rev !path in
        if is_punct ps "(" then begin
          advance ps;
          let args = ref [] in
          if not (is_punct ps ")") then begin
            args := parse_pat ps :: !args;
            while is_punct ps "," do advance ps;
              if not (is_punct ps ")") then args := parse_pat ps :: !args
            done
          end;
          eat_punct ps ")";
          mk (PCtor (path, List.rev !args))
        end
        else if is_punct ps "{" then begin
          advance ps;
          skip_seps ps;
          let fields = ref [] in
          while not (is_punct ps "}") do
            let f = eat_ident ps in
            let p =
              if is_punct ps ":" then (advance ps; parse_pat ps)
              else { p = PVar f; span = sp }
            in
            fields := (f, p) :: !fields;
            if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
          done;
          eat_punct ps "}";
          mk (PStruct (path, List.rev !fields))
        end
        else mk (PCtor (path, []))
      end
  | _ -> err ps "expected a pattern"

(* ------------------------------------------------------------------ *)
(* Blocks and statements                                              *)
(* ------------------------------------------------------------------ *)

and parse_block ps : block =
  eat_punct ps "{";
  skip_seps ps;
  let acc = ref [] in
  while not (is_punct ps "}") do
    let s = parse_stmt ps in
    acc := s :: !acc;
    if is_punct ps "}" then ()
    else if is_punct ps ";" || is_nl ps then skip_seps ps
    else err ps "expected newline or ';' between statements"
  done;
  eat_punct ps "}";
  List.rev !acc

and parse_stmt ps : stmt =
  let sp = cur_sp ps in
  if is_kw ps "let" then begin
    advance ps;
    let is_mut =
      if is_kw ps "mut" then (advance ps; true) else false
    in
    let p = parse_pat ps in
    let ty =
      if is_punct ps ":" then (advance ps; Some (parse_ty ps)) else None
    in
    eat_punct ps "=";
    let e = parse_expr ps ~allow_struct:true in
    SLet (p, is_mut, ty, e)
  end
  else if is_kw ps "spawn" then begin
    advance ps;
    SExpr { e = ESpawn (parse_expr ps ~allow_struct:false); t = None; span = sp }
  end
  else SExpr (parse_expr ps ~allow_struct:true)

(* ------------------------------------------------------------------ *)
(* Declarations                                                       *)
(* ------------------------------------------------------------------ *)

(* Parse an interpolation hole: a single expression. *)
and parse_hole (text : string) (sp : Span.t) : expr =
  let toks = Lexer.tokenize sp.Span.file text in
  let ps = make_ps sp.Span.file toks in
  parse_expr ps ~allow_struct:true

let parse_attrs ps : attr list =
  let acc = ref [] in
  while is_punct ps "#" do
    advance ps;
    eat_punct ps "[";
    let name = eat_ident ps in
    let args =
      if is_punct ps "(" then (advance ps; let a = parse_args ps in a)
      else []
    in
    eat_punct ps "]";
    skip_seps ps;
    acc := { aname = name; aargs = args } :: !acc
  done;
  List.rev !acc

let parse_generics ps : string list =
  if not (is_punct ps "<") then []
  else begin
    advance ps;
    let acc = ref [ eat_any_ident ps ] in
    while is_punct ps "," do advance ps; acc := eat_any_ident ps :: !acc done;
    eat_punct ps ">";
    List.rev !acc
  end

let parse_bounds ps : tvar_bound list =
  if not (is_kw ps "where") then []
  else begin
    advance ps;
    let rec idlist acc =
      let id = eat_any_ident ps in
      let acc = id :: acc in
      if is_punct ps "," && (match peek_n ps 2 with PUNCT p -> p = ":" | _ -> false) then begin
        advance ps; idlist acc
      end
      else acc
    in
    let rec groups acc =
      let ids = List.rev (idlist []) in
      eat_punct ps ":";
      let traits = ref [ eat_any_ident ps ] in
      while is_punct ps "+" do advance ps; traits := eat_any_ident ps :: !traits done;
      let b = List.map (fun n -> { bname = n; btraits = List.rev !traits }) ids in
      let acc = b @ acc in
      if is_punct ps "," then (advance ps; groups acc) else acc
    in
    List.rev (groups [])
  end

let parse_params ps : param list =
  eat_punct ps "(";
  skip_newlines ps;
  let acc = ref [] in
  let parse_param () =
    let sp = cur_sp ps in
    (* self forms *)
    if is_punct ps "&" && (match peek_n ps 1 with IDENT "self" -> true | IDENT "mut" -> true | _ -> false) then begin
      advance ps;
      let is_mut = (match cur ps with IDENT "mut" -> advance ps; true | _ -> false) in
      (match cur ps with IDENT "self" -> advance ps | _ -> err ps "expected 'self'");
      { pname = { p = PVar "self"; span = sp }; pty = TSelf;
        pown = Some (if is_mut then OMut else OBorrow) }
    end
    else if is_kw ps "self" then begin
      advance ps;
      { pname = { p = PVar "self"; span = sp }; pty = TSelf; pown = None }
    end
    else begin
      let own =
        if is_kw ps "borrow" then (advance ps; Some OBorrow)
        else if is_kw ps "owned" then (advance ps; Some OOwned)
        else if is_kw ps "mut" then (advance ps; Some OMut)
        else None
      in
      let p = parse_pat ps in
      eat_punct ps ":";
      let t = parse_ty ps in
      (* ownership may appear before the name or in the type position *)
      let (own, t) =
        match t with
        | TOwned t -> (Some OOwned, t)
        | TBorrow t when own = None -> (Some OBorrow, t)
        | TMut t -> (Some OMut, t)
        | TBorrow t -> (own, t)
        | t -> (own, t)
      in
      { pname = p; pty = t; pown = own }
    end
  in
  if not (is_punct ps ")") then begin
    acc := parse_param () :: !acc;
    while is_punct ps "," do
      advance ps; skip_newlines ps;
      if not (is_punct ps ")") then acc := parse_param () :: !acc
    done
  end;
  skip_newlines ps;
  eat_punct ps ")";
  List.rev !acc

let parse_fn_ret_eff ps : ty * eff list =
  let ret =
    if is_punct ps "->" then (advance ps; parse_ty ps)
    else TUnit
  in
  let effs = if is_punct ps "!" then parse_effs ps else [] in
  (ret, effs)

let parse_fn_decl ps ~async : fn_decl =
  let name = eat_ident ps in
  let tvars = parse_generics ps in
  let fparams = parse_params ps in
  let (fret, feffs) = parse_fn_ret_eff ps in
  skip_newlines ps;
  let fbounds = parse_bounds ps in
  skip_newlines ps;
  { fname = name; ftvars = tvars; fparams; fret; feffs; fbounds; fasync = async }

let parse_item ps : item =
  let sp = cur_sp ps in
  let iattrs = parse_attrs ps in
  skip_seps ps;
  let ivis =
    if is_kw ps "pub" then (advance ps; true) else false
  in
  let it =
    match cur ps with
    | IDENT "fn" | IDENT "async" | IDENT "kernel" | IDENT "comptime" ->
        let is_comptime = (match cur ps with IDENT "comptime" -> advance ps; true | _ -> false) in
        ignore is_comptime;
        let async = (match cur ps with IDENT "async" -> advance ps; true | _ -> false) in
        let kind =
          if is_kw ps "kernel" then (advance ps; FKKernel)
          else (eat_kw ps "fn"; FKFn)
        in
        let d = parse_fn_decl ps ~async in
        let body = parse_block ps in
        DeclFn (kind, d, body)
    | IDENT "struct" ->
        advance ps;
        let name = eat_ident ps in
        let tvars = parse_generics ps in
        eat_punct ps "{";
        skip_seps ps;
        let acc = ref [] in
        while not (is_punct ps "}") do
          let f = eat_ident ps in
          eat_punct ps ":";
          let t = parse_ty ps in
          acc := { fd_name = f; fd_ty = t } :: !acc;
          if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
          else if not (is_punct ps "}") then err ps "expected ',' between struct fields"
        done;
        eat_punct ps "}";
        DeclStruct (name, tvars, List.rev !acc)
    | IDENT "enum" ->
        advance ps;
        let name = eat_ident ps in
        let tvars = parse_generics ps in
        eat_punct ps "{";
        skip_seps ps;
        let acc = ref [] in
        while not (is_punct ps "}") do
          let v = eat_ident ps in
          let args =
            if is_punct ps "(" then begin
              advance ps;
              let a = ref [ parse_ty ps ] in
              while is_punct ps "," do advance ps; a := parse_ty ps :: !a done;
              eat_punct ps ")";
              List.rev !a
            end else []
          in
          acc := { vd_name = v; vd_args = args } :: !acc;
          if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
          else if not (is_punct ps "}") then err ps "expected ',' between enum variants"
        done;
        eat_punct ps "}";
        DeclEnum (name, tvars, List.rev !acc)
    | IDENT "trait" ->
        advance ps;
        let name = eat_ident ps in
        let tvars = parse_generics ps in
        eat_punct ps "{";
        skip_seps ps;
        let acc = ref [] in
        while not (is_punct ps "}") do
          if is_kw ps "type" then begin
            advance ps;
            let n = eat_ident ps in
            acc := TIType n :: !acc
          end
          else begin
            eat_kw ps "fn";
            let d = parse_fn_decl ps ~async:false in
            acc := TIMethod d :: !acc
          end;
          if is_punct ps "," || is_punct ps ";" || is_nl ps then skip_seps ps
          else if not (is_punct ps "}") then err ps "expected newline in trait body"
        done;
        eat_punct ps "}";
        DeclTrait (name, tvars, List.rev !acc)
    | IDENT "impl" ->
        advance ps;
        let first_ty = parse_ty ps in
        let (trait, ty) =
          if is_kw ps "for" then begin
            advance ps;
            let trait_path =
              match first_ty with
              | TName (p, []) -> Some p
              | _ -> err ps "expected a trait name before 'for'"
            in
            (trait_path, parse_ty ps)
          end
          else (None, first_ty)
        in
        eat_punct ps "{";
        skip_seps ps;
        let acc = ref [] in
        while not (is_punct ps "}") do
          if is_kw ps "type" then begin
            advance ps;
            let n = eat_ident ps in
            eat_punct ps "=";
            let t = parse_ty ps in
            acc := IIType (n, t) :: !acc
          end
          else begin
            eat_kw ps "fn";
            let d = parse_fn_decl ps ~async:false in
            let body = parse_block ps in
            acc := IIMethod (trait <> None, d, body) :: !acc
          end;
          skip_seps ps
        done;
        eat_punct ps "}";
        DeclImpl (trait, ty, List.rev !acc)
    | IDENT "effect" ->
        advance ps;
        let name = eat_ident ps in
        eat_punct ps "{";
        skip_seps ps;
        let acc = ref [] in
        while not (is_punct ps "}") do
          eat_kw ps "fn";
          let n = eat_ident ps in
          eat_punct ps "(";
          let params = ref [] in
          skip_newlines ps;
          let one_param () =
            (match cur ps with
             | IDENT _ when (match peek_n ps 1 with PUNCT ":" -> true | _ -> false) ->
                 advance ps; advance ps
             | _ -> ());
            parse_ty ps
          in
          if not (is_punct ps ")") then begin
            params := one_param () :: !params;
            while is_punct ps "," do advance ps; skip_newlines ps;
              if not (is_punct ps ")") then params := one_param () :: !params
            done
          end;
          eat_punct ps ")";
          let ret = if is_punct ps "->" then (advance ps; parse_ty ps) else TUnit in
          acc := { es_name = n; es_params = List.rev !params; es_ret = ret } :: !acc;
          skip_seps ps
        done;
        eat_punct ps "}";
        DeclEffect (name, List.rev !acc)
    | IDENT "pipeline" ->
        advance ps;
        let name = eat_ident ps in
        let ty_pair =
          if is_punct ps ":" then begin
            advance ps;
            let a = parse_ty ps in
            eat_punct ps "->";
            let b = parse_ty ps in
            Some (a, b)
          end else None
        in
        eat_punct ps "{";
        skip_seps ps;
        let steps = ref [ eat_ident ps ] in
        while is_punct ps "|>" do
          advance ps; skip_seps ps;
          steps := eat_ident ps :: !steps
        done;
        skip_seps ps;
        eat_punct ps "}";
        DeclPipeline (name, ty_pair, List.rev !steps)
    | IDENT "schedule" ->
        advance ps;
        let name = eat_ident ps in
        eat_punct ps "=";
        let tgt = parse_sched_target ps in
        let fields = parse_sched_fields ps in
        DeclSchedule (name, [ { sc_step = None; sc_target = tgt; sc_fields = fields } ])
    | IDENT "tile" ->
        advance ps;
        let name = eat_ident ps in
        eat_punct ps "=";
        eat_punct ps "(";
        let acc = ref [ (match cur ps with INT (n, _) -> advance ps; Int64.to_int n | _ -> err ps "expected integer") ] in
        while is_punct ps "," do
          advance ps;
          acc := (match cur ps with INT (n, _) -> advance ps; Int64.to_int n | _ -> err ps "expected integer") :: !acc
        done;
        eat_punct ps ")";
        DeclTile (name, List.rev !acc)
    | IDENT "import" ->
        advance ps;
        (match cur ps with
         | STR ([ path ], []) ->
             advance ps;
             if is_kw ps "as" then (advance ps; DeclImport (ImpFile path, Some (ImpAs (eat_ident ps))))
             else DeclImport (ImpFile path, None)
         | IDENT _ ->
             let path = ref [ eat_ident ps ] in
             let rec collect () =
               if is_punct ps "::" && (match peek_n ps 1 with IDENT _ -> true | _ -> false) then begin
                 advance ps; path := eat_ident ps :: !path; collect ()
               end
             in
             collect ();
             let p = List.rev !path in
             if is_punct ps "::" && is_punct_ahead ps "{" then begin
               advance ps; advance ps;
               let items = ref [] in
               skip_seps ps;
               if is_punct ps "*" then (advance ps; items := [])
               else begin
                 items := [ eat_ident ps ];
                 while is_punct ps "," do advance ps; items := eat_ident ps :: !items done
              end;
               eat_punct ps "}";
               DeclImport (ImpPath p, Some (ImpSelect (List.rev !items)))
             end
             else if is_kw ps "as" then begin
               advance ps; DeclImport (ImpPath p, Some (ImpAs (eat_ident ps)))
             end
             else DeclImport (ImpPath p, None)
         | _ -> err ps "expected import source")
    | IDENT "macro" ->
        advance ps;
        let name = eat_ident ps in
        eat_punct ps "(";
        let params = ref [] in
        if not (is_punct ps ")") then begin
          params := eat_ident ps :: !params;
          while is_punct ps "," do advance ps; params := eat_ident ps :: !params done
        end;
        eat_punct ps ")";
        let body = parse_block ps in
        DeclMacro (name, List.rev !params, body)
    | IDENT "const" ->
        advance ps;
        let name = eat_ident ps in
        eat_punct ps ":";
        let t = parse_ty ps in
        eat_punct ps "=";
        let e = parse_expr ps ~allow_struct:true in
        DeclConst (name, Some t, e)
    | IDENT "type" ->
        advance ps;
        let name = eat_ident ps in
        let tvars = parse_generics ps in
        eat_punct ps "=";
        let t = parse_ty ps in
        DeclTypeAlias (name, tvars, t)
    | IDENT "let" ->
        (* top-level let treated as a global constant *)
        let s = parse_stmt ps in
        (match s with
         | SLet ({ p = PVar n; _ }, _, t, e) -> DeclConst (n, t, e)
         | _ -> err ps "invalid top-level let")
    | _ -> err ps "expected a declaration"
  in
  { it; ivis; iattrs; ispan = sp }

let parse_program ps : item list =
  skip_seps ps;
  let acc = ref [] in
  while cur ps <> EOF do
    let item = parse_item ps in
    acc := item :: !acc;
    skip_seps ps
  done;
  List.rev !acc

(* ------------------------------------------------------------------ *)
(* Entry points                                                       *)
(* ------------------------------------------------------------------ *)

let parse_tokens file (toks : (token * Span.t) list) : item list =
  let ps = make_ps file toks in
  parse_program ps

let parse_file (file : string) (src : string) : item list =
  let toks = Lexer.tokenize file src in
  parse_tokens file toks

