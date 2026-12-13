(* fmt.ml — canonical pretty-printer / formatter for Tessel *)

open Ast

let prec_of_binop = function
  | Or -> 1
  | And -> 2
  | Eq | Ne | Lt | Le | Gt | Ge -> 3
  | BitOr -> 4
  | BitXor -> 5
  | BitAnd -> 6
  | Shl | Shr -> 7
  | Add | Sub -> 8
  | Mul | Div | Mod -> 9
  | Pow -> 11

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
      "Tensor<" ^ string_of_ty t ^ ", ["
      ^ String.concat ", " (List.map string_of_dim dims) ^ "]>"
  | TArray (t, e) -> "[" ^ string_of_ty t ^ "; " ^ string_of_expr e ^ "]"
  | TTuple ts -> "(" ^ String.concat ", " (List.map string_of_ty ts) ^ ")"
  | TFun (args, ret, effs) ->
      "fn(" ^ String.concat ", " (List.map string_of_ty args) ^ ") -> " ^ string_of_ty ret
      ^ (match effs with [] -> "" | _ -> " " ^ string_of_effs effs)
  | TBorrow t -> "borrow " ^ string_of_ty t
  | TOwned t -> "owned " ^ string_of_ty t
  | TMut t -> "mut " ^ string_of_ty t
  | TVar _ -> "_"

and string_of_dim = function
  | DImm n -> string_of_int n
  | DVar v -> v

and string_of_eff = function
  | EBase s -> s
  | EFail t -> "Fail<" ^ string_of_ty t ^ ">"
  | EEffVar v -> v

and string_of_effs es = "! {" ^ String.concat ", " (List.map string_of_eff es) ^ "}"

and string_of_expr ?(prec = 0) (e : expr) : string =
  let s = string_of_expr_ e in
  let my_prec = expr_prec e in
  if my_prec < prec then "(" ^ s ^ ")" else s

and expr_prec e =
  match e.e with
  | EAssign _ | EAssignOp _ -> 0
  | EBinop (op, _, _) -> (match op with Add | Sub | Mul | Div | Mod | Pow | Eq | Ne | Lt | Le | Gt | Ge | And | Or | BitAnd | BitOr | BitXor | Shl | Shr -> prec_of_binop op)
  | ERange _ -> 1
  | EPipe _ -> 1
  | ETry _ | ECast _ -> 12
  | _ -> 20

and string_of_expr_ (e : expr) : string =
  match e.e with
  | EInt (n, Some k) -> Int64.to_string n ^ numkind_to_string k
  | EInt (n, None) -> Int64.to_string n
  | EFloat (f, Some k) -> string_of_float f ^ numkind_to_string k
  | EFloat (f, None) -> string_of_float f
  | EBool b -> string_of_bool b
  | EChar c ->
      if c >= 32 && c < 127 then Printf.sprintf "'%c'" (Char.chr c)
      else Printf.sprintf "'\\u{%x}'" c
  | EStr (parts, holes) ->
      if holes = [] then Printf.sprintf "%S" (List.hd parts)
      else begin
        let b = Buffer.create 16 in
        Buffer.add_char b '"';
        let rec zip ps hs =
          match ps, hs with
          | p :: ps, h :: hs ->
              Buffer.add_string b p;
              Buffer.add_char b '{';
              Buffer.add_string b (string_of_expr h);
              Buffer.add_char b '}';
              zip ps hs
          | [ last ], [] -> Buffer.add_string b last
          | _ -> ()
        in
        zip parts holes;
        Buffer.add_char b '"';
        Buffer.contents b
      end
  | EUnit -> "()"
  | EArray es -> "[" ^ String.concat ", " (List.map string_of_expr es) ^ "]"
  | ERepeat (v, n) -> "[" ^ string_of_expr v ^ "; " ^ string_of_expr n ^ "]"
  | ETuple es -> "(" ^ String.concat ", " (List.map string_of_expr es) ^ ")"
  | EVar v -> v
  | EPath p -> String.concat "::" p
  | EBinop (op, a, b) ->
      let p = prec_of_binop op in
      Printf.sprintf "%s %s %s" (string_of_expr ~prec:p a) (binop_to_string op)
        (string_of_expr ~prec:(p + 1) b)
  | EUnop (op, a) -> unop_to_string op ^ string_of_expr ~prec:12 a
  | ERange (a, b) -> string_of_expr ~prec:2 a ^ ".." ^ string_of_expr ~prec:2 b
  | ECall (f, args) ->
      string_of_expr ~prec:12 f ^ "(" ^ String.concat ", " (List.map string_of_expr args) ^ ")"
  | ETyApp (f, tys) ->
      string_of_expr ~prec:12 f ^ "::<"
      ^ String.concat ", " (List.map string_of_ty tys) ^ ">"
  | EIndex (recv, idxs) ->
      string_of_expr ~prec:12 recv ^ "["
      ^ String.concat ", " (List.map string_of_expr idxs) ^ "]"
  | EField (recv, f) -> string_of_expr ~prec:12 recv ^ "." ^ f
  | EMethod (recv, m, args) ->
      string_of_expr ~prec:12 recv ^ "." ^ m ^ "("
      ^ String.concat ", " (List.map string_of_expr args) ^ ")"
  | EIf (cond, then_b, else_b) ->
      let base =
        "if " ^ string_of_expr cond ^ " " ^ string_of_block 0 then_b
      in
      (match else_b with
       | None -> base
       | Some [ SExpr ({ e = EIf _; _ } as i) ] ->
           base ^ " else " ^ string_of_expr i
       | Some b -> base ^ " else " ^ string_of_block 0 b)
  | EMatch (scrut, arms) ->
      "match " ^ string_of_expr scrut ^ " {\n"
      ^ String.concat ""
          (List.map
             (fun arm ->
               "    " ^ string_of_pat arm.arm_pat
               ^ (match arm.arm_guard with
                  | Some g -> " if " ^ string_of_expr g
                  | None -> "")
               ^ " => " ^ string_of_expr arm.arm_body ^ ",\n")
             arms)
      ^ "}"
  | EWhile (cond, body) ->
      "while " ^ string_of_expr cond ^ " " ^ string_of_block 0 body
  | ELoop body -> "loop " ^ string_of_block 0 body
  | EFor (pat, iter, body) ->
      "for " ^ string_of_pat pat ^ " in " ^ string_of_expr iter ^ " "
      ^ string_of_block 0 body
  | EBreak (Some v) -> "break " ^ string_of_expr v
  | EBreak None -> "break"
  | EContinue -> "continue"
  | EReturn (Some v) -> "return " ^ string_of_expr v
  | EReturn None -> "return"
  | EPipe (a, b) -> string_of_expr ~prec:2 a ^ " |> " ^ string_of_expr ~prec:2 b
  | ETry v -> string_of_expr ~prec:12 v ^ "?"
  | ECast (v, t) -> string_of_expr ~prec:12 v ^ " as " ^ string_of_ty t
  | EAssign (l, r) -> string_of_expr l ^ " = " ^ string_of_expr r
  | EAssignOp (op, l, r) ->
      string_of_expr l ^ " " ^ binop_to_string op ^ "= " ^ string_of_expr r
  | EStruct (path, fields) ->
      String.concat "::" path ^ " { "
      ^ String.concat ", "
          (List.map
             (fun (n, v) ->
               match v.e with
               | EVar m when m = n -> n
               | _ -> n ^ ": " ^ string_of_expr v)
             fields)
      ^ " }"
  | EEnum (path, []) -> String.concat "::" path
  | EEnum (path, args) ->
      String.concat "::" path ^ "(" ^ String.concat ", " (List.map string_of_expr args) ^ ")"
  | EBlock b -> string_of_block 0 b
  | EComp (kind, body, pat, iter) ->
      comp_kw kind ^ "(" ^ string_of_expr body ^ " for " ^ string_of_pat pat ^ " in "
      ^ string_of_expr iter ^ ")"
  | ECompInit (CFold, body, pat, iter, init) ->
      "fold(" ^ string_of_expr body ^ " for " ^ string_of_pat pat ^ " in "
      ^ string_of_expr iter ^ ") init " ^ string_of_expr init
  | ECompInit (_, _, _, _, _) -> "<invalid init>"
  | ESpawn v -> "spawn " ^ string_of_expr ~prec:12 v
  | ELam (params, body) ->
      "|" ^ String.concat ", " (List.map string_of_pat params) ^ "| "
      ^ string_of_expr body
  | EScope b -> "scope " ^ string_of_block 0 b
  | EAwait v -> string_of_expr ~prec:12 v ^ ".await"
  | EComptime v -> "comptime " ^ string_of_expr ~prec:12 v
  | EUnsafe b -> "unsafe " ^ string_of_block 0 b
  | EHandleEff (scrut, arms) ->
      "handle " ^ string_of_expr scrut ^ " with {\n"
      ^ String.concat ""
          (List.map
             (fun arm ->
               "    " ^ String.concat "::" arm.ea_op ^ " => fn("
               ^ String.concat ", " arm.ea_params ^ ") "
               ^ string_of_block 1 arm.ea_body ^ ",\n")
             arms)
      ^ "}"
  | EHandleSched (clauses, body) ->
      let clause_str c =
        (match c.sc_step with Some s -> s ^ " => " | None -> "")
        ^ sched_target_str c.sc_target ^ " "
        ^ sched_fields_str c.sc_fields
      in
      (match clauses with
       | [ c ] when c.sc_step = None ->
           "handle with " ^ clause_str c ^ " in " ^ string_of_block 0 body
       | _ ->
           "handle with {\n    "
           ^ String.concat ",\n    " (List.map clause_str clauses)
           ^ "\n} in " ^ string_of_block 0 body)
  | EStringify v -> "stringify(" ^ string_of_expr v ^ ")"

and comp_kw = function
  | CSum -> "sum" | CMin -> "min" | CMax -> "max" | CFold -> "fold"

and sched_target_str = function
  | SCPU -> "CPU" | SGPU -> "GPU" | SIdent s -> s

and sched_value_str = function
  | SVInt n -> string_of_int n
  | SVBool b -> string_of_bool b
  | SVIdent s -> s
  | SVTuple vs -> "(" ^ String.concat ", " (List.map sched_value_str vs) ^ ")"

and sched_fields_str fields =
  "{ "
  ^ String.concat " " (List.map (fun (n, v) -> n ^ ": " ^ sched_value_str v) fields)
  ^ " }"

and string_of_block (indent : int) (b : block) : string =
  let pad = String.make (4 * (indent + 1)) ' ' in
  let close = String.make (4 * indent) ' ' in
  match b with
  | [] -> "{ }"
  | _ ->
      "{\n"
      ^ String.concat ""
          (List.map
             (fun st ->
               match st with
               | SLet (pat, is_mut, ty, init) ->
                   pad ^ "let " ^ (if is_mut then "mut " else "")
                   ^ string_of_pat pat
                   ^ (match ty with Some t -> ": " ^ string_of_ty t | None -> "")
                   ^ " = " ^ string_of_expr init ^ "\n"
               | SExpr e -> pad ^ string_of_expr e ^ "\n")
             b)
      ^ close ^ "}"

and string_of_pat (p : pat) : string =
  match p.p with
  | PWild -> "_"
  | PVar v -> v
  | PUnit -> "()"
  | PBool b -> string_of_bool b
  | PInt n -> Int64.to_string n
  | PFloat f -> string_of_float f
  | PChar c -> Printf.sprintf "'\\u{%x}'" c
  | PStr s -> Printf.sprintf "%S" s
  | PTuple ps -> "(" ^ String.concat ", " (List.map string_of_pat ps) ^ ")"
  | PArray ps -> "[" ^ String.concat ", " (List.map string_of_pat ps) ^ "]"
  | PStruct (path, fields) ->
      String.concat "::" path ^ " { "
      ^ String.concat ", "
          (List.map
             (fun (n, p) ->
               match p.p with
               | PVar v when v = n -> n
               | _ -> n ^ ": " ^ string_of_pat p)
             fields)
      ^ " }"
  | PCtor (path, []) -> String.concat "::" path
  | PCtor (path, args) ->
      String.concat "::" path ^ "(" ^ String.concat ", " (List.map string_of_pat args) ^ ")"
  | PRange (lo, hi) -> string_of_expr lo ^ ".." ^ string_of_expr hi
  | POr (a, b) -> string_of_pat a ^ " | " ^ string_of_pat b

(* ------------------------------------------------------------------ *)
(* Declarations                                                       *)
(* ------------------------------------------------------------------ *)

let string_of_param (prm : param) : string =
  match prm.pname.p, prm.pty with
  | PVar "self", TSelf ->
      (match prm.pown with
       | None -> "self"
       | Some OBorrow -> "&self"
       | Some OMut -> "&mut self"
       | Some OOwned -> "self")
  | _ ->
      (match prm.pown with
       | Some o -> own_to_string o ^ " "
       | None -> "")
      ^ (match prm.pname.p with
         | PVar v -> v
         | p -> "(" ^ string_of_pat { p; span = prm.pname.span } ^ ")")
      ^ ": " ^ string_of_ty prm.pty

let string_of_bounds bounds =
  match bounds with
  | [] -> ""
  | _ ->
      let groups =
        List.map (fun b -> b.bname ^ ": " ^ String.concat " + " b.btraits) bounds
      in
      " where " ^ String.concat ", " groups

let string_of_generics = function
  | [] -> ""
  | tvars -> "<" ^ String.concat ", " tvars ^ ">"

let string_of_fndecl (kw : string) (d : fn_decl) : string =
  (if d.fasync then "async " else "")
  ^ kw ^ " " ^ d.fname ^ string_of_generics d.ftvars ^ "("
  ^ String.concat ", " (List.map string_of_param d.fparams) ^ ")"
  ^ (match d.fret with TUnit -> "" | t -> " -> " ^ string_of_ty t)
  ^ (match d.feffs with [] -> "" | effs -> " " ^ string_of_effs effs)
  ^ string_of_bounds d.fbounds

let string_of_attr (a : attr) : string =
  match a.aargs with
  | [] -> "#[" ^ a.aname ^ "]"
  | args ->
      "#[" ^ a.aname ^ "(" ^ String.concat ", " (List.map string_of_expr args) ^ ")]"

let string_of_import (src : import_src) (spec : import_spec option) : string =
  let base =
    match src with
    | ImpFile f -> Printf.sprintf "%S" f
    | ImpPath p -> String.concat "::" p
  in
  match spec with
  | None -> "import " ^ base
  | Some (ImpAs n) -> "import " ^ base ^ " as " ^ n
  | Some (ImpSelect []) -> "import " ^ base ^ "::*"
  | Some (ImpSelect items) ->
      "import " ^ base ^ "::{" ^ String.concat ", " items ^ "}"

let string_of_item (it : item) : string =
  let vis = if it.ivis then "pub " else "" in
  let attrs =
    match it.iattrs with
    | [] -> ""
    | a -> String.concat "" (List.map (fun a -> string_of_attr a ^ "\n") a)
  in
  attrs
  ^ (match it.it with
     | DeclFn (FKFn, d, body) -> vis ^ string_of_fndecl "fn" d ^ " " ^ string_of_block 0 body
     | DeclFn (FKKernel, d, body) ->
         vis ^ string_of_fndecl "kernel" d ^ " " ^ string_of_block 0 body
     | DeclStruct (name, tvars, fields) ->
         vis ^ "struct " ^ name ^ string_of_generics tvars ^ " {\n"
         ^ String.concat ""
             (List.map
                (fun f -> "    " ^ f.fd_name ^ ": " ^ string_of_ty f.fd_ty ^ ",\n")
                fields)
         ^ "}"
     | DeclEnum (name, tvars, variants) ->
         vis ^ "enum " ^ name ^ string_of_generics tvars ^ " {\n"
         ^ String.concat ""
             (List.map
                (fun v ->
                  "    " ^ v.vd_name
                  ^ (match v.vd_args with
                     | [] -> ""
                     | args -> "(" ^ String.concat ", " (List.map string_of_ty args) ^ ")")
                  ^ ",\n")
                variants)
         ^ "}"
     | DeclTrait (name, tvars, items) ->
         vis ^ "trait " ^ name ^ string_of_generics tvars ^ " {\n"
         ^ String.concat ""
             (List.map
                (function
                  | TIType t -> "    type " ^ t ^ "\n"
                  | TIMethod d -> "    " ^ string_of_fndecl "fn" d ^ "\n")
                items)
         ^ "}"
     | DeclImpl (trait, ty, items) ->
         "impl "
         ^ (match trait with Some t -> String.concat "::" t ^ " for " | None -> "")
         ^ string_of_ty ty ^ " {\n"
         ^ String.concat ""
             (List.map
                (function
                  | IIType (n, t) -> "    type " ^ n ^ " = " ^ string_of_ty t ^ "\n"
                  | IIMethod (_, d, body) ->
                      "    " ^ string_of_fndecl "fn" d ^ " " ^ string_of_block 1 body ^ "\n")
                items)
         ^ "}"
     | DeclEffect (name, ops) ->
         vis ^ "effect " ^ name ^ " {\n"
         ^ String.concat ""
             (List.map
                (fun op ->
                  "    fn " ^ op.es_name ^ "("
                  ^ String.concat ", " (List.map string_of_ty op.es_params) ^ ") -> "
                  ^ string_of_ty op.es_ret ^ "\n")
                ops)
         ^ "}"
     | DeclPipeline (name, ty_pair, steps) ->
         vis ^ "pipeline " ^ name
         ^ (match ty_pair with
            | Some (a, b) -> ": " ^ string_of_ty a ^ " -> " ^ string_of_ty b
            | None -> "")
         ^ " { " ^ String.concat " |> " steps ^ " }"
     | DeclSchedule (name, clauses) ->
         let clause_str c =
           (match c.sc_step with Some s -> s ^ " => " | None -> "")
           ^ sched_target_str c.sc_target ^ " "
           ^ sched_fields_str c.sc_fields
         in
         "schedule " ^ name ^ " = "
         ^ String.concat " " (List.map clause_str clauses)
     | DeclTile (name, dims) ->
         "tile " ^ name ^ " = (" ^ String.concat ", " (List.map string_of_int dims) ^ ")"
     | DeclImport (src, spec) -> string_of_import src spec
     | DeclMacro (name, params, body) ->
         "macro " ^ name ^ "(" ^ String.concat ", " params ^ ") "
         ^ string_of_block 0 body
     | DeclConst (name, ty, e) ->
         vis ^ "const " ^ name
         ^ (match ty with Some t -> ": " ^ string_of_ty t | None -> "")
         ^ " = " ^ string_of_expr e
     | DeclTypeAlias (name, tvars, ty) ->
         vis ^ "type " ^ name ^ string_of_generics tvars ^ " = " ^ string_of_ty ty)

let format_program (items : item list) : string =
  String.concat "\n\n" (List.map string_of_item items) ^ "\n"
