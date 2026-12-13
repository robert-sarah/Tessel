(* tir.ml — Tessel IR: textual ANF-style intermediate representation *)

open Ast

let buf = Buffer.create 1024
let emit s = Buffer.add_string buf s
let emitln s = Buffer.add_string buf s; Buffer.add_char buf '\n'

let tmp_counter = ref 0
let fresh_tmp () = incr tmp_counter; Printf.sprintf "%%t%d" !tmp_counter

(* normalize an expression to ANF: emit instructions, return the operand *)
let rec anf (e : expr) : string =
  let name = function
    | EVar v -> v
    | EInt (n, _) -> Int64.to_string n
    | EFloat (f, _) -> string_of_float f
    | EBool b -> string_of_bool b
    | EUnit -> "()"
    | EStr ([ s ], []) -> Printf.sprintf "%S" s
    | _ -> fresh_tmp ()
  in
  match e.e with
  | EVar _ | EInt _ | EFloat _ | EBool _ | EChar _ | EUnit | EPath _ -> name e.e
  | EStr (parts, holes) ->
      let operands = List.map anf holes in
      let t = fresh_tmp () in
      let pieces = ref [] in
      let add s = pieces := s :: !pieces in
      List.iter2
        (fun p o -> add (Printf.sprintf "%S" p); add o)
        (List.filteri (fun i _ -> i < List.length operands) parts) operands;
      add (Printf.sprintf "%S" (List.nth parts (List.length operands)));
      emitln (Printf.sprintf "    %s = concat %s" t (String.concat ", " (List.rev !pieces)));
      t
  | EArray es ->
      let os = List.map anf es in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = array [%s]" t (String.concat ", " os));
      t
  | ERepeat (v, n) ->
      let o = anf v and no = anf n in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = repeat %s, %s" t o no);
      t
  | ETuple es ->
      let os = List.map anf es in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = tuple (%s)" t (String.concat ", " os));
      t
  | EBinop (op, a, b) ->
      let oa = anf a and ob = anf b in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = %s %s, %s" t (binop_to_string op) oa ob);
      t
  | EUnop (op, a) ->
      let oa = anf a in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = %s%s" t (unop_to_string op) oa);
      t
  | ERange (a, b) ->
      let oa = anf a and ob = anf b in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = range %s, %s" t oa ob);
      t
  | ECall (f, args) ->
      let fname =
        match f.e with
        | EVar v -> v
        | EPath p -> String.concat "::" p
        | _ -> anf f
      in
      let os = List.map anf args in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = call %s(%s)" t fname (String.concat ", " os));
      t
  | ETyApp (f, _) -> anf f
  | EIndex (recv, idxs) ->
      let o = anf recv and os = List.map anf idxs in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = index %s, [%s]" t o (String.concat ", " os));
      t
  | EField (recv, f) ->
      let o = anf recv in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = field %s.%s" t o f);
      t
  | EMethod (recv, m, args) ->
      let o = anf recv and os = List.map anf args in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = method %s.%s(%s)" t o m (String.concat ", " os));
      t
  | ECast (v, ty) ->
      let o = anf v in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = cast %s to %s" t o (Fmt.string_of_ty ty));
      t
  | ETry v ->
      let o = anf v in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = try %s" t o);
      t
  | EPipe (a, b) ->
      anf (match b.e with
        | ECall (f, args) -> { e = ECall (f, a :: args); t = None; span = e.span }
        | _ -> { e = ECall (b, [ a ]); t = None; span = e.span })
  | EAssign (lhs, rhs) ->
      let o = anf rhs in
      (match lhs.e with
       | EVar v -> emitln (Printf.sprintf "    store %s, %s" v o)
       | EIndex (recv, idxs) ->
           let ro = anf recv and os = List.map anf idxs in
           emitln (Printf.sprintf "    store-index %s, [%s], %s" ro (String.concat ", " os) o)
       | EField (recv, f) ->
           let ro = anf recv in
           emitln (Printf.sprintf "    store-field %s.%s, %s" ro f o)
       | _ -> ());
      "()"
  | EAssignOp (op, lhs, rhs) ->
      let cur = anf lhs in
      let ro = anf rhs in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = %s %s, %s" t (binop_to_string op) cur ro);
      (match lhs.e with
       | EVar v -> emitln (Printf.sprintf "    store %s, %s" v t)
       | EIndex (recv, idxs) ->
           let ro2 = anf recv and os = List.map anf idxs in
           emitln (Printf.sprintf "    store-index %s, [%s], %s" ro2 (String.concat ", " os) t)
       | EField (recv, f) ->
           let ro2 = anf recv in
           emitln (Printf.sprintf "    store-field %s.%s, %s" ro2 f t)
       | _ -> ());
      "()"
  | EStruct (path, fields) ->
      let os = List.map (fun (n, v) -> (n, anf v)) fields in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = struct %s { %s }" t (String.concat "::" path)
                (String.concat ", " (List.map (fun (n, o) -> n ^ ": " ^ o) os)));
      t
  | EEnum (path, args) ->
      let os = List.map anf args in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = ctor %s(%s)" t (String.concat "::" path)
                (String.concat ", " os));
      t
  | EIf (cond, then_b, else_b) ->
      let o = anf cond in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = if %s then" t o);
      let tv = block_value then_b in
      emitln (Printf.sprintf "      yield %s" tv);
      (match else_b with
       | Some b ->
           emitln "    else";
           let fv = block_value b in
           emitln (Printf.sprintf "      yield %s" fv)
       | None -> emitln "    else yield ()");
      emitln "    end";
      t
  | EMatch (scrut, arms) ->
      let o = anf scrut in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = match %s" t o);
      List.iter
        (fun arm ->
          emitln (Printf.sprintf "      case %s =>" (Fmt.string_of_pat arm.arm_pat));
          let v = anf arm.arm_body in
          emitln (Printf.sprintf "        yield %s" v))
        arms;
      emitln "    end";
      t
  | EWhile (cond, body) ->
      emitln "    while:";
      let o = anf cond in
      emitln (Printf.sprintf "      cond %s" o);
      ignore (block_value body);
      emitln "    end";
      "()"
  | ELoop body ->
      emitln "    loop:";
      ignore (block_value body);
      emitln "    end";
      fresh_tmp ()
  | EFor (pat, iter, body) ->
      let o = anf iter in
      emitln (Printf.sprintf "    for %s in %s:" (Fmt.string_of_pat pat) o);
      ignore (block_value body);
      emitln "    end";
      "()"
  | EBreak (Some v) -> let o = anf v in emitln (Printf.sprintf "    break %s" o); "()"
  | EBreak None -> emitln "    break"; "()"
  | EContinue -> emitln "    continue"; "()"
  | EReturn (Some v) -> let o = anf v in emitln (Printf.sprintf "    return %s" o); "()"
  | EReturn None -> emitln "    return"; "()"
  | ESpawn v ->
      let o = anf v in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = spawn %s" t o);
      t
  | ELam (params, body) ->
      emitln (Printf.sprintf "    closure (%s):" (String.concat ", " (List.map Fmt.string_of_pat params)));
      ignore (block_value [ SExpr body ]);
      emitln "    end";
      fresh_tmp ()
  | EScope body ->
      emitln "    scope:";
      ignore (block_value body);
      emitln "    end";
      "()"
  | EAwait v ->
      let o = anf v in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = await %s" t o);
      t
  | EComptime v ->
      let o = anf v in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = comptime %s" t o);
      t
  | EUnsafe body | EBlock body -> block_value body
  | EHandleEff (scrut, arms) ->
      let o = anf scrut in
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = handle %s with" t o);
      List.iter
        (fun arm ->
          emitln (Printf.sprintf "      op %s =>" (String.concat "::" arm.ea_op));
          ignore (block_value arm.ea_body))
        arms;
      emitln "    end";
      t
  | EHandleSched (clauses, body) ->
      List.iter
        (fun c ->
          emitln (Printf.sprintf "    schedule %s %s"
                    (match c.sc_step with Some s -> s | None -> "_")
                    (match c.sc_target with SCPU -> "CPU" | SGPU -> "GPU" | SIdent s -> s)))
        clauses;
      let t = block_value body in
      t
  | EStringify v ->
      let t = fresh_tmp () in
      emitln (Printf.sprintf "    %s = stringify %s" t (Fmt.string_of_expr v));
      t
  | EComp (kind, body, pat, iter) ->
      let o = anf iter in
      let t = fresh_tmp () in
      let kw = match kind with CSum -> "sum" | CMin -> "min" | CMax -> "max" | CFold -> "fold" in
      emitln (Printf.sprintf "    %s = %s %s for %s in %s" t kw
                (Fmt.string_of_expr body) (Fmt.string_of_pat pat) o);
      t
  | ECompInit (kind, body, pat, iter, init) ->
      let o = anf iter and i = anf init in
      let t = fresh_tmp () in
      ignore kind;
      emitln (Printf.sprintf "    %s = fold %s for %s in %s init %s" t
                (Fmt.string_of_expr body) (Fmt.string_of_pat pat) o i);
      t

and block_value (b : block) : string =
  let rec go = function
    | [] -> "()"
    | [ SExpr e ] -> anf e
    | [ SLet (pat, _, _, init) ] ->
        let o = anf init in
        emitln (Printf.sprintf "    let %s = %s" (Fmt.string_of_pat pat) o);
        "()"
    | SLet (pat, _, _, init) :: rest ->
        let o = anf init in
        emitln (Printf.sprintf "    let %s = %s" (Fmt.string_of_pat pat) o);
        go rest
    | SExpr e :: rest ->
        ignore (anf e);
        go rest
  in
  go b

let emit_function (kw : string) (d : fn_decl) (body : block) : unit =
  emitln (Printf.sprintf "%s %s(%s) -> %s %s"
            kw d.fname
            (String.concat ", "
               (List.map (fun (p : param) -> Fmt.string_of_param p) d.fparams))
            (Fmt.string_of_ty d.fret)
            (match d.feffs with [] -> "" | effs -> Fmt.string_of_effs effs));
  emitln "{";
  ignore (block_value body);
  emitln "}";
  emitln ""

let emit (items : item list) : string =
  Buffer.clear buf;
  tmp_counter := 0;
  emitln "// Tessel IR (TIR) — normalized ANF form";
  emitln "";
  List.iter
    (fun (it : item) ->
      match it.it with
      | DeclFn (FKFn, d, body) -> emit_function "fn" d body
      | DeclFn (FKKernel, d, body) -> emit_function "kernel" d body
      | DeclImpl (_, _, items) ->
          List.iter
            (function
              | IIMethod (_, d, body) -> emit_function "fn" d body
              | _ -> ())
            items
      | DeclConst (name, ty, e) ->
          emitln (Printf.sprintf "const %s: %s ="
                    name (match ty with Some t -> Fmt.string_of_ty t | None -> "_"));
          ignore (anf e);
          emitln ""
      | _ -> ())
    items;
  Buffer.contents buf
