(* expand.ml — hygienic macro expansion for Tessel *)

open Ast

let fresh =
  let c = ref 0 in
  fun base -> incr c; Printf.sprintf "%s_%d" base !c

(* alpha-rename binders of a block, then substitute macro parameters *)

type ren = (string * string) list   (* old name -> fresh name *)

let rec rename_pat (r : ren) (p : pat) : pat * ren =
  match p.p with
  | PVar v ->
      let v' = fresh v in
      ({ p = PVar v'; span = p.span }, (v, v') :: r)
  | PTuple ps ->
      let (ps, r) = List.fold_left (fun (acc, r) p ->
        let (p, r) = rename_pat r p in (p :: acc, r)) ([], r) ps in
      ({ p = PTuple (List.rev ps); span = p.span }, r)
  | PArray ps ->
      let (ps, r) = List.fold_left (fun (acc, r) p ->
        let (p, r) = rename_pat r p in (p :: acc, r)) ([], r) ps in
      ({ p = PArray (List.rev ps); span = p.span }, r)
  | PStruct (path, fields) ->
      let (fs, r) = List.fold_left (fun (acc, r) (n, p) ->
        let (p, r) = rename_pat r p in ((n, p) :: acc, r)) ([], r) fields in
      ({ p = PStruct (path, List.rev fs); span = p.span }, r)
  | PCtor (path, args) ->
      let (ps, r) = List.fold_left (fun (acc, r) p ->
        let (p, r) = rename_pat r p in (p :: acc, r)) ([], r) args in
      ({ p = PCtor (path, List.rev ps); span = p.span }, r)
  | POr (a, b) ->
      let (a, r) = rename_pat r a in
      let (b, r) = rename_pat r b in
      ({ p = POr (a, b); span = p.span }, r)
  | _ -> (p, r)

let rename_in_pat_only (r : ren) (p : pat) : pat * ren = rename_pat r p

let rename_params (r : ren) (params : string list) (sp : span) : string list * ren =
  let (params, r) =
    List.fold_left
      (fun (acc, r) (nm : string) ->
        let fresh_nm = fresh nm in
        (fresh_nm :: acc, (nm, fresh_nm) :: r))
      ([], r) params
  in
  ignore sp;
  (List.rev params, r)

let rec ren_expr (r : ren) (subs : (string * expr) list) (e : expr) : expr =
  let mk e' = { e = e'; t = None; span = e.span } in
  let re = ren_expr r subs in
  match e.e with
  | EVar v ->
      (match List.assoc_opt v subs with
       | Some replacement -> replacement
       | None -> (match List.assoc_opt v r with
           | Some v' -> mk (EVar v')
           | None -> e))
  | EInt _ | EFloat _ | EBool _ | EChar _ | EUnit -> e
  | EStr (parts, holes) -> mk (EStr (parts, List.map re holes))
  | EArray es -> mk (EArray (List.map re es))
  | ERepeat (a, b) -> mk (ERepeat (re a, re b))
  | ETuple es -> mk (ETuple (List.map re es))
  | EPath p -> mk (EPath p)
  | EBinop (op, a, b) -> mk (EBinop (op, re a, re b))
  | EUnop (op, a) -> mk (EUnop (op, re a))
  | ERange (a, b) -> mk (ERange (re a, re b))
  | ECall (f, args) ->
      (* macro invocation? handled by the expansion driver *)
      mk (ECall (re f, List.map re args))
  | ETyApp (f, tys) -> mk (ETyApp (re f, tys))
  | EIndex (recv, idxs) -> mk (EIndex (re recv, List.map re idxs))
  | EField (recv, f) -> mk (EField (re recv, f))
  | EMethod (recv, m, args) -> mk (EMethod (re recv, m, List.map re args))
  | EIf (c, b1, b2) ->
      mk (EIf (re c, ren_block r subs b1,
               (match b2 with Some b -> Some (ren_block r subs b) | None -> None)))
  | EMatch (scrut, arms) ->
      mk (EMatch (re scrut,
        List.map (fun arm ->
          let (p, r') = rename_pat r arm.arm_pat in
          let g = match arm.arm_guard with Some g -> Some (ren_expr r' subs g) | None -> None in
          { arm_pat = p; arm_guard = g; arm_body = ren_expr r' subs arm.arm_body })
          arms))
  | EWhile (c, b) -> mk (EWhile (re c, ren_block r subs b))
  | ELoop b -> mk (ELoop (ren_block r subs b))
  | EFor (p, it, b) ->
      let (p, r') = rename_pat r p in
      mk (EFor (p, re it, ren_block r' subs b))
  | EBreak v -> mk (EBreak (match v with Some v -> Some (re v) | None -> None))
  | EContinue -> e
  | EReturn v -> mk (EReturn (match v with Some v -> Some (re v) | None -> None))
  | EPipe (a, b) -> mk (EPipe (re a, re b))
  | ETry v -> mk (ETry (re v))
  | ECast (v, t) -> mk (ECast (re v, t))
  | EAssign (a, b) -> mk (EAssign (re a, re b))
  | EAssignOp (op, a, b) -> mk (EAssignOp (op, re a, re b))
  | EStruct (path, fields) ->
      mk (EStruct (path, List.map (fun (n, v) -> (n, re v)) fields))
  | EEnum (path, args) -> mk (EEnum (path, List.map re args))
  | EBlock b -> mk (EBlock (ren_block r subs b))
  | EComp (kind, body, p, it) ->
      let (p, r') = rename_pat r p in
      mk (EComp (kind, ren_expr r' subs body, p, re it))
  | ECompInit (kind, body, p, it, init) ->
      let (p, r') = rename_pat r p in
      mk (ECompInit (kind, ren_expr r' subs body, p, re it, re init))
  | ESpawn v -> mk (ESpawn (re v))
  | ELam (params, body) ->
      let (params, r') =
        List.fold_left (fun (acc, r) p ->
          let (p, r) = rename_pat r p in (p :: acc, r)) ([], r) params
      in
      mk (ELam (List.rev params, ren_expr r' subs body))
  | EScope b -> mk (EScope (ren_block r subs b))
  | EAwait v -> mk (EAwait (re v))
  | EComptime v -> mk (EComptime (re v))
  | EUnsafe b -> mk (EUnsafe (ren_block r subs b))
  | EHandleEff (scrut, arms) ->
      let rename_arm arm =
        let (params, r') = rename_params r arm.ea_params e.span in
        { ea_op = arm.ea_op; ea_params = params;
          ea_body = ren_block r' subs arm.ea_body }
      in
      mk (EHandleEff (re scrut, List.map rename_arm arms))
  | EHandleSched (clauses, body) ->
      mk (EHandleSched (clauses, ren_block r subs body))
  | EStringify v -> mk (EStringify (ren_expr r subs v))

and ren_block (r : ren) (subs : (string * expr) list) (b : block) : block =
  let (b, _) =
    List.fold_left
      (fun (acc, r) st ->
        match st with
        | SLet (p, is_mut, ty, init) ->
            let init = ren_expr r subs init in
            let (p, r') = rename_pat r p in
            (SLet (p, is_mut, ty, init) :: acc, r')
        | SExpr e -> (SExpr (ren_expr r subs e) :: acc, r))
      ([], r) b
  in
  List.rev b

(* expand macro calls inside one expression; returns the new expression *)
let rec expand_expr (macros : (string, string list * block) Hashtbl.t) (e : expr) : expr =
  let mk e' = { e = e'; t = None; span = e.span } in
  let ex = expand_expr macros in
  match e.e with
  | ECall ({ e = EVar name; _ }, args) when Hashtbl.mem macros name ->
      let (params, body) = Hashtbl.find macros name in
      if List.length params <> List.length args then
        Span.fail "E-MACRO-001"
          (Printf.sprintf "macro %s expects %d arguments, got %d"
             name (List.length params) (List.length args))
          e.span;
      let args = List.map ex args in
      let subs = List.combine params args in
      (match ren_block [] subs body with
       | [ SExpr result ] -> ex result
       | stmts -> ex (mk (EBlock stmts)))
  | EStr (parts, holes) -> mk (EStr (parts, List.map ex holes))
  | EArray es -> mk (EArray (List.map ex es))
  | ERepeat (a, b) -> mk (ERepeat (ex a, ex b))
  | ETuple es -> mk (ETuple (List.map ex es))
  | EBinop (op, a, b) -> mk (EBinop (op, ex a, ex b))
  | EUnop (op, a) -> mk (EUnop (op, ex a))
  | ERange (a, b) -> mk (ERange (ex a, ex b))
  | ECall (f, args) -> mk (ECall (ex f, List.map ex args))
  | ETyApp (f, tys) -> mk (ETyApp (ex f, tys))
  | EIndex (recv, idxs) -> mk (EIndex (ex recv, List.map ex idxs))
  | EField (recv, f) -> mk (EField (ex recv, f))
  | EMethod (recv, m, args) -> mk (EMethod (ex recv, m, List.map ex args))
  | EIf (c, b1, b2) ->
      mk (EIf (ex c, expand_block macros b1,
               (match b2 with Some b -> Some (expand_block macros b) | None -> None)))
  | EMatch (scrut, arms) ->
      mk (EMatch (ex scrut,
        List.map (fun arm ->
          let g = match arm.arm_guard with Some g -> Some (ex g) | None -> None in
          { arm with arm_guard = g; arm_body = ex arm.arm_body })
          arms))
  | EWhile (c, b) -> mk (EWhile (ex c, expand_block macros b))
  | ELoop b -> mk (ELoop (expand_block macros b))
  | EFor (p, it, b) -> mk (EFor (p, ex it, expand_block macros b))
  | EBreak v -> mk (EBreak (match v with Some v -> Some (ex v) | None -> None))
  | EReturn v -> mk (EReturn (match v with Some v -> Some (ex v) | None -> None))
  | EPipe (a, b) -> mk (EPipe (ex a, ex b))
  | ETry v -> mk (ETry (ex v))
  | ECast (v, t) -> mk (ECast (ex v, t))
  | EAssign (a, b) -> mk (EAssign (ex a, ex b))
  | EAssignOp (op, a, b) -> mk (EAssignOp (op, ex a, ex b))
  | EStruct (path, fields) -> mk (EStruct (path, List.map (fun (n, v) -> (n, ex v)) fields))
  | EEnum (path, args) -> mk (EEnum (path, List.map ex args))
  | EBlock b -> mk (EBlock (expand_block macros b))
  | EComp (kind, body, p, it) -> mk (EComp (kind, ex body, p, ex it))
  | ECompInit (kind, body, p, it, init) -> mk (ECompInit (kind, ex body, p, ex it, ex init))
  | ESpawn v -> mk (ESpawn (ex v))
  | ELam (params, body) -> mk (ELam (params, ex body))
  | EScope b -> mk (EScope (expand_block macros b))
  | EAwait v -> mk (EAwait (ex v))
  | EComptime v -> mk (EComptime (ex v))
  | EUnsafe b -> mk (EUnsafe (expand_block macros b))
  | EHandleEff (scrut, arms) ->
      mk (EHandleEff (ex scrut,
        List.map (fun arm -> { arm with ea_body = expand_block macros arm.ea_body }) arms))
  | EHandleSched (clauses, body) -> mk (EHandleSched (clauses, expand_block macros body))
  | EStringify v -> mk (EStringify (ex v))
  | EVar _ | EInt _ | EFloat _ | EBool _ | EChar _ | EUnit | EPath _ | EContinue -> e

and expand_block (macros : (string, string list * block) Hashtbl.t) (b : block) : block =
  List.map
    (function
      | SLet (p, is_mut, ty, init) -> SLet (p, is_mut, ty, expand_expr macros init)
      | SExpr e -> SExpr (expand_expr macros e))
    b

(* entry point: collect macros first, then rewrite all declarations *)
let expand_macros (macros : (string, string list * block) Hashtbl.t)
    (items : item list) : item list =
  let expand_fn (d : fn_decl) (body : block) = (d, expand_block macros body) in
  List.filter_map
    (fun (it : item) ->
      match it.it with
      | DeclMacro _ -> None                       (* macros disappear after expansion *)
      | DeclFn (kind, d, body) ->
          let (_, body) = expand_fn d body in
          Some { it with it = DeclFn (kind, d, body) }
      | DeclImpl (trait, ty, items) ->
          let items =
            List.map
              (function
                | IIMethod (b, d, body) ->
                    let (_, body) = expand_fn d body in
                    IIMethod (b, d, body)
                | item -> item)
              items
          in
          Some { it with it = DeclImpl (trait, ty, items) }
      | DeclConst (name, ty, e) ->
          Some { it with it = DeclConst (name, ty, expand_expr macros e) }
      | _ -> Some it)
    items
