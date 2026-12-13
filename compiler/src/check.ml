(* check.ml — expression/statement type & effect & ownership inference *)

open Ast
open Typecheck

(* module-level table of function bodies to check *)
let bodies : (string, fnkind * fn_decl * block) Hashtbl.t = Hashtbl.create 64

(* import alias map for the module currently checked: local name -> full name *)
let import_map : (string, string) Hashtbl.t = Hashtbl.create 16

let fresh_id =
  let c = ref 0 in
  fun () -> incr c; !c

(* ------------------------------------------------------------------ *)
(* Scopes                                                             *)
(* ------------------------------------------------------------------ *)

let scope_enter ctx saved_names saved_moved =
  Hashtbl.reset saved_names;
  Hashtbl.reset saved_moved

let with_scope ctx (f : unit -> 'a) : 'a =
  let added = ref [] in
  let moved_added = ref [] in
  let orig_bind = Hashtbl.replace ctx.locals in
  ignore orig_bind;
  (* track added keys by wrapping: simpler — snapshot keys *)
  let keys_before = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.locals [] in
  let moved_before = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.moved [] in
  let r = f () in
  let keys_after = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.locals [] in
  List.iter (fun k -> if not (List.mem k keys_before) then Hashtbl.remove ctx.locals k) keys_after;
  let moved_after = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.moved [] in
  List.iter (fun k -> if not (List.mem k moved_before) then Hashtbl.remove ctx.moved k) moved_after;
  ignore added; ignore moved_added;
  r

let bind_local ctx name b = Hashtbl.replace ctx.locals name b

let is_moved ctx name = Hashtbl.mem ctx.moved name

let mark_moved ctx name = Hashtbl.replace ctx.moved name ()

let unmark_moved ctx name = Hashtbl.remove ctx.moved name

(* ------------------------------------------------------------------ *)
(* Name resolution                                                     *)
(* ------------------------------------------------------------------ *)

let resolve_name (ctx : lctx) (name : string) : string =
  match Hashtbl.find_opt import_map name with
  | Some full -> full
  | None -> name

let lookup_fn_sig (ctx : lctx) (name : string) : fn_sig option =
  let full = resolve_name ctx name in
  let candidates =
    [ full;
      (if ctx.cur_mod <> "" then ctx.cur_mod ^ "::" ^ full else full);
      "std::io::" ^ full; "std::fs::" ^ full; "std::net::" ^ full;
      "std::math::" ^ full; "std::thread::" ^ full; "std::time::" ^ full;
      "std::process::" ^ full; "std::tensor::" ^ full; "std::string::" ^ full;
      "std::path::" ^ full; "std::sync::" ^ full;
      "tensor::" ^ full; "math::" ^ full; "io::" ^ full; "fs::" ^ full;
      "net::" ^ full; "thread::" ^ full; "time::" ^ full; "process::" ^ full ]
  in
  let rec try_names = function
    | [] -> None
    | n :: rest ->
        match Hashtbl.find_opt ctx.g.fns n with
        | Some sg -> Some sg
        | None ->
            match List.assoc_opt n !builtin_sigs with
            | Some sg -> Some sg
            | None -> try_names rest
  in
  try_names candidates

let lookup_variant (ctx : lctx) (name : string) : (string * enum_info * int * ty list) option =
  let full = resolve_name ctx name in
  let vname =
    match List.rev (String.split_on_char ':' full) with s :: _ -> s | [] -> full
  in
  let try_key k =
    match Hashtbl.find_opt ctx.g.variants k with
    | Some (ename, ei) ->
        let idx, args =
          let rec find i = function
            | [] -> (-1, [])
            | (vn, va) :: _ when vn = vname -> (i, va)
            | _ :: rest -> find (i + 1) rest
          in
          find 0 ei.en_variants
        in
        if idx >= 0 then Some (ename, ei, idx, args) else None
    | None -> None
  in
  match try_key vname with
  | Some r -> Some r
  | None ->
      (* qualified variant like IoError::NotFound *)
      (match String.split_on_char ':' full with
       | [ ename; vname ] when vname <> "" ->
           (match Hashtbl.find_opt ctx.g.enums ename with
            | Some ei when Hashtbl.mem ctx.g.variants vname -> try_key vname
            | _ -> None)
       | _ -> None)

(* ------------------------------------------------------------------ *)
(* Type helpers                                                       *)
(* ------------------------------------------------------------------ *)

let instantiate_sig (sg : fn_sig) : (ty list * ty * eff list * subst * (string * ty) list) =
  let map, s = instantiate_tvars sg.sg_tvars in
  let id = fresh_id () in
  (* rename dim variables to fresh names to avoid cross-call capture *)
  List.iter (fun n -> s.dims <- (n, DVar (Printf.sprintf "%s#%d" n id)) :: s.dims) sg.sg_tvars;
  let conv t = apply_ty s (ty_of_generic map t) in
  let conv_eff e =
    match e with
    | EEffVar v when List.mem v sg.sg_tvars -> EEffVar (Printf.sprintf "%s#%d" v id)
    | EFail t -> EFail (conv t)
    | e -> e
  in
  let params = List.map (fun (pr : param) -> conv pr.pty) sg.sg_params in
  (params, conv sg.sg_ret, List.map conv_eff sg.sg_effs, s, map)

(* dimension of a compile-time Nat expression *)
let rec dim_of_expr (ctx : lctx) (e : expr) : tdim =
  match e.e with
  | EInt (n, _) -> DImm (Int64.to_int n)
  | EVar v when Hashtbl.mem ctx.natvars v -> DVar v
  | EVar v when Hashtbl.mem ctx.locals v ->
      (match (Hashtbl.find ctx.locals v).b_ty with
       | TNat -> DVar v
       | TNum _ -> DVar v
       | _ -> err "E-SHAPE-001" "dimension must be a compile-time Nat" e.span)
  | _ -> err "E-SHAPE-001" "dimension must be a compile-time Nat expression" e.span

(* ------------------------------------------------------------------ *)
(* Pattern inference                                                   *)
(* ------------------------------------------------------------------ *)

let rec infer_pat (ctx : lctx) (pat : pat) (expected : ty) : unit =
  let sp = pat.span in
  let expected = resolve_ty ctx expected in
  match pat.p with
  | PWild -> ()
  | PVar v ->
      let b = {
        b_ty = expected;
        b_mut = false;
        b_owned = not (is_copy_ty expected);
        b_borrowed = false;
        b_is_nat = (match strip expected with TNat -> true | _ -> false);
      } in
      bind_local ctx v b;
      if b.b_is_nat then Hashtbl.replace ctx.natvars v ()
  | PUnit -> unify sp (fresh_subst ()) TUnit expected
  | PBool _ -> unify sp (fresh_subst ()) TBool expected
  | PChar _ -> unify sp (fresh_subst ()) TChar expected
  | PStr _ -> unify sp (fresh_subst ()) TStr expected
  | PInt _ -> unify sp (fresh_subst ()) (fresh_lit sp false) expected
  | PFloat _ -> unify sp (fresh_subst ()) (fresh_lit sp true) expected
  | PTuple ps ->
      let fresh = List.map (fun _ -> fresh_tv ()) ps in
      unify sp (fresh_subst ()) (TTuple fresh) expected;
      List.iter2 (infer_pat ctx) ps fresh
  | PArray ps ->
      let elem = fresh_tv () in
      unify sp (fresh_subst ()) (TArray (elem, { e = EUnit; t = None; span = sp })) expected;
      List.iter (fun p -> infer_pat ctx p elem) ps
  | PStruct (path, fields) ->
      let name = List.hd (List.rev path) in
      (match Hashtbl.find_opt ctx.g.structs name with
       | None -> err "E-TYPE-001" (Printf.sprintf "unknown struct %s in pattern" name) sp
       | Some st ->
           let map, s = instantiate_tvars st.st_tvars in
           let self_ty = TName ([ name ], List.map snd map) in
           unify sp s self_ty expected;
           List.iter
             (fun (fname, fpat) ->
               match List.assoc_opt fname st.st_fields with
               | None -> err "E-TYPE-001" (Printf.sprintf "struct %s has no field %s" name fname) sp
               | Some fty -> infer_pat ctx fpat (apply_ty s (ty_of_generic map fty)))
             fields)
  | PCtor (path, args) ->
      let name = String.concat "::" path in
      (match lookup_variant ctx name with
       | None -> err "E-TYPE-001" (Printf.sprintf "unknown constructor %s in pattern" name) sp
       | Some (ename, ei, _idx, vargs) ->
           let map, s = instantiate_tvars ei.en_tvars in
           let self_ty = TName ([ ename ], List.map snd map) in
           unify sp s self_ty expected;
           if List.length args <> List.length vargs then
             err "E-TYPE-001"
               (Printf.sprintf "constructor %s expects %d arguments, got %d"
                  name (List.length vargs) (List.length args)) sp;
           List.iter2 (fun a t -> infer_pat ctx a (apply_ty s (ty_of_generic map t))) args vargs)
  | PRange (lo, hi) ->
      let t = infer_expr ctx lo in
      unify sp (fresh_subst ()) t (infer_expr ctx hi);
      unify sp (fresh_subst ()) t expected
  | POr (a, b) ->
      infer_pat ctx a expected;
      infer_pat ctx b expected

(* ------------------------------------------------------------------ *)
(* Lvalue / mutability                                                *)
(* ------------------------------------------------------------------ *)

and check_lvalue (ctx : lctx) (e : expr) : unit =
  match e.e with
  | EVar v ->
      if v = "out" && ctx.in_kernel then ()
      else begin
        match Hashtbl.find_opt ctx.locals v with
        | Some b when b.b_mut -> ()
        | Some _ -> err "E-TYPE-001" (Printf.sprintf "cannot assign to immutable binding '%s'" v) e.span
        | None ->
            if Hashtbl.mem ctx.g.consts v then
              err "E-TYPE-001" (Printf.sprintf "cannot assign to constant '%s'" v) e.span
            else err "E-TYPE-001" (Printf.sprintf "unknown binding '%s'" v) e.span
      end
  | EIndex (recv, _) -> check_lvalue_recv ctx recv e.span
  | EField (recv, _) -> check_lvalue_recv ctx recv e.span
  | _ -> err "E-TYPE-001" "invalid assignment target" e.span

and check_lvalue_recv (ctx : lctx) (recv : expr) (sp : span) : unit =
  let rec root e =
    match e.e with
    | EVar v -> Some v
    | EIndex (r, _) | EField (r, _) -> root r
    | _ -> None
  in
  match root recv with
  | Some ("out" as v) when ctx.in_kernel -> ()
  | Some v when Hashtbl.mem ctx.locals v ->
      let b = Hashtbl.find ctx.locals v in
      if b.b_mut then () else if v = "self" then ()  (* self mutability checked by caller *)
      else err "E-TYPE-001" (Printf.sprintf "cannot mutate immutable binding '%s'" v) sp
  | Some v when Hashtbl.mem ctx.g.consts v ->
      err "E-TYPE-001" (Printf.sprintf "cannot mutate constant '%s'" v) sp
  | _ -> ()

(* mark every top-level variable of an expression as moved (owned transfer) *)
and mark_move (ctx : lctx) (e : expr) : unit =
  let rec go e =
    match e.e with
    | EVar v ->
        if Hashtbl.mem ctx.locals v then begin
          let b = Hashtbl.find ctx.locals v in
          if b.b_borrowed then
            err "E-OWN-001" (Printf.sprintf "cannot move out of borrowed value '%s'" v) e.span;
          if not (is_copy_ty b.b_ty) then begin
            if is_moved ctx v then
              err "E-OWN-001" (Printf.sprintf "use of moved value '%s'" v) e.span;
            mark_moved ctx v
          end
        end
    | ETuple es -> List.iter go es
    | EArray es -> List.iter go es
    | EStruct (_, fields) -> List.iter (fun (_, e) -> go e) fields
    | EEnum (_, args) -> List.iter go args
    | _ -> ()
  in
  go e

(* ------------------------------------------------------------------ *)
(* Expression inference                                                *)
(* ------------------------------------------------------------------ *)

and infer_expr (ctx : lctx) (e : expr) : ty =
  let sp = e.span in
  let ty = infer_expr_raw ctx e in
  e.t <- Some ty;
  ty

and infer_expr_raw (ctx : lctx) (e : expr) : ty =
  let sp = e.span in
  match e.e with
  | EInt (_, Some k) -> TNum k
  | EInt (_, None) -> fresh_lit sp false
  | EFloat (_, Some k) -> TNum k
  | EFloat (_, None) -> fresh_lit sp true
  | EBool _ -> TBool
  | EChar _ -> TChar
  | EUnit -> TUnit
  | EStr (parts, holes) ->
      List.iter (fun h -> ignore (infer_expr ctx h)) holes;
      ignore parts;
      TStr
  | EArray es ->
      let elem = fresh_tv () in
      List.iter (fun x -> unify sp (fresh_subst ()) (infer_expr ctx x) elem) es;
      TArray (elem, { e = EInt (Int64.of_int (List.length es), None); t = None; span = sp })
  | ERepeat (v, n) ->
      let elem = infer_expr ctx v in
      unify sp (fresh_subst ()) (infer_expr ctx n) (TNum NUsize);
      TArray (elem, { e = EInt (1L, None); t = None; span = sp })
  | ETuple es -> TTuple (List.map (infer_expr ctx) es)
  | EVar v ->
      if is_moved ctx v then
        err "E-OWN-001" (Printf.sprintf "use of moved value '%s'" v) sp;
      (match Hashtbl.find_opt ctx.locals v with
       | Some b -> b.b_ty
       | None ->
           (match Hashtbl.find_opt ctx.g.consts v with
            | Some (t, _) -> t
            | None ->
                (* maybe a unit variant or builtin *)
                (match lookup_variant ctx v with
                 | Some (ename, ei, _, vargs) when vargs = [] ->
                     let map, _ = instantiate_tvars ei.en_tvars in
                     TName ([ ename ], List.map snd map)
                 | _ ->
                     (match lookup_fn_sig ctx v with
                      | Some sg ->
                          let (ps, ret, effs, _, _) = instantiate_sig sg in
                          TFun (ps, ret, effs)
                      | None ->
                          err "E-TYPE-001" (Printf.sprintf "unknown name '%s'" v) sp))))
  | EPath path ->
      let name = String.concat "::" path in
      (match lookup_fn_sig ctx name with
       | Some sg ->
           let (ps, ret, effs, _, _) = instantiate_sig sg in
           TFun (ps, ret, effs)
       | None ->
           (match lookup_variant ctx name with
            | Some (ename, ei, _, vargs) when vargs = [] ->
                let map, _ = instantiate_tvars ei.en_tvars in
                TName ([ ename ], List.map snd map)
            | _ ->
                if Hashtbl.mem ctx.g.pipelines name then
                  let pl = Hashtbl.find ctx.g.pipelines name in
                  TFun ([ pl.pl_in ], pl.pl_out, pl.pl_effs)
                else err "E-TYPE-001" (Printf.sprintf "unknown name '%s'" name) sp))
  | EBinop (op, a, b) ->
      let ta = infer_expr ctx a in
      let tb = infer_expr ctx b in
      infer_binop ctx sp op ta tb
  | EUnop (op, a) ->
      let ta = infer_expr ctx a in
      (match op with
       | Neg ->
           (match strip ta with
            | TNum _ | TNat -> ()
            | TVar _ -> ()
            | _ -> err "E-TYPE-001" "unary '-' requires a numeric operand" sp);
           ta
       | Not -> unify sp (fresh_subst ()) TBool ta; TBool
       | BitNot -> ta
       | RefOp -> TBorrow ta)
  | ERange (a, b) ->
      let ta = infer_expr ctx a in
      unify sp (fresh_subst ()) ta (infer_expr ctx b);
      TName ([ "Range" ], [ ta ])
  | ETyApp (f, tyargs) ->
      (* explicit generic arguments: checked against the callee at call time *)
      let ft = infer_expr ctx f in
      (match ft with
       | TFun (ps, ret, effs) ->
           ignore tyargs;
           TFun (ps, ret, effs)
       | t -> t)
  | ECall (f, args) -> infer_call ctx sp f args
  | EIndex (recv, idxs) ->
      let rt = infer_expr ctx recv in
      List.iter (fun i -> unify sp (fresh_subst ()) (infer_expr ctx i) (TNum NUsize)) idxs;
      infer_index ctx sp rt idxs
  | EField (recv, f) ->
      let rt = infer_expr ctx recv in
      infer_field ctx sp rt f
  | EMethod (recv, m, args) -> infer_method ctx sp recv m args
  | EIf (cond, then_b, else_b) ->
      unify sp (fresh_subst ()) (infer_expr ctx cond) TBool;
      let t1 = infer_block_scoped ctx then_b in
      (match else_b with
       | None -> TUnit
       | Some b -> let t2 = infer_block_scoped ctx b in unify sp (fresh_subst ()) t1 t2; t1)
  | EMatch (scrut, arms) ->
      let st = infer_expr ctx scrut in
      let result = ref None in
      List.iter
        (fun arm ->
          with_scope ctx (fun () ->
            infer_pat ctx arm.arm_pat st;
            (match arm.arm_guard with
             | Some g -> unify sp (fresh_subst ()) (infer_expr ctx g) TBool
             | None -> ());
            let bt = infer_expr ctx arm.arm_body in
            match !result with
            | None -> result := Some bt
            | Some t -> unify sp (fresh_subst ()) t bt))
          arms;
      (match !result with Some t -> t | None -> TUnit)
  | EWhile (cond, body) ->
      unify sp (fresh_subst ()) (infer_expr ctx cond) TBool;
      let saved = ctx.in_loop in
      ctx.in_loop <- true;
      ignore (infer_block_scoped ctx body);
      ctx.in_loop <- saved;
      TUnit
  | ELoop body ->
      let saved = ctx.in_loop in
      ctx.in_loop <- true;
      ignore (infer_block_scoped ctx body);
      ctx.in_loop <- saved;
      fresh_tv ()
  | EFor (pat, iter, body) ->
      let it = infer_expr ctx iter in
      let elem = infer_iter_elem ctx sp it in
      let saved = ctx.in_loop in
      ctx.in_loop <- true;
      with_scope ctx (fun () ->
        infer_pat ctx pat elem;
        ignore (infer_block_scoped ctx body));
      ctx.in_loop <- saved;
      TUnit
  | EBreak v ->
      if not ctx.in_loop then err "E-TYPE-001" "'break' outside of a loop" sp;
      (match v with Some v -> ignore (infer_expr ctx v) | None -> ());
      fresh_tv ()
  | EContinue ->
      if not ctx.in_loop then err "E-TYPE-001" "'continue' outside of a loop" sp;
      fresh_tv ()
  | EReturn v ->
      (match v with
       | Some v ->
           let t = infer_expr ctx v in
           unify sp (fresh_subst ()) t ctx.fn_ret;
           mark_move ctx v
       | None -> unify sp (fresh_subst ()) TUnit ctx.fn_ret);
      fresh_tv ()
  | EPipe (a, b) ->
      let ta = infer_expr ctx a in
      infer_call ctx sp b [ a ]
  | ETry v ->
      let t = infer_expr ctx v in
      (match strip t with
       | TName ([ "Result" ], [ ok; err_t ]) ->
           (match strip ctx.fn_ret with
            | TName ([ "Result" ], [ _; fn_err ]) ->
                unify sp (fresh_subst ()) err_t fn_err;
                ok
            | _ -> err "E-TYPE-001" "'?' requires the function to return Result" sp)
       | _ -> err "E-TYPE-001" "'?' operator requires a Result value" sp)
  | ECast (v, t) ->
      let vt = infer_expr ctx v in
      let t = resolve_ty ctx t in
      (match strip vt, strip t with
       | TNum _, TNum _ | TNum _, TBool | TChar, TNum _ | TNum _, TChar
       | TNat, TNum _ | TNum _, TNat | TNat, TNat -> ()
       | _ ->
           err "E-TYPE-001"
             (Printf.sprintf "invalid cast from %s to %s" (string_of_ty vt) (string_of_ty t)) sp);
      t
  | EAssign (lhs, rhs) ->
      check_lvalue ctx lhs;
      let lt = infer_expr ctx lhs in
      let rt = infer_expr ctx rhs in
      unify sp (fresh_subst ()) lt rt;
      mark_move ctx rhs;
      (match lhs.e with
       | EVar v -> unmark_moved ctx v
       | _ -> ());
      TUnit
  | EAssignOp (op, lhs, rhs) ->
      check_lvalue ctx lhs;
      let lt = infer_expr ctx lhs in
      let rt = infer_expr ctx rhs in
      ignore (infer_binop ctx sp op lt rt);
      unify sp (fresh_subst ()) lt rt;
      TUnit
  | EStruct (path, fields) ->
      let name = List.hd (List.rev path) in
      (match Hashtbl.find_opt ctx.g.structs name with
       | None -> err "E-TYPE-001" (Printf.sprintf "unknown struct %s" name) sp
       | Some st ->
           let map, s = instantiate_tvars st.st_tvars in
           let self_ty = TName ([ name ], List.map snd map) in
           let seen = ref [] in
           List.iter
             (fun (fname, fexpr) ->
               if List.mem fname !seen then
                 err "E-TYPE-001" (Printf.sprintf "duplicate field '%s'" fname) sp;
               seen := fname :: !seen;
               match List.assoc_opt fname st.st_fields with
               | None -> err "E-TYPE-001" (Printf.sprintf "struct %s has no field '%s'" name fname) sp
               | Some fty ->
                   let ft = infer_expr ctx fexpr in
                   unify sp s (apply_ty s (ty_of_generic map fty)) ft;
                   mark_move ctx fexpr)
             fields;
           List.iter
             (fun (fname, _) ->
               if not (List.mem fname !seen) then
                 err "E-TYPE-001" (Printf.sprintf "missing field '%s' in %s" fname name) sp)
             st.st_fields;
           self_ty)
  | EEnum (path, args) ->
      let name = String.concat "::" path in
      (match lookup_variant ctx name with
       | None -> err "E-TYPE-001" (Printf.sprintf "unknown constructor %s" name) sp
       | Some (ename, ei, _idx, vargs) ->
           if List.length args <> List.length vargs then
             err "E-TYPE-001"
               (Printf.sprintf "constructor %s expects %d arguments, got %d"
                  name (List.length vargs) (List.length args)) sp;
           let map, s = instantiate_tvars ei.en_tvars in
           List.iter2
             (fun a t ->
               let at = infer_expr ctx a in
               unify sp s (apply_ty s (ty_of_generic map t)) at;
               mark_move ctx a)
             args vargs;
           TName ([ ename ], List.map snd map))
  | EBlock b -> infer_block ctx b
  | EComp (kind, body, pat, iter) ->
      let it = infer_expr ctx iter in
      let elem = infer_iter_elem ctx sp it in
      with_scope ctx (fun () ->
        infer_pat ctx pat elem;
        let bt = infer_expr ctx body in
        (match strip bt with
         | TNum _ | TNat -> ()
         | _ -> err "E-TYPE-001" "sum/min/max/fold body must be numeric" sp);
        bt)
  | ECompInit (CFold, body, pat, iter, init) ->
      let it = infer_expr ctx iter in
      let elem = infer_iter_elem ctx sp it in
      let init_t = infer_expr ctx init in
      with_scope ctx (fun () ->
        infer_pat ctx pat elem;
        (* accumulator 'acc' is bound inside the step expression *)
        bind_local ctx "acc"
          { b_ty = init_t; b_mut = false; b_owned = false; b_borrowed = false; b_is_nat = false };
        let bt = infer_expr ctx body in
        unify sp (fresh_subst ()) bt init_t);
      init_t
  | ECompInit (_, _, _, _, _) -> err "E-TYPE-001" "'init' is only allowed with fold" sp
  | ELam (params, body) ->
      (* lambda: |x, y| e  ->  fn(T1, T2) -> R ! E *)
      with_scope ctx (fun () ->
        let ptys =
          List.map
            (fun p ->
              let t = fresh_tv () in
              infer_pat ctx p t;
              t)
            params
        in
        let saved = ctx.effs in
        ctx.effs <- [];
        let rt = infer_expr ctx body in
        let effs = ctx.effs in
        ctx.effs <- saved;
        TFun (ptys, rt, effs))
  | ESpawn v ->
      add_eff ctx (EBase "Threads");
      add_eff ctx (EBase "Alloc");
      ignore (infer_expr ctx v);
      TName ([ "JoinHandle" ], [ fresh_tv () ])
  | EScope body ->
      ignore (infer_block_scoped ctx body);
      add_eff ctx (EBase "Threads");
      TUnit
  | EAwait v ->
      add_eff ctx (EBase "Async");
      let t = infer_expr ctx v in
      (match strip t with
       | TFun ([], ret, effs) -> add_effs ctx effs; ret
       | TName ([ "Future" ], [ ret ]) -> ret
       | t -> err "E-TYPE-001" (Printf.sprintf "'await' requires an async value, got %s" (string_of_ty t)) sp)
  | EComptime v ->
      let saved_effs = ctx.effs in
      ctx.effs <- [];
      let t = infer_expr ctx v in
      let used = ctx.effs in
      ctx.effs <- saved_effs;
      if used <> [] then
        err "E-EFFECT-001"
          (Printf.sprintf "comptime expression must be pure, but performs %s"
             (string_of_effs used)) sp;
      t
  | EUnsafe body ->
      ignore (infer_block_scoped ctx body);
      TUnit
  | EHandleEff (scrut, arms) ->
      let saved = ctx.effs in
      ctx.effs <- [];
      let st = infer_expr ctx scrut in
      let scrut_effs = ctx.effs in
      ctx.effs <- saved;
      let handled =
        List.concat_map
          (fun arm ->
            match arm.ea_op with
            | [ "Fail" ] -> [ EFail (fresh_tv ()) ]
            | ops -> List.map (fun o -> EBase o) ops)
          arms
      in
      let covered e h =
        match e, h with
        | EBase a, EBase b -> a = b
        | EFail _, EFail _ -> true
        | EEffVar a, EEffVar b -> a = b
        | _ -> false
      in
      add_effs ctx
        (List.filter (fun e -> not (List.exists (covered e) handled)) scrut_effs);
      List.iter
        (fun arm ->
          with_scope ctx (fun () ->
            (match arm.ea_params with
             | [ op_param; resume_param ] ->
                 bind_local ctx op_param
                   { b_ty = fresh_tv (); b_mut = false; b_owned = true; b_borrowed = false; b_is_nat = false };
                 bind_local ctx resume_param
                   { b_ty = TFun ([ st ], st, []); b_mut = false; b_owned = true; b_borrowed = false; b_is_nat = false }
             | _ -> err "E-PARSE-001" "effect handler takes (op, resume)" sp);
            ignore (infer_block_scoped ctx arm.ea_body)))
        arms;
      st
  | EHandleSched (clauses, body) ->
      List.iter (fun c -> check_sched_clause ctx sp c) clauses;
      (if List.exists (fun c -> c.sc_target = SGPU) clauses then add_eff ctx (EBase "GPU"));
      infer_block_scoped ctx body
  | EStringify v ->
      ignore (infer_expr ctx v);
      TStr

and infer_binop ctx sp op ta tb : ty =
  let s = fresh_subst () in
  match op with
  | Add | Sub | Mul | Div | Mod | Pow | BitAnd | BitOr | BitXor | Shl | Shr ->
      if op = Add && strip ta = TStr then begin
        unify sp s tb TStr;
        add_eff ctx (EBase "Alloc");
        TStr
      end
      else begin
        let ta_s = strip ta and tb_s = strip tb in
        (match ta_s, tb_s with
         | TTensor _, TTensor _ ->
             add_eff ctx (EBase "Alloc");
             (match op with
              | Mul | Div | Mod -> ()   (* scalar-like ops stay elementwise *)
              | _ -> ());
             unify sp s ta tb
         | TTensor (e, _), _ | _, TTensor (e, _) ->
             (* tensor-scalar: scalar coerces to element type *)
             add_eff ctx (EBase "Alloc");
             unify sp s (match ta_s with TTensor (e2, _) -> e2 | _ -> e) tb_s;
             unify sp s (match tb_s with TTensor (e2, _) -> e2 | _ -> e) ta_s
         | _ -> unify sp s ta tb);
        if op = Pow && not (match strip ta with TNum k -> is_float_kind k | _ -> false) then
          err "E-TYPE-001" "'**' requires floating-point operands" sp;
        (match strip ta with
         | TNum _ | TNat | TVar _ -> ()
         | TTensor (t, _) -> (match strip t with TNum _ | TNat | TVar _ -> () | _ -> ())
         | _ -> err "E-TYPE-001"
                  (Printf.sprintf "operator %s requires numeric operands, got %s"
                     (binop_to_string op) (string_of_ty ta)) sp);
        ta
      end
  | Eq | Ne ->
      unify sp s ta tb;
      TBool
  | Lt | Le | Gt | Ge ->
      unify sp s ta tb;
      (match strip ta with
       | TNum _ | TNat | TChar | TVar _ -> ()
       | _ -> err "E-TYPE-001" "comparison requires ordered types" sp);
      TBool
  | And | Or ->
      unify sp s ta TBool;
      unify sp s tb TBool;
      TBool

and infer_index ctx sp (recv_ty : ty) (idxs : expr list) : ty =
  match strip recv_ty with
  | TTensor (elem, dims) ->
      if List.length idxs <> List.length dims then
        (* tile indexing: fewer indices selects a sub-tensor *)
        if List.length idxs < List.length dims then
          TTensor (elem, drop_dims (List.length idxs) dims)
        else
          err "E-SHAPE-001"
            (Printf.sprintf "tensor indexed with %d indices but has %d dimensions"
               (List.length idxs) (List.length dims))
            sp
      else elem
  | TArray (elem, _) -> elem
  | TName ([ "Vec" ], [ elem ]) -> elem
  | TName ([ "VecDeque" ], [ elem ]) -> elem
  | TName ([ "Range" ], [ t ]) -> t
  | TStr -> TChar
  | TTuple ts ->
      (match idxs with
       | [ { e = EInt (n, _); _ } ] ->
           let i = Int64.to_int n in
           if i < 0 || i >= List.length ts then err "E-SHAPE-001" "tuple index out of bounds" sp
           else List.nth ts i
       | _ -> err "E-TYPE-001" "tuple index must be an integer literal" sp)
  | t -> err "E-TYPE-001" (Printf.sprintf "type %s cannot be indexed" (string_of_ty t)) sp

and drop_dims n l =
  let rec go i = function
    | [] -> []
    | x :: xs -> if i >= n then x :: go (i + 1) xs else go (i + 1) xs
  in
  go 0 l

and infer_field ctx sp (recv_ty : ty) (f : string) : ty =
  match strip recv_ty with
  | TName ([ name ], args) when Hashtbl.mem ctx.g.structs name ->
      let st = Hashtbl.find ctx.g.structs name in
      (match List.assoc_opt f st.st_fields with
       | Some fty ->
           let map, s = instantiate_tvars st.st_tvars in
           List.iter2
             (fun (n, _) a -> match List.assoc_opt n map with
                | Some (TVar r) -> r := Link a
                | _ -> ())
             (List.map (fun n -> (n, ())) st.st_tvars) args;
           apply_ty s (ty_of_generic map fty)
       | None ->
           (* enum variant access like IoError::NotFound is not a field *)
           err "E-TYPE-001" (Printf.sprintf "struct %s has no field '%s'" name f) sp)
  | TSelf -> err "E-TYPE-001" "unresolved Self type" sp
  | t -> err "E-TYPE-001" (Printf.sprintf "type %s has no field '%s'" (string_of_ty t) f) sp

and infer_iter_elem ctx sp (it : ty) : ty =
  match strip it with
  | TName ([ "Range" ], [ t ]) -> TNum NUsize
  | TName ([ "Vec" ], [ t ]) -> t
  | TName ([ "VecDeque" ], [ t ]) -> t
  | TName ([ "HashSet" ], [ t ]) -> t
  | TName ([ "BTreeSet" ], [ t ]) -> t
  | TArray (t, _) -> t
  | TTensor (t, _) -> t
  | TStr -> TChar
  | TName ([ "TileSeq" ], []) -> TName ([ "Tile" ], [])
  | TTuple [ _a; _b ] -> TName ([ "Tile" ], [])   (* (tx, rx) handled elsewhere *)
  | t -> err "E-TYPE-001" (Printf.sprintf "type %s is not iterable" (string_of_ty t)) sp

and infer_call ctx sp (f : expr) (args : expr list) : ty =
  (* enum constructor call? *)
  let ctor_opt =
    match f.e with
    | EVar v -> (match lookup_variant ctx v with
        | Some (_, _, _, vargs) when List.length vargs = List.length args -> Some v
        | Some (_, _, _, vargs) when vargs = [] && args = [] -> Some v
        | _ -> None)
    | EPath path ->
        let name = String.concat "::" path in
        (match lookup_variant ctx name with
         | Some (_, _, _, vargs) when List.length vargs = List.length args -> Some name
         | _ -> None)
    | _ -> None
  in
  match ctor_opt with
  | Some vname ->
      (match lookup_variant ctx vname with
       | None -> err "E-TYPE-001" (Printf.sprintf "unknown constructor %s" vname) sp
       | Some (ename, ei, _idx, vargs) ->
           let map, s = instantiate_tvars ei.en_tvars in
           List.iter2
             (fun a t ->
               let at = infer_expr ctx a in
               unify sp s (apply_ty s (ty_of_generic map t)) at;
               mark_move ctx a)
             args vargs;
           TName ([ ename ], List.map snd map))
  | None ->
      let strip_tyapp e =
        match e.e with
        | ETyApp (inner, tyargs) -> (inner, tyargs)
        | _ -> (e, [])
      in
      let (fcallee, tyargs) = strip_tyapp f in
      let cname =
        match fcallee.e with
        | EVar v -> resolve_name ctx v
        | EPath path -> String.concat "::" path
        | _ -> ""
      in
      let ctor_names =
        [ "tensor::zeros"; "zeros"; "tensor::ones"; "ones"; "tensor::randn"; "randn" ]
      in
      let intrinsic_result =
        if List.mem cname ctor_names then begin
          (match args with
           | [ { e = EArray els; _ } ] ->
               let dims = List.map (dim_of_expr ctx) els in
               List.iter (fun e -> ignore (infer_expr ctx e)) els;
               let elem =
                 match tyargs with
                 | t :: _ -> resolve_ty ctx t
                 | [] -> fresh_tv ()
               in
               add_eff ctx (EBase "Alloc");
               (if cname = "tensor::randn" || cname = "randn" then add_eff ctx (EBase "Random"));
               Some (TTensor (elem, dims))
           | _ -> err "E-TYPE-001" "tensor constructor expects a dimension list [D1, D2, ...]" sp)
        end
        else if cname = "tensor::from_slice" || cname = "from_slice" then begin
          (match args with
           | [ a ] ->
               let at = infer_expr ctx a in
               let elem =
                 match tyargs with
                 | t :: _ -> resolve_ty ctx t
                 | [] ->
                     (match strip at with
                      | TArray (e, _) -> e
                      | TName ([ "Vec" ], [ e ]) -> e
                      | _ -> fresh_tv ())
               in
               add_eff ctx (EBase "Alloc");
               Some (TTensor (elem, [ DVar (Printf.sprintf "dyn%d" (fresh_id ())) ]))
           | _ -> err "E-TYPE-001" "from_slice expects one argument" sp)
        end
        else if cname = "tensor::reshape" || cname = "reshape" then begin
          (match args with
           | [ t; { e = EArray els; _ } ] ->
               let tt = infer_expr ctx t in
               let dims = List.map (dim_of_expr ctx) els in
               List.iter (fun e -> ignore (infer_expr ctx e)) els;
               add_eff ctx (EBase "Alloc");
               (match strip tt with
                | TTensor (elem, _) -> Some (TTensor (elem, dims))
                | _ -> err "E-TYPE-001" "reshape expects a tensor" sp)
           | _ -> err "E-TYPE-001" "reshape expects (tensor, [D1, ...])" sp)
        end
        else None
      in
      (match intrinsic_result with
       | Some t -> t
       | None ->
      let fty =
        match f.e with
        | EVar v when not (Hashtbl.mem ctx.locals v) && not (Hashtbl.mem ctx.g.consts v) ->
            (match lookup_fn_sig ctx v with
             | Some sg -> Some (sig_call_type ctx sp sg args f)
             | None ->
                 (match lookup_fn_sig ctx (String.concat "::" [ v ]) with
                  | Some sg -> Some (sig_call_type ctx sp sg args f)
                  | None -> None))
        | EPath path ->
            let name = resolve_name ctx (String.concat "::" path) in
            (match lookup_fn_sig ctx name with
             | Some sg -> Some (sig_call_type ctx sp sg args f)
             | None ->
                 if Hashtbl.mem ctx.g.pipelines name then begin
                   let pl = Hashtbl.find ctx.g.pipelines name in
                   if List.length args <> 1 then
                     err "E-TYPE-001" "pipeline takes exactly one argument" sp;
                   let at = infer_expr ctx (List.hd args) in
                   unify sp (fresh_subst ()) at pl.pl_in;
                   add_effs ctx pl.pl_effs;
                   Some pl.pl_out
                 end
                 else None)
        | _ -> None
      in
      match fty with
      | Some t -> t
      | None ->
          let ft = infer_expr ctx f in
          (match strip ft with
           | TFun (ps, ret, effs) ->
               if List.length ps <> List.length args then
                 err "E-TYPE-001"
                   (Printf.sprintf "wrong number of arguments: expected %d, got %d"
                      (List.length ps) (List.length args)) sp;
               List.iter2
                 (fun pt a ->
                   let at = infer_expr ctx a in
                   unify sp (fresh_subst ()) (strip pt) at;
                   (match strip pt with
                    | TOwned _ -> mark_move ctx a
                    | _ -> ()))
                 ps args;
               add_effs ctx effs;
               ret
           | t -> err "E-TYPE-001" (Printf.sprintf "%s is not callable" (string_of_ty t)) sp))

(* type a call to a signature (generic instantiation, effects, moves) *)
and sig_call_type ctx sp (sg : fn_sig) (args : expr list) (f : expr) : ty =
  let (ps, ret, effs, s, map) = instantiate_sig sg in
  if List.length ps <> List.length args then
    err "E-TYPE-001"
      (Printf.sprintf "%s expects %d arguments, got %d"
         sg.sg_name (List.length ps) (List.length args)) sp;
  List.iter2
    (fun (pt, (prm : param)) a ->
      let at = infer_expr ctx a in
      unify sp s pt at;
      match prm.pown with
      | Some OOwned | Some OMut ->
          (match prm.pown with
           | Some OOwned -> mark_move ctx a
           | _ -> ());
          if prm.pown = Some OMut then begin
            add_eff ctx (EBase "Mut");
            (match a.e with
             | EVar _ | EIndex _ | EField _ -> check_lvalue ctx a
             | _ -> ())
          end
      | Some OBorrow -> ()
      | None ->
          (* implicit borrow: read-only, no move; but mutating methods flagged via TMut *)
          (match strip pt with
           | TMut _ ->
               add_eff ctx (EBase "Mut");
               check_lvalue ctx a
           | _ -> ()))
    (List.combine ps sg.sg_params) args;
  (* explicit generic arguments supplied via turbofish *)
  (match f.e with
   | ETyApp (_, tyargs) when sg.sg_tvars <> [] ->
       let names = sg.sg_tvars in
       let pairs = List.combine names tyargs in
       List.iter
         (fun (n, ta) ->
           let t = resolve_ty ctx ta in
           match List.assoc_opt n map with
           | Some (TVar r) -> r := Link t
           | _ -> ())
         pairs
   | _ -> ());
  add_effs ctx effs;
  (* special polymorphic bottom types *)
  (match sg.sg_name with
   | "panic" | "unreachable" | "todo" | "fail" -> fresh_tv ()
   | _ ->
       if sg.sg_async then TFun ([], apply_ty s ret, effs) else apply_ty s ret)

and infer_method ctx sp (recv : expr) (m : string) (args : expr list) : ty =
  let rt = infer_expr ctx recv in
  let rstripped = strip rt in
  (* user impls first *)
  let user_impl_method =
    List.fold_left
      (fun acc (im : impl_info) ->
        match acc with
        | Some _ -> acc
        | None ->
            if strip im.im_ty = rstripped || (match rstripped, im.im_ty with
                | TName (a, _), TName (b, _) when a = b -> true
                | _ -> false)
            then
              match List.find_opt (fun (n, _, _) -> n = m) im.im_methods with
              | Some (_, d, body) -> Some (d, body, im)
              | None -> None
            else None)
      None ctx.g.impls
  in
  let subst_self t self_ty =
    let rec go t =
      match t with
      | TSelf -> self_ty
      | TName (p, args) -> TName (p, List.map go args)
      | TTensor (t, d) -> TTensor (go t, d)
      | TArray (t, e) -> TArray (go t, e)
      | TTuple ts -> TTuple (List.map go ts)
      | TFun (a, r, e) -> TFun (List.map go a, go r, e)
      | TBorrow t -> TBorrow (go t)
      | TOwned t -> TOwned (go t)
      | TMut t -> TMut (go t)
      | t -> t
    in
    go t
  in
  match user_impl_method with
  | Some (d, _body, im) ->
      let map, s = instantiate_tvars d.ftvars in
      let params = List.tl d.fparams in
      if List.length params <> List.length args then
        err "E-TYPE-001"
          (Printf.sprintf "method %s expects %d arguments, got %d"
             m (List.length params) (List.length args)) sp;
      List.iter2
        (fun (prm : param) a ->
          let at = infer_expr ctx a in
          unify sp s (apply_ty s (ty_of_generic map (subst_self prm.pty rstripped))) at;
          if prm.pown = Some OOwned then mark_move ctx a)
        params args;
      add_effs ctx d.feffs;
      apply_ty s (ty_of_generic map (subst_self d.fret rstripped))
  | None ->
      (* builtin methods *)
      let tname =
        match rstripped with
        | TName (p, _) -> List.hd (List.rev p)
        | TStr -> "String"
        | TTensor _ -> "Tensor"
        | _ -> ""
      in
      (match Hashtbl.find_opt builtin_methods (tname, m) with
       | None ->
           (* trait method requirement *)
           err "E-TYPE-001"
             (Printf.sprintf "no method '%s' for type %s" m (string_of_ty rt)) sp
       | Some sg ->
           let (ps, ret, effs, s, map) = instantiate_sig sg in
           (match ps with
            | self_ty :: _ -> (try unify sp s self_ty rt with _ -> ())
            | [] -> ());
           let ps = List.tl ps in
           if List.length ps <> List.length args then
             err "E-TYPE-001"
               (Printf.sprintf "method %s expects %d arguments, got %d"
                  m (List.length ps) (List.length args)) sp;
           List.iter2
             (fun pt a ->
               let at = infer_expr ctx a in
               unify sp s pt at)
             ps args;
           (* mutating self? *)
           (match sg.sg_params with
            | ({ pown = Some OMut; _ } : param) :: _ ->
                check_lvalue_recv ctx recv sp
            | _ -> ());
           add_effs ctx effs;
           (match strip rt with
            | TTensor _ when tname = "Tensor" -> apply_ty s ret
            | _ -> apply_ty s ret))

(* ------------------------------------------------------------------ *)
(* Statements and blocks                                              *)
(* ------------------------------------------------------------------ *)

and infer_stmt ctx (s : stmt) : unit =
  match s with
  | SLet (pat, is_mut, ty_ann, init) ->
      let it = infer_expr ctx init in
      let t =
        match ty_ann with
        | Some ty ->
            let ty = resolve_ty ctx ty in
            unify init.span (fresh_subst ()) ty it;
            ty
        | None -> it
      in
      (* fresh binding takes ownership of the initializer *)
      mark_move ctx init;
      infer_pat ctx pat t;
      (* let bindings are immutable unless declared 'mut' *)
      let rec set_mut p =
        match p.p with
        | PVar v ->
            (match Hashtbl.find_opt ctx.locals v with
             | Some b -> Hashtbl.replace ctx.locals v { b with b_mut = is_mut }
             | None -> ())
        | PTuple ps | PArray ps -> List.iter set_mut ps
        | PStruct (_, fields) -> List.iter (fun (_, p) -> set_mut p) fields
        | PCtor (_, args) -> List.iter set_mut args
        | POr (a, b) -> set_mut a; set_mut b
        | _ -> ()
      in
      set_mut pat
  | SExpr e -> ignore (infer_expr ctx e)

and infer_block ctx (b : block) : ty =
  let rec go = function
    | [] -> TUnit
    | [ s ] ->
        (match s with
         | SExpr e -> infer_expr ctx e
         | SLet _ -> infer_stmt ctx s; TUnit)
    | s :: rest -> infer_stmt ctx s; go rest
  in
  go b

and infer_block_scoped ctx (b : block) : ty =
  let keys_before = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.locals [] in
  let moved_before = Hashtbl.fold (fun k _ acc -> k :: acc) ctx.moved [] in
  let r = infer_block ctx b in
  List.iter
    (fun k -> if not (List.mem k keys_before) then Hashtbl.remove ctx.locals k)
    (Hashtbl.fold (fun k _ acc -> k :: acc) ctx.locals []);
  List.iter
    (fun k -> if not (List.mem k moved_before) then Hashtbl.remove ctx.moved k)
    (Hashtbl.fold (fun k _ acc -> k :: acc) ctx.moved []);
  r

(* ------------------------------------------------------------------ *)
(* Schedule clause validation                                         *)
(* ------------------------------------------------------------------ *)

and check_sched_clause ctx sp (c : sched_clause) : unit =
  let valid_fields =
    [ "tile"; "vectorize"; "parallelize"; "order"; "boundary"; "shared"; "target" ]
  in
  let valid_order = [ "row_major"; "column_major"; "hilbert"; "morton" ] in
  let valid_boundary = [ "clamp"; "zero_pad"; "wrap"; "reflect" ] in
  let valid_parallel = [ "threads"; "auto"; "none" ] in
  List.iter
    (fun (fname, v) ->
      if not (List.mem fname valid_fields) then
        err "E-SCHED-001" (Printf.sprintf "unknown schedule field '%s'" fname) sp;
      match fname, v with
      | "tile", SVTuple ns ->
          List.iter
            (function
              | SVInt n when n > 0 -> ()
              | _ -> err "E-SCHED-001" "tile sizes must be positive integers" sp)
            ns
      | "tile", SVInt n when n > 0 -> ()
      | "tile", _ -> err "E-SCHED-001" "tile expects (N, M, ...) or N" sp
      | "vectorize", SVInt n when n > 0 -> ()
      | "vectorize", _ -> err "E-SCHED-001" "vectorize expects a positive integer" sp
      | "order", SVIdent o when List.mem o valid_order -> ()
      | "order", _ -> err "E-SCHED-001" "invalid iteration order" sp
      | "boundary", SVIdent b when List.mem b valid_boundary -> ()
      | "boundary", _ -> err "E-SCHED-001" "invalid boundary policy" sp
      | "parallelize", SVIdent p when List.mem p valid_parallel -> ()
      | "parallelize", _ -> err "E-SCHED-001" "invalid parallelize policy" sp
      | "shared", SVBool _ -> ()
      | "shared", _ -> err "E-SCHED-001" "shared expects true/false" sp
      | "target", SVIdent _ -> ()
      | "target", _ -> err "E-SCHED-001" "target expects an identifier" sp
      | _ -> ())
    c.sc_fields;
  (* GPU schedules require a boundary policy *)
  let is_gpu =
    c.sc_target = SGPU
    || (match c.sc_target with SIdent "cuda" | SIdent "vulkan" | SIdent "metal" -> true | _ -> false)
  in
  if is_gpu && not (List.mem_assoc "boundary" c.sc_fields) then
    err "E-SCHED-001" "GPU schedules require a 'boundary' policy" sp
