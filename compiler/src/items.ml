(* items.ml — declaration collection and whole-program checking *)

open Ast
open Typecheck

let err code msg sp = Span.fail code msg sp

(* pending declarations whose checking needs the whole symbol table *)
type pending =
  | PImpl of impl_info
  | PPipeline of string * (ty * ty) option * string list * span
  | PSchedule of string * sched_clause list * span

let pending : pending list ref = ref []

let add_attr_fn g name attrs =
  if attrs <> [] then Hashtbl.replace g.attrs name attrs;
  List.iter
    (fun a ->
      match a.aname with
      | "test" ->
          let should_panic =
            List.exists (fun b -> b.aname = "should_panic") attrs
          in
          Hashtbl.replace g.tests name should_panic
      | "bench" -> Hashtbl.replace g.benches name ()
      | _ -> ())
    attrs

(* ------------------------------------------------------------------ *)
(* Collection                                                         *)
(* ------------------------------------------------------------------ *)

let register_fn g key (d : fn_decl) (kind : fnkind) (body : block option) sp =
  let sg = {
    sg_name = key;
    sg_tvars = d.ftvars;
    sg_params = d.fparams;
    sg_ret = d.fret;
    sg_effs = d.feffs;
    sg_bounds = d.fbounds;
    sg_kind = kind;
    sg_async = d.fasync;
    sg_span = sp;
    sg_inferred = [];
    sg_checked = false;
  } in
  Hashtbl.replace g.fns key sg;
  match body with
  | Some b -> Hashtbl.replace Check.bodies key (kind, d, b)
  | None -> ()

let collect_items g ~(prefix : string) (items : item list) : unit =
  let qname n = if prefix = "" then n else prefix ^ "::" ^ n in
  List.iter
    (fun (it : item) ->
      match it.it with
      | DeclFn (kind, d, body) ->
          let key = qname d.fname in
          register_fn g key d kind (Some body) it.ispan;
          add_attr_fn g key it.iattrs
      | DeclStruct (name, tvars, fields) ->
          let st = { st_name = qname name; st_tvars = tvars;
                     st_fields = List.map (fun f -> (f.fd_name, f.fd_ty)) fields;
                     st_span = it.ispan } in
          Hashtbl.replace g.structs (qname name) st;
          if prefix <> "" && not (Hashtbl.mem g.structs name) then
            Hashtbl.replace g.structs name st
      | DeclEnum (name, tvars, variants) ->
          let ei = { en_name = qname name; en_tvars = tvars;
                     en_variants = List.map (fun v -> (v.vd_name, v.vd_args)) variants;
                     en_span = it.ispan } in
          Hashtbl.replace g.enums (qname name) ei;
          if prefix <> "" && not (Hashtbl.mem g.enums name) then
            Hashtbl.replace g.enums name ei;
          List.iter
            (fun v ->
              Hashtbl.replace g.variants v.vd_name (qname name, ei);
              Hashtbl.replace g.variants (qname v.vd_name) (qname name, ei))
            variants
      | DeclTrait (name, tvars, items) ->
          let methods = List.filter_map (function TIMethod d -> Some d | _ -> None) items in
          let types = List.filter_map (function TIType t -> Some t | _ -> None) items in
          Hashtbl.replace g.traits (qname name)
            { tr_name = qname name; tr_tvars = tvars; tr_methods = methods; tr_types = types }
      | DeclImpl (trait, ty, items) ->
          let methods =
            List.filter_map
              (function IIMethod (_, d, body) -> Some (d.fname, d, body) | _ -> None)
              items
          in
          let types =
            List.filter_map (function IIType (n, t) -> Some (n, t) | _ -> None) items
          in
          let im = { im_trait = trait; im_ty = ty; im_methods = methods;
                     im_types = types; im_span = it.ispan } in
          g.impls <- im :: g.impls;
          pending := PImpl im :: !pending;
          (* register methods as callable functions: Type::method / Trait::Type::method *)
          let ty_name =
            match ty with
            | TName (p, _) -> List.hd (List.rev p)
            | TStr -> "String"
            | _ -> "Self"
          in
          List.iter
            (fun (mname, d, body) ->
              register_fn g (ty_name ^ "::" ^ mname) d FKFn (Some body) it.ispan;
              (match trait with
               | Some tpath ->
                   let tname = String.concat "::" tpath in
                   register_fn g (tname ^ "::" ^ ty_name ^ "::" ^ mname) d FKFn (Some body) it.ispan
               | None -> ()))
            methods
      | DeclEffect (name, ops) ->
          Hashtbl.replace g.effects name { ef_name = name; ef_ops = ops }
      | DeclPipeline (name, ty_pair, steps) ->
          pending := PPipeline (qname name, ty_pair, steps, it.ispan) :: !pending
      | DeclSchedule (name, clauses) ->
          List.iter (fun c -> Check.check_sched_clause (create_lctx g) it.ispan c) clauses;
          pending := PSchedule (name, clauses, it.ispan) :: !pending
      | DeclTile (name, dims) ->
          List.iter
            (fun d -> if d <= 0 then err "E-SCHED-001" "tile sizes must be positive" it.ispan)
            dims;
          Hashtbl.replace g.tiles name dims
      | DeclImport (src, spec) ->
          (match src, spec with
           | ImpPath path, Some (ImpAs name) ->
               Hashtbl.replace Check.import_map name (String.concat "::" path)
           | ImpPath path, Some (ImpSelect items) ->
               if items = [] then
                 Hashtbl.replace Check.import_map
                   (List.hd (List.rev path)) (String.concat "::" path)
               else
                 List.iter
                   (fun n ->
                     Hashtbl.replace Check.import_map n
                       (String.concat "::" (path @ [ n ])))
                   items
           | ImpPath path, None ->
               Hashtbl.replace Check.import_map
                 (List.hd (List.rev path)) (String.concat "::" path)
           | ImpFile _, _ -> ()  (* modules are resolved by the driver *))
      | DeclMacro (name, params, body) ->
          Hashtbl.replace g.macros name (params, body)
      | DeclConst (name, ty, e) ->
          Hashtbl.replace g.consts (qname name)
            ((match ty with Some t -> t | None -> fresh_tv ()), e)
      | DeclTypeAlias (name, tvars, ty) ->
          Hashtbl.replace g.aliases (qname name) (tvars, ty))
    items

(* ------------------------------------------------------------------ *)
(* Body checking                                                      *)
(* ------------------------------------------------------------------ *)

let bind_params ctx (d : fn_decl) : unit =
  List.iter
    (fun (prm : param) ->
      let t = resolve_ty ctx prm.pty in
      let is_nat = (match strip t with TNat -> true | _ -> false) in
      let bind_var v =
        Hashtbl.replace ctx.locals v
          { b_ty = t;
            b_mut = (prm.pown = Some OMut);
            b_owned = (prm.pown = Some OOwned);
            b_borrowed = (prm.pown = Some OBorrow || prm.pown = Some OMut);
            b_is_nat = is_nat };
        if is_nat then Hashtbl.replace ctx.natvars v ()
      in
      match prm.pname.p with
      | PVar v -> bind_var v
      | _ ->
          (* destructuring patterns in parameters *)
          ignore (Check.infer_pat ctx prm.pname t))
    d.fparams

let check_fn_body g (key : string) ((kind, d, body) : fnkind * fn_decl * block) : unit =
  let ctx = create_lctx g in
  (match String.rindex_opt key ':' with
   | Some i -> ctx.cur_mod <- String.sub key 0 (i - 1)
   | None -> ctx.cur_mod <- "");
  ctx.in_kernel <- (kind = FKKernel);
  (* impl methods: derive the Self type from the qualified key *)
  (let parts =
     List.filter (fun s -> s <> "") (String.split_on_char ':' key)
   in
   match parts with
   | [ ty_name; _m ] -> ctx.self_ty <- Some (TName ([ ty_name ], []))
   | [ _trait; ty_name; _m ] -> ctx.self_ty <- Some (TName ([ ty_name ], []))
   | _ -> ());
  ctx.fn_ret <- resolve_ty ctx d.fret;
  bind_params ctx d;
  (* kernel: implicit output tensor and elementwise index binding *)
  let body =
    if kind = FKKernel then begin
      Hashtbl.replace ctx.locals "out"
        { b_ty = ctx.fn_ret; b_mut = true; b_owned = false; b_borrowed = false; b_is_nat = false };
      match body with
      | SExpr ({ e = EAssign ({ e = EIndex ({ e = EVar "out" }, idxs); _ }, rhs); _ } as st) :: rest
        when idxs <> []
             && List.for_all (fun i -> match i.e with EVar _ -> true | _ -> false) idxs
             && List.length idxs
                = (match strip ctx.fn_ret with TTensor (_, dims) -> List.length dims | _ -> -1) ->
          (* bind the index variables as Nat iteration variables *)
          List.iter
            (fun i -> match i.e with
               | EVar v ->
                   Hashtbl.replace ctx.locals v
                     { b_ty = TNum NUsize; b_mut = false; b_owned = false;
                       b_borrowed = false; b_is_nat = true };
                   Hashtbl.replace ctx.natvars v ()
               | _ -> ())
            idxs;
          ignore (Check.infer_expr ctx rhs);
          ignore st;
          rest
      | _ -> body
    end
    else body
  in
  ignore (Check.infer_block ctx body);
  (* effect verification *)
  let inferred = ctx.effs in
  let sg = Hashtbl.find g.fns key in
  sg.sg_inferred <- inferred;
  sg.sg_checked <- true;
  if kind = FKKernel then begin
    let non_pure =
      List.filter (function EBase "Alloc" -> false | _ -> true) inferred
    in
    if non_pure <> [] then
      err "E-EFFECT-001"
        (Printf.sprintf
           "kernel %s must be pure, but performs %s (kernels may only allocate)"
           key (string_of_effs non_pure))
        sg.sg_span
  end
  else if not (eff_covers (fresh_subst ()) sg.sg_effs inferred) then begin
    let missing =
      List.filter (fun e -> not (List.mem e sg.sg_effs)) inferred
    in
    err "E-EFFECT-001"
      (Printf.sprintf
         "%s performs %s but declares ! %s — add the missing effects"
         key (string_of_effs missing) (string_of_effs sg.sg_effs))
      sg.sg_span
  end

(* ------------------------------------------------------------------ *)
(* Pending checks: impls, pipelines, schedules                        *)
(* ------------------------------------------------------------------ *)

let ty_head_name (t : ty) : string =
  match strip t with
  | TName (p, _) -> List.hd (List.rev p)
  | TStr -> "String"
  | TUnit -> "()"
  | TBool -> "bool"
  | TChar -> "char"
  | _ -> "?"

let rec check_impl g (im : impl_info) : unit =
  let ctx = create_lctx g in
  ctx.self_ty <- Some im.im_ty;
  let ty_name = ty_head_name im.im_ty in
  match im.im_trait with
  | None -> ()
  | Some tpath ->
      let tname = String.concat "::" tpath in
      (match Hashtbl.find_opt g.traits tname with
       | None ->
           (match Hashtbl.find_opt g.traits (List.hd (List.rev tpath)) with
            | None -> err "E-TYPE-001" (Printf.sprintf "unknown trait %s" tname) im.im_span
            | Some tr -> check_impl_trait g ctx im tr ty_name)
       | Some tr -> check_impl_trait g ctx im tr ty_name)

and check_impl_trait g ctx (im : impl_info) (tr : trait_info) ty_name : unit =
  (* every trait method must be implemented with a compatible signature *)
  List.iter
    (fun (d : fn_decl) ->
      match List.find_opt (fun (n, _, _) -> n = d.fname) im.im_methods with
      | None ->
          err "E-TYPE-001"
            (Printf.sprintf "impl of trait %s for %s is missing method '%s'"
               tr.tr_name ty_name d.fname)
            im.im_span
      | Some (_, impl_d, _) ->
          (* unify parameter and return types with Self = the impl type *)
          let subst_self t =
            let rec go t =
              match t with
              | TSelf -> im.im_ty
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
          let s = fresh_subst () in
          let tp = List.map (fun (pr : param) -> subst_self pr.pty) d.fparams in
          let ip = List.map (fun (pr : param) -> pr.pty) impl_d.fparams in
          if List.length tp <> List.length ip then
            err "E-TYPE-001"
              (Printf.sprintf "method %s: expected %d parameters, got %d"
                 d.fname (List.length tp) (List.length ip))
              im.im_span;
          List.iter2
            (fun a b -> unify im.im_span s a (subst_self b))
            tp ip;
          unify im.im_span s (subst_self d.fret) impl_d.fret)
    tr.tr_methods;
  (* associated types *)
  List.iter
    (fun tn ->
      if not (List.mem_assoc tn im.im_types) then
        err "E-TYPE-001"
          (Printf.sprintf "impl of trait %s for %s is missing type '%s'"
             tr.tr_name ty_name tn)
          im.im_span)
    tr.tr_types

let check_pipeline g name ty_pair steps sp =
  if steps = [] then err "E-TYPE-001" "pipeline cannot be empty" sp;
  let step_sig n =
    match Hashtbl.find_opt g.fns n with
    | Some sg -> sg
    | None ->
        (match List.assoc_opt n !builtin_sigs with
         | Some sg -> sg
         | None -> err "E-TYPE-001" (Printf.sprintf "pipeline step '%s' is not a function" n) sp)
  in
  let sgs = List.map step_sig steps in
  List.iter
    (fun sg ->
      if List.length sg.sg_params <> 1 then
        err "E-TYPE-001"
          (Printf.sprintf "pipeline step '%s' must take exactly one argument" sg.sg_name)
          sp)
    sgs;
  (* compose types: out_i must unify with in_{i+1} (each step instantiated once) *)
  let s = fresh_subst () in
  let insts = List.map Check.instantiate_sig sgs in
  let rec chain = function
    | [] -> assert false
    | [ (_, ret, _, _, _) ] -> ret
    | (_, ret, _, _, _) :: ((next_in, _, _, _, _) :: _ as rest) ->
        unify sp s ret (List.hd next_in);
        chain rest
  in
  let out_ty = chain insts in
  let first_in =
    match insts with (ps, _, _, _, _) :: _ -> List.hd ps | [] -> assert false
  in
  (match ty_pair with
   | Some (a, b) ->
       let ctx = create_lctx g in
       let a = resolve_ty ctx a and b = resolve_ty ctx b in
       unify sp s a first_in;
       unify sp s b out_ty
   | None -> ());
  let effs = List.concat_map (fun sg -> sg.sg_effs) sgs in
  let effs = List.sort_uniq compare effs in
  Hashtbl.replace g.pipelines name
    { pl_name = name; pl_in = first_in; pl_out = out_ty;
      pl_steps = steps; pl_effs = effs }

let check_schedule g name clauses sp =
  let find_kernel () =
    if Hashtbl.mem g.fns name then true
    else
      Hashtbl.fold
        (fun k _ acc -> acc || (let suffix = "::" ^ name in
           let kl = String.length k and sl = String.length suffix in
           kl >= sl && String.sub k (kl - sl) sl = suffix))
        g.fns false
  in
  if not (find_kernel ()) then
    err "E-SCHED-001" (Printf.sprintf "schedule target '%s' is not a kernel" name) sp;
  List.iter (fun c -> Check.check_sched_clause (create_lctx g) sp c) clauses

(* ------------------------------------------------------------------ *)
(* Entry point                                                        *)
(* ------------------------------------------------------------------ *)

let check_program (g : globals) (modules : (string * item list) list) : unit =
  init_builtins ();
  init_methods ();
  (* built-in enums *)
  let mk_enum name tvars variants =
    let ei = { en_name = name; en_tvars = tvars;
               en_variants = variants; en_span = Span.dummy } in
    Hashtbl.replace g.enums name ei;
    List.iter (fun (vn, _) -> Hashtbl.replace g.variants vn (name, ei)) variants;
    ei
  in
  if not (Hashtbl.mem g.enums "Option") then begin
    ignore (mk_enum "Option" [ "T" ] [ ("Some", [ TName (["T"], []) ]); ("None", []) ]);
    ignore (mk_enum "Result" [ "T"; "E" ]
              [ ("Ok", [ TName (["T"], []) ]); ("Err", [ TName (["E"], []) ]) ])
  end;
  List.iter (fun (prefix, items) -> collect_items g ~prefix items) modules;
  (* check function bodies *)
  let keys = Hashtbl.fold (fun k _ acc -> k :: acc) Check.bodies [] in
  List.iter
    (fun k ->
      let b = Hashtbl.find Check.bodies k in
      check_fn_body g k b)
    keys;
  (* impls, pipelines, schedules *)
  List.iter
    (fun p ->
      match p with
      | PImpl im -> check_impl g im
      | PPipeline (n, ty_pair, steps, sp) -> check_pipeline g n ty_pair steps sp
      | PSchedule (n, clauses, sp) -> check_schedule g n clauses sp)
    (List.rev !pending);
  pending := [];
  default_litvars ()
