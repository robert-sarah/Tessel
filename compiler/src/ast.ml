(* ast.ml — Abstract syntax tree of the Tessel language *)

type span = Span.t

(* ------------------------------------------------------------------ *)
(* Numbers                                                             *)
(* ------------------------------------------------------------------ *)

type numkind =
  | NI8 | NI16 | NI32 | NI64
  | NU8 | NU16 | NU32 | NU64 | NUsize
  | NF16 | NF32 | NF64

let numkind_to_string = function
  | NI8 -> "i8" | NI16 -> "i16" | NI32 -> "i32" | NI64 -> "i64"
  | NU8 -> "u8" | NU16 -> "u16" | NU32 -> "u32" | NU64 -> "u64" | NUsize -> "usize"
  | NF16 -> "f16" | NF32 -> "f32" | NF64 -> "f64"

let numkind_of_string s =
  match s with
  | "i8" -> Some NI8 | "i16" -> Some NI16 | "i32" -> Some NI32 | "i64" -> Some NI64
  | "u8" -> Some NU8 | "u16" -> Some NU16 | "u32" -> Some NU32 | "u64" -> Some NU64
  | "usize" -> Some NUsize
  | "f16" -> Some NF16 | "f32" -> Some NF32 | "f64" -> Some NF64
  | _ -> None

let is_float_kind = function NF16 | NF32 | NF64 -> true | _ -> false
let is_int_kind k = not (is_float_kind k)
let is_signed = function NI8 | NI16 | NI32 | NI64 -> true | _ -> false

(* ------------------------------------------------------------------ *)
(* Effects                                                             *)
(* ------------------------------------------------------------------ *)

type eff =
  | EBase of string            (* IO, Alloc, Net, FS, Threads, GPU, Async, Random,
                                  Panic, Timeout, Mut, ...  or user-defined *)
  | EFail of ty                (* Fail<E> *)
  | EEffVar of string          (* effect-row variable (generic), e.g. E *)

and tdim =
  | DImm of int
  | DVar of string             (* Nat parameter, e.g. H, W *)
and ty =
  | TUnit
  | TBool
  | TChar
  | TStr
  | TNum of numkind
  | TNat
  | TSelf
  | TName of string list * ty list        (* Vec<i32>, std::io::File, Point *)
  | TTensor of ty * tdim list             (* Tensor<T, [D1, D2, ...]> *)
  | TArray of ty * expr                   (* [T; N] *)
  | TTuple of ty list
  | TFun of ty list * ty * eff list       (* fn(A, B) -> C ! {E...} *)
  | TBorrow of ty
  | TOwned of ty
  | TMut of ty
  | TVar of tv ref

and tv =
  | Unbound of int
  | Link of ty

(* ------------------------------------------------------------------ *)
(* Expressions                                                         *)
(* ------------------------------------------------------------------ *)

and binop =
  | Add | Sub | Mul | Div | Mod | Pow
  | Eq | Ne | Lt | Le | Gt | Ge
  | And | Or
  | BitAnd | BitOr | BitXor | Shl | Shr

and unop = Neg | Not | BitNot | RefOp

and comp_kind = CSum | CMin | CMax | CFold

and sched_value =
  | SVInt of int
  | SVBool of bool
  | SVIdent of string
  | SVTuple of sched_value list

and sched_target =
  | SCPU | SGPU | SIdent of string

and sched_clause = {
  sc_step : string option;       (* pipeline step name, if any *)
  sc_target : sched_target;
  sc_fields : (string * sched_value) list;
}

and eff_arm = {
  ea_op : string list;           (* Op name path, e.g. Fail or IO *)
  ea_params : string list;       (* fn(op, resume) parameter names *)
  ea_body : block;
}

and arm = {
  arm_pat : pat;
  arm_guard : expr option;
  arm_body : expr;
}

and stmt =
  | SLet of pat * bool * ty option * expr   (* let [mut] p [: ty] = e *)
  | SExpr of expr

and block = stmt list

and expr = { e : expr_; mutable t : ty option; span : span }

and expr_ =
  | EInt of int64 * numkind option
  | EFloat of float * numkind option
  | EBool of bool
  | EChar of int
  | EStr of string list * expr list      (* literal parts and interpolation holes *)
  | EUnit
  | EArray of expr list
  | ETuple of expr list
  | EVar of string
  | EPath of string list                 (* std::io::print (as callee) *)
  | EBinop of binop * expr * expr
  | EUnop of unop * expr
  | ERange of expr * expr               (* a..b *)
  | ERepeat of expr * expr              (* [e; n] *)
  | ETyApp of expr * ty list            (* f::<T>(x) turbofish *)
  | EAssignOp of binop * expr * expr    (* compound assignment *)
  | ECall of expr * expr list
  | EIndex of expr * expr list
  | EField of expr * string
  | EMethod of expr * string * expr list
  | EIf of expr * block * block option
  | EMatch of expr * arm list
  | EWhile of expr * block
  | ELoop of block
  | EFor of pat * expr * block
  | EBreak of expr option
  | EContinue
  | EReturn of expr option
  | EPipe of expr * expr                 (* a |> b  ==  b(a) *)
  | ETry of expr                         (* e? *)
  | ECast of expr * ty
  | EAssign of expr * expr
  | EStruct of string list * (string * expr) list
  | EEnum of string list * expr list     (* Some(x), Circle(r), IoError::NotFound *)
  | EBlock of block
  | EComp of comp_kind * expr * pat * expr       (* sum(e for p in it) *)
  | ECompInit of comp_kind * expr * pat * expr * expr (* fold(e for p in it) init e0 *)
  | ESpawn of expr
  | ELam of pat list * expr               (* |x, y| expr  /  || expr *)
  | EScope of block                     (* scope { spawn ... } structured concurrency *)
  | EAwait of expr
  | EComptime of expr
  | EUnsafe of block
  | EHandleEff of expr * eff_arm list
  | EHandleSched of sched_clause list * block
  | EStringify of expr

(* ------------------------------------------------------------------ *)
(* Patterns                                                            *)
(* ------------------------------------------------------------------ *)

and pat = { p : pat_; span : span }

and pat_ =
  | PWild
  | PVar of string
  | PInt of int64
  | PFloat of float
  | PBool of bool
  | PChar of int
  | PStr of string
  | PUnit
  | PTuple of pat list
  | PArray of pat list
  | PStruct of string list * (string * pat) list
  | PCtor of string list * pat list      (* Some(x), Circle(r), IoError::NotFound *)
  | PRange of expr * expr                (* 1..10 *)
  | POr of pat * pat

(* ------------------------------------------------------------------ *)
(* Declarations                                                        *)
(* ------------------------------------------------------------------ *)

and own = OBorrow | OOwned | OMut

and param = {
  pname : pat;
  pty : ty;
  pown : own option;
}

and tvar_bound = {
  bname : string;                (* type variable name *)
  btraits : string list;         (* trait bounds: T : Hash + Eq *)
}

and fn_decl = {
  fname : string;
  ftvars : string list;          (* generic parameters *)
  fparams : param list;
  fret : ty;
  feffs : eff list;
  fbounds : tvar_bound list;
  fasync : bool;
}

and fnkind = FKFn | FKKernel

and field_decl = { fd_name : string; fd_ty : ty }

and variant_decl = { vd_name : string; vd_args : ty list }

and trait_item =
  | TIType of string
  | TIMethod of fn_decl

and impl_item =
  | IIType of string * ty
  | IIMethod of bool (* is it overriding a trait method *) * fn_decl * block

and eff_sig = { es_name : string; es_params : ty list; es_ret : ty }

and attr = { aname : string; aargs : expr list }

and import_src =
  | ImpFile of string            (* "./blur.tes" *)
  | ImpPath of string list       (* std::io / my_pkg::filter *)

and import_spec =
  | ImpAs of string              (* as name *)
  | ImpSelect of string list     (* ::{a, b} ; empty list = ::* *)

and item = {
  it : item_;
  ivis : bool;                   (* pub *)
  iattrs : attr list;
  ispan : span;
}

and item_ =
  | DeclFn of fnkind * fn_decl * block
  | DeclStruct of string * string list * field_decl list
  | DeclEnum of string * string list * variant_decl list
  | DeclTrait of string * string list * trait_item list
  | DeclImpl of string list option * ty * impl_item list
      (* impl [Trait] for Type { ... } — None = inherent impl *)
  | DeclEffect of string * eff_sig list
  | DeclPipeline of string * (ty * ty) option * string list
  | DeclSchedule of string * sched_clause list
  | DeclTile of string * int list
  | DeclImport of import_src * import_spec option
  | DeclMacro of string * string list * block
  | DeclConst of string * ty option * expr
  | DeclTypeAlias of string * string list * ty

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let fresh_tv =
  let c = ref 0 in
  fun () -> incr c; TVar (ref (Unbound !c))

let rec ty_equal a b =
  match a, b with
  | TUnit, TUnit | TBool, TBool | TChar, TChar | TStr, TStr | TNat, TNat | TSelf, TSelf -> true
  | TNum x, TNum y -> x = y
  | TName (p1, a1), TName (p2, a2) ->
      p1 = p2 && List.length a1 = List.length a2 && List.for_all2 ty_equal a1 a2
  | TTensor (t1, d1), TTensor (t2, d2) ->
      ty_equal t1 t2 && List.length d1 = List.length d2
      && List.for_all2 dim_equal d1 d2
  | TArray (t1, _), TArray (t2, _) -> ty_equal t1 t2
  | TTuple a1, TTuple a2 ->
      List.length a1 = List.length a2 && List.for_all2 ty_equal a1 a2
  | TFun (a1, r1, e1), TFun (a2, r2, e2) ->
      List.length a1 = List.length a2 && List.for_all2 ty_equal a1 a2
      && ty_equal r1 r2 && e1 = e2
  | TBorrow t1, TBorrow t2 | TOwned t1, TOwned t2 | TMut t1, TMut t2 -> ty_equal t1 t2
  | TVar { contents = Link t1 }, t2 -> ty_equal t1 t2
  | t1, TVar { contents = Link t2 } -> ty_equal t1 t2
  | TVar r1, TVar r2 -> r1 == r2
  | _ -> false

and dim_equal a b =
  match a, b with
  | DImm x, DImm y -> x = y
  | DVar x, DVar y -> x = y
  | _ -> false

let binop_to_string = function
  | Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Mod -> "%" | Pow -> "**"
  | Eq -> "==" | Ne -> "!=" | Lt -> "<" | Le -> "<=" | Gt -> ">" | Ge -> ">="
  | And -> "&&" | Or -> "||"
  | BitAnd -> "&" | BitOr -> "|" | BitXor -> "^" | Shl -> "<<" | Shr -> ">>"

let unop_to_string = function
  | Neg -> "-" | Not -> "!" | BitNot -> "~" | RefOp -> "&"

let own_to_string = function
  | OBorrow -> "borrow" | OOwned -> "owned" | OMut -> "mut"
