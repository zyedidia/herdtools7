(** Binary serialization of typed ASL ASTs using MessagePack.

    The output is a stream of self-contained MessagePack values. The first value
    is the header [["aslref-ast"; version; revision]], where the revision is
    the ASL1 language revision the program was type-checked for, ["EAC1"],
    ["EAC2"], or ["DEV"]. Every following value is an entry [[kind; payload]]:
    - kind 0 defines the next file index with a file name,
    - kind 1 defines the next type index with a type,
    - kind 2 is a top-level declaration.

    File and type indices count from zero in order of definition. A file or type
    is always defined before its first use, and types are deduplicated
    structurally. Types carry no source positions.

    Every annotated node is encoded as [[pos; desc]], where [pos] is
    [[file; start_line; start_col; end_line; end_col]], or nil inside types.
    Expressions and l-expressions carry a third element, the index of the type
    inferred by the type-checker, or nil when no type is available. A sequence
    [S_Seq (s1, S_Seq (s2, s3))] is encoded as a single node holding the list
    [[s1; s2; s3]], where [s1] and [s2] may themselves be sequences, and a chain
    of conditionals whose else branches are conditionals is encoded as a single
    node holding a list of condition and statement pairs followed by the final
    else branch.

    Variants are encoded as an integer tag for constant constructors and as a
    list starting with the integer tag otherwise. *)

open AST

let version = 5
let int i = Msgpck.Int i
let str s = Msgpck.String s
let list l = Msgpck.List l
let bool b = Msgpck.Bool b
let nil = Msgpck.Nil
let tagged t fields = list (int t :: fields)
let tagged0 t = int t
let option f = function None -> nil | Some x -> f x
let plist f xs = list (List.map f xs)
let pair fa fb (a, b) = list [ fa a; fb b ]

(* Definitions discovered while encoding a declaration, in reverse order. *)
let pending : Msgpck.t list ref = ref []
let files : (string, int) Hashtbl.t = Hashtbl.create 64
let types : (string, int) Hashtbl.t = Hashtbl.create 4096
let in_type = ref false

let intern table kind v key =
  match Hashtbl.find_opt table key with
  | Some i -> i
  | None ->
      let i = Hashtbl.length table in
      Hashtbl.add table key i;
      pending := list [ int kind; v ] :: !pending;
      i

let file_index name = intern files 0 (str name) name

let position (x : (_, _) t_annotated) =
  if !in_type then nil
  else
    let open Lexing in
    let ps = x.pos_start and pe = x.pos_end in
    list
      [
        int (file_index ps.pos_fname);
        int ps.pos_lnum;
        int (ps.pos_cnum - ps.pos_bol);
        int pe.pos_lnum;
        int (pe.pos_cnum - pe.pos_bol);
      ]

let annotated of_desc (x : _ annotated) =
  let pos = position x in
  list [ pos; of_desc x.desc ]

let typed_annotated of_desc of_type (x : (_, ty) t_annotated) =
  let pos = position x in
  let desc = of_desc x.desc in
  list [ pos; desc; option of_type x.ty_opt ]

let of_literal = function
  | L_Int z -> tagged 0 [ str (Z.to_string z) ]
  | L_Bool b -> tagged 1 [ bool b ]
  | L_Real q -> tagged 2 [ str (Q.to_string q) ]
  | L_BitVector bv -> tagged 3 [ str (Bitvector.to_string bv) ]
  | L_String s -> tagged 4 [ str s ]
  | L_Label s -> tagged 5 [ str s ]

let of_unop = function BNOT -> int 0 | NEG -> int 1 | NOT -> int 2

let of_binop : binop -> Msgpck.t = function
  | `AND -> int 0
  | `BAND -> int 1
  | `BEQ -> int 2
  | `BOR -> int 3
  | `DIV -> int 4
  | `DIVRM -> int 5
  | `XOR -> int 6
  | `EQ -> int 7
  | `GT -> int 8
  | `GE -> int 9
  | `IMPL -> int 10
  | `LT -> int 11
  | `LE -> int 12
  | `MOD -> int 13
  | `SUB -> int 14
  | `MUL -> int 15
  | `NE -> int 16
  | `OR -> int 17
  | `ADD -> int 18
  | `POW -> int 19
  | `RDIV -> int 20
  | `SHL -> int 21
  | `SHR -> int 22
  | `BV_CONCAT -> int 23
  | `STR_CONCAT -> int 24
  | `BIC -> int 25

let of_subprogram_type = function
  | ST_Procedure -> int 0
  | ST_Function -> int 1
  | ST_Getter -> int 2
  | ST_Setter -> int 3

let of_pattern_kind = function Positive -> int 0 | Negative -> int 1

let rec of_expr (e : expr) = typed_annotated of_expr_desc of_ty e

and of_expr_desc = function
  | E_Literal v -> tagged 0 [ of_literal v ]
  | E_Var x -> tagged 1 [ str x ]
  | E_ATC (e, t) -> tagged 2 [ of_expr e; of_ty t ]
  | E_Binop (op, e1, e2) -> tagged 3 [ of_binop op; of_expr e1; of_expr e2 ]
  | E_Unop (op, e) -> tagged 4 [ of_unop op; of_expr e ]
  | E_Call c -> tagged 5 [ of_call c ]
  | E_Slice (e, slices) -> tagged 6 [ of_expr e; plist of_slice slices ]
  | E_Cond (e1, e2, e3) -> tagged 7 [ of_expr e1; of_expr e2; of_expr e3 ]
  | E_GetArray (e1, e2) -> tagged 8 [ of_expr e1; of_expr e2 ]
  | E_GetField (e, x) -> tagged 9 [ of_expr e; str x ]
  | E_GetFields (e, xs) -> tagged 10 [ of_expr e; plist str xs ]
  | E_GetCollectionFields (x, fs) -> tagged 11 [ str x; plist str fs ]
  | E_GetItem (e, i) -> tagged 12 [ of_expr e; int i ]
  | E_Record (t, fields) ->
      tagged 13 [ of_ty t; plist (pair str of_expr) fields ]
  | E_Tuple es -> tagged 14 [ plist of_expr es ]
  | E_Array { length; value } -> tagged 15 [ of_expr length; of_expr value ]
  | E_Arbitrary t -> tagged 16 [ of_ty t ]
  | E_Pattern (e, m) -> tagged 17 [ of_expr e; of_pattern_matcher m ]

and of_call { name; params; args; call_type } =
  list
    [
      str name;
      plist of_expr params;
      plist of_expr args;
      of_subprogram_type call_type;
    ]

and of_pattern_matcher (ps, kind) =
  list [ plist of_pattern ps; of_pattern_kind kind ]

and of_pattern (p : pattern) = annotated of_pattern_desc p

and of_pattern_desc = function
  | Pattern_All -> tagged0 0
  | Pattern_Geq e -> tagged 1 [ of_expr e ]
  | Pattern_Leq e -> tagged 2 [ of_expr e ]
  | Pattern_Mask m -> tagged 3 [ str (Bitvector.mask_to_canonical_string m) ]
  | Pattern_Range (lo, hi) -> tagged 4 [ of_expr lo; of_expr hi ]
  | Pattern_Single e -> tagged 5 [ of_expr e ]

and of_slice = function
  | Slice_Single e -> tagged 0 [ of_expr e ]
  | Slice_Range (e1, e2) -> tagged 1 [ of_expr e1; of_expr e2 ]
  | Slice_Length (e1, e2) -> tagged 2 [ of_expr e1; of_expr e2 ]
  | Slice_Star (e1, e2) -> tagged 3 [ of_expr e1; of_expr e2 ]

and of_ty (t : ty) =
  let saved = !in_type in
  in_type := true;
  let v =
    Fun.protect
      ~finally:(fun () -> in_type := saved)
      (fun () -> of_type_desc t.desc)
  in
  let key = Buffer.contents (Msgpck.StringBuf.to_string v) in
  int (intern types 1 v key)

and of_type_desc = function
  | T_Int cs -> tagged 0 [ of_constraint_kind cs ]
  | T_Bits (e, fields) -> tagged 1 [ of_expr e; plist of_bitfield fields ]
  | T_Real -> tagged0 2
  | T_String -> tagged0 3
  | T_Bool -> tagged0 4
  | T_Enum ids -> tagged 5 [ plist str ids ]
  | T_Tuple ts -> tagged 6 [ plist of_ty ts ]
  | T_Array (len, t) -> tagged 7 [ of_expr len; of_ty t ]
  | T_Record fs -> tagged 8 [ plist (pair str of_ty) fs ]
  | T_Exception fs -> tagged 9 [ plist (pair str of_ty) fs ]
  | T_Collection fs -> tagged 10 [ plist (pair str of_ty) fs ]
  | T_Named id -> tagged 11 [ str id ]

and of_constraint_kind = function
  | UnConstrained -> tagged0 0
  | WellConstrained (cs, plf) ->
      tagged 1 [ plist of_int_constraint cs; of_precision_loss plf ]
  | PendingConstrained -> tagged0 2
  | Parameterized x -> tagged 3 [ str x ]

and of_precision_loss = function
  | Precision_Full -> tagged0 0
  | Precision_Lost _ -> tagged0 1

and of_int_constraint = function
  | Constraint_Exact e -> tagged 0 [ of_expr e ]
  | Constraint_Range (lo, hi) -> tagged 1 [ of_expr lo; of_expr hi ]

and of_bitfield = function
  | BitField_Simple (name, slices) ->
      tagged 0 [ str name; plist of_slice slices ]
  | BitField_Nested (name, slices, nested) ->
      tagged 1 [ str name; plist of_slice slices; plist of_bitfield nested ]
  | BitField_Type (name, slices, t) ->
      tagged 2 [ str name; plist of_slice slices; of_ty t ]

let rec of_lexpr (le : lexpr) = typed_annotated of_lexpr_desc of_ty le

and of_lexpr_desc = function
  | LE_Discard -> tagged0 0
  | LE_Var x -> tagged 1 [ str x ]
  | LE_Slice (le, ss) -> tagged 2 [ of_lexpr le; plist of_slice ss ]
  | LE_SetArray (le, e) -> tagged 3 [ of_lexpr le; of_expr e ]
  | LE_SetField (le, x) -> tagged 4 [ of_lexpr le; str x ]
  | LE_SetFields (le, xs, slices) ->
      tagged 5 [ of_lexpr le; plist str xs; plist (pair int int) slices ]
  | LE_SetCollectionFields (x, fs, slices) ->
      tagged 6 [ str x; plist str fs; plist (pair int int) slices ]
  | LE_Destructuring les -> tagged 7 [ plist of_lexpr les ]

let of_local_decl_keyword = function LDK_Var -> int 0 | LDK_Let -> int 1

let of_local_decl_item = function
  | LDI_Var x -> tagged 0 [ str x ]
  | LDI_Tuple ids -> tagged 1 [ plist str ids ]

let rec flatten_seq (s : stmt) =
  match s.desc with S_Seq (s1, s2) -> s1 :: flatten_seq s2 | _ -> [ s ]

let rec flatten_cond (s : stmt) acc =
  match s.desc with
  | S_Cond (e, s1, s2) -> flatten_cond s2 ((e, s1) :: acc)
  | _ -> (List.rev acc, s)

let rec of_stmt (s : stmt) = annotated of_stmt_desc s

and of_stmt_desc = function
  | S_Pass -> tagged0 0
  | S_Seq (s1, s2) -> tagged 1 [ plist of_stmt (s1 :: flatten_seq s2) ]
  | S_Decl (ldk, ldi, ty_opt, e_opt) ->
      tagged 2
        [
          of_local_decl_keyword ldk;
          of_local_decl_item ldi;
          option of_ty ty_opt;
          option of_expr e_opt;
        ]
  | S_Assign (le, e) -> tagged 3 [ of_lexpr le; of_expr e ]
  | S_Call c -> tagged 4 [ of_call c ]
  | S_Return e_opt -> tagged 5 [ option of_expr e_opt ]
  | S_Cond (e, s1, s2) ->
      let branches, otherwise = flatten_cond s2 [ (e, s1) ] in
      tagged 6 [ plist (pair of_expr of_stmt) branches; of_stmt otherwise ]
  | S_Assert e -> tagged 7 [ of_expr e ]
  | S_For { index_name; start_e; dir; end_e; body; limit } ->
      tagged 8
        [
          str index_name;
          of_expr start_e;
          int (match dir with Up -> 0 | Down -> 1);
          of_expr end_e;
          of_stmt body;
          option of_expr limit;
        ]
  | S_While (e, limit, s) ->
      tagged 9 [ of_expr e; option of_expr limit; of_stmt s ]
  | S_Repeat (s, e, limit) ->
      tagged 10 [ of_stmt s; of_expr e; option of_expr limit ]
  | S_Throw (e, ty_name) -> tagged 11 [ of_expr e; option str ty_name ]
  | S_Try (s, catchers, otherwise) ->
      tagged 12
        [ of_stmt s; plist of_catcher catchers; option of_stmt otherwise ]
  | S_Print { args; newline; debug } ->
      tagged 13 [ plist of_expr args; bool newline; bool debug ]
  | S_Unreachable -> tagged0 14
  | S_Pragma (name, es) -> tagged 15 [ str name; plist of_expr es ]

and of_catcher (name, ty_name, s) =
  list [ option str name; str ty_name; of_stmt s ]

let of_subprogram_body = function
  | SB_ASL s -> tagged 0 [ of_stmt s ]
  | SB_Primitive b -> tagged 1 [ bool b ]

let of_global_decl_keyword = function
  | GDK_Constant -> int 0
  | GDK_Config -> int 1
  | GDK_Let -> int 2
  | GDK_Var -> int 3

let of_func_qualifier = function
  | Pure -> int 0
  | Readonly -> int 1
  | Noreturn -> int 2

let of_override_info = function Impdef -> int 0 | Implementation -> int 1

let of_decl_desc = function
  | D_Func
      {
        name;
        parameters;
        args;
        body;
        return_type;
        subprogram_type;
        recurse_limit;
        qualifier;
        override;
        builtin;
      } ->
      tagged 0
        [
          str name;
          plist (pair str (option of_ty)) parameters;
          plist (pair str of_ty) args;
          of_subprogram_body body;
          option of_ty return_type;
          of_subprogram_type subprogram_type;
          option of_expr recurse_limit;
          option of_func_qualifier qualifier;
          option of_override_info override;
          bool builtin;
        ]
  | D_GlobalStorage { keyword; name; ty; initial_value } ->
      tagged 1
        [
          of_global_decl_keyword keyword;
          str name;
          option of_ty ty;
          option of_expr initial_value;
        ]
  | D_TypeDecl (name, ty) -> tagged 2 [ str name; of_ty ty ]
  | D_Pragma (name, es) -> tagged 3 [ str name; plist of_expr es ]

let of_decl (d : decl) = annotated of_decl_desc d

(** [emit_ast oc ast] writes [ast] to [oc] one declaration at a time, so that
    memory use is bounded by the largest declaration and the type table. *)
let emit_ast ~revision oc ast =
  Hashtbl.reset files;
  Hashtbl.reset types;
  pending := [];
  let buf = Buffer.create 4096 in
  let write v =
    let _ = Msgpck.StringBuf.write buf v in
    Buffer.output_buffer oc buf;
    Buffer.clear buf
  in
  let revision =
    match revision with EAC1 -> "EAC1" | EAC2 -> "EAC2" | DEV -> "DEV"
  in
  write (list [ str "aslref-ast"; int version; str revision ]);
  List.iter
    (fun d ->
      let v = of_decl d in
      List.iter write (List.rev !pending);
      pending := [];
      write (list [ int 2; v ]))
    ast
