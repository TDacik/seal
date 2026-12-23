(* Conversion of CIL expression to Astral's formula.

   The conversion of an expression E works as follow:
   1. The set of dependencies of E is computed. Dependencies represent
      memory locations accessed during evaluation of E.
   2. Each dependency is materialized in the formula.
   3. Each dependency in E is replaced by its symbolic name.
*)

open Astral
open Astral.SMT

open Cil_types

(** Try to evaluate integer variable into constant. The function only looks
    for equality v = c in pure constraints of the formula. *)
let eval_int_const formula var =
  let var = SL.Variable.to_smt var in
  List.find_map (function
    | Formula.PureConstraint c ->
      (match SMT.view c with
        | Equal [x; c] when SMT.equal var x && SMT.is_constant c ->
          Option.some @@ Z.of_int @@ Constant.get_bv_as_int @@ SMT.to_constant c
        | _ -> None
      )
    | _ -> None
  ) formula

let eval_int formula expr =
  let eval_const = function
    | CInt64 (z, _, _) -> z
    | _ -> assert false
  in
  let eval_lval = function
    | Var v, NoOffset -> eval_int_const formula (GlobalInfo.varinfo_to_var v)
    | _ -> assert false
  in
  match expr.enode with
  | Const c -> eval_const c
  | Lval lval -> Option.get @@ eval_lval lval
  | _ ->
    match Cil.constFoldToInt expr with
    | None -> failwith @@ Format.asprintf "%a" Cil_printer.pp_exp expr
    | Some z -> z

let eval_lvalue formula lval =
  match lval with
  | Var v, NoOffset -> GlobalInfo.varinfo_to_var v
  | Var v, _ -> Common.unsupported "eval_lvalue: var + offset"
  | Mem ({enode = Lval (Var v, NoOffset); _}), Field (f, _) ->
    Formula.get_spatial_target (GlobalInfo.varinfo_to_var v) f formula
  | _ -> assert false

(** Type representing intermediate state of translation that
    cannot be captured as a term of type SL.t *)
type intermediate =
  | Lvalue of SL.Variable.t
  | Value of SMT.t
  | SL of SL.t

type t =
  | SymbolicLocation of SL.Variable.t
  | Expression of SMT.t

let apply1 fn = function
  | Value v -> Value (fn v)
  | _ -> assert false

let apply2 fn lhs rhs = match lhs, rhs with
  | Value lhs, Value rhs -> Value (fn lhs rhs)
  | _ -> assert false

let applyN fn xs =
  let xs = List.map (function Value x -> x | _ -> assert false) xs in
  Value (fn xs)

let lapplyN fn xs =
  let xs = List.map (function Lvalue x -> SL.Term.of_var x | _ -> assert false) xs in
  SL (fn xs)

exception Unsupported

let todo msg =
  Common.warning "Unsupported expression construction %s" msg;
  raise Unsupported

let convert_constant = function
  | CInt64 (z, _, _) -> Encoding.integer z
  | _ -> todo "constant"

let convert_unop op arg =
  match op, arg with
  | Neg, Value _ -> apply1 Bitvector.mk_neg arg
  | Neg, _ -> todo "Unary minus applied to non arithmetic sort"
  | BNot, Value _ -> apply1 Bitvector.mk_not arg
  | BNot, _ -> todo "Bitwise complement applied to non arithmetic sort"
  | LNot, _ -> todo "Negation"

let convert_binop op lhs rhs =
  let is_ptr = match lhs, rhs with
    | Lvalue _, Lvalue _ -> true
    | Value _, Value _ -> false
    | _ -> assert false
  in
  match op with
  | PlusA -> apply2 Bitvector.mk_plus2 lhs rhs
  | MinusA -> apply2 Bitvector.mk_minus lhs rhs
  | Mult -> todo "mult"
  | Div -> todo "div"
  | Mod -> todo "mod"
  | Shiftlt -> todo "shiftleft"
  | Shiftrt -> todo "shiftright"
  | Lt -> apply2 Bitvector.mk_lesser lhs rhs
  | Le -> apply2 Bitvector.mk_lesser_eq lhs rhs
  | Gt -> apply2 Bitvector.mk_greater lhs rhs
  | Ge -> apply2 Bitvector.mk_greater_eq lhs rhs

  | Eq when is_ptr -> lapplyN SL.mk_eq [lhs; rhs]
  | Ne when is_ptr -> lapplyN SL.mk_distinct [lhs; rhs]

  | Eq -> applyN Bitvector.mk_eq [lhs; rhs]
  | Ne -> applyN Bitvector.mk_distinct [lhs; rhs]
  | _ -> Common.fail "unsupported binop: %a" Printer.pp_binop op

let convert_var var =
  if Sort.is_loc @@ SL.Variable.get_sort var
  then Lvalue var
  else Value (SL.Variable.to_smt var)

let rec convert_aux formula exp =
  let convert = convert_aux in
  match exp.enode with
  | Const c -> Value (convert_constant c)
  | Lval lval -> convert_lval formula lval
  | UnOp (op, exp, _) -> convert_unop op (convert formula exp)
  | BinOp (op, lhs, rhs, _) -> convert_binop op (convert formula lhs) (convert formula rhs)
  | CastE (_, e) when Cil.isZero e -> Lvalue SL.Variable.nil
  | CastE _ -> todo "cast"
  | AddrOf _ -> todo "addrOf"
  | StartOf _ -> todo "startOf"

  (* Compile-time constants *)
  | SizeOf _ | SizeOfE _ | AlignOf _ | AlignOfE _ ->
    match Cil.constFoldToInt exp with
    | Some x -> Value (Encoding.integer x)
    | None -> assert false

and convert_lval formula = function
  | Var v, NoOffset -> convert_var @@ GlobalInfo.varinfo_to_var v
  (* TODO: remove *)
  (*| Mem ({enode = Lval (Var v, NoOffset); _}), Field (f, NoOffset)
    when Types.get_field_type f = Types.Data ->
    (* Field hidden by the list abstraction (e.g. SLL.data): the cell must be
       allocated, but its content isn't tracked, so the value is unknown. *)
    Formula.assert_allocated (GlobalInfo.varinfo_to_var v) formula;
    let unknown = SL.Variable.mk_fresh "data" Formula.int_sort in
    Value (SL.Variable.to_smt unknown)*)
  | Mem e, Field (f, _) ->
    convert_var (Formula.get_spatial_target (convert_pointer formula e) f formula)
  | Mem _, _ -> todo "mem"
  | _, _ -> todo "struct"

and convert_pointer formula e =
  match convert_aux formula e with
  | Lvalue loc -> loc
  | _ -> todo "dereference of a non-pointer value"

and convert_offset base = function
  | NoOffset -> base
  | Field (f, offset) ->
    let field = Encoding.field f in
    convert_offset (SL.Term.mk_heap_term field base) offset
  | Index _ -> todo "pointer arithmetic"

let convert formula exp =
  match convert_aux formula exp with
  | SL phi -> Common.unsupported "Conversion of pointer equality to boolean value"
  | Lvalue lval -> Option.some @@ SymbolicLocation lval
  | Value v -> Option.some @@ Expression v
  | exception Unsupported -> None

(** Convert boolean expression. In addition to [convert], this function adds
    implicit C conversion. *)
let convert_boolean formula exp =
  match convert_aux formula exp with
  | SL phi -> Some phi
  | Lvalue lval -> Option.some @@ SL.mk_distinct2 (SL.Term.of_var lval) SL.Term.nil
  | Value v when SMT.is_boolean v -> Option.some @@ SL.mk_pure v
  | Value v ->
    let sort = SMT.get_sort v in
    let zero = SMT.Bitvector.mk_zero (Sort.get_width sort) in
    Option.some @@ SL.mk_pure @@ SMT.mk_distinct [v; zero]
  | exception Unsupported -> None
