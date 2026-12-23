(* Basic transfer functions. *)

open Astral

open Cil_types

open AbstractEvaluation

let var = GlobalInfo.varinfo_to_var

(** Helper functions *)

let substitute_in_value ~var ~by = function
  | SymbolicLocation loc ->
    SymbolicLocation (if SL.Variable.equal loc var then by else loc)
  | Expression e ->
    let var = SL.Variable.to_smt_var var in
    let by = SL.Variable.to_smt by in
    Expression (SMT.substitute e ~var ~by)

(** Add the constraint [x = value] to [f]. *)
let add_value_eq x value f = match value with
  | SymbolicLocation loc -> Formula.add_eq x loc f
  | Expression e ->
    Formula.add_pure_constraint f @@ SMT.mk_eq [SL.Variable.to_smt x; e]

let value_to_var field value f =
  match value with
  | SymbolicLocation loc -> (loc, f)
  | Expression _ ->
    let open MemoryModel in
    let name = field.fname in
    let sort = Field.get_sort @@ Encoding.field field in
    let x = SL.Variable.mk_fresh name sort in
    (x, add_value_eq x value f)

(** Basic instructions *)

(** [var := value] *)
let store_var var value f =
  let v = GlobalInfo.varinfo_to_var var in
  let f, old = Formula.substitute_by_fresh v f in
  let value = substitute_in_value value ~var:v ~by:old in
  let f = add_value_eq v value f in
  match value with
  | Expression _ -> f
  | SymbolicLocation _ -> Void_cast.apply v (Some var.vtype) f

(** [e->field := value] *)
let store_field e field value f =
  let src = match convert f e with
    | Some (SymbolicLocation src) -> src
    | _ -> Common.unsupported "Store through %a" Cil_printer.pp_exp e
  in
  let target, f' = value_to_var field value f in
  Formula.change_pto_target src field target f'

let store (lhs : lval) value f =
  match lhs with
  | Var v, NoOffset -> store_var v value f
  | Mem e, Field (field, NoOffset) -> store_field e field value f
  | _ -> Common.unsupported "Complex lhs assignment: %a" Cil_printer.pp_lval lhs


(** Apply [lhs] := [value] on the formula [f].
let store (lhs : lval) value f =
  let open ExpressionEvaluation in
  match lhs with
  | Var v, NoOffset ->
    let old = Common.mk_fresh_var_from (var v) in
    let f = Formula.substitute f ~var:(var v) ~by:old in
    (match value with
    | SymbolicLocation loc ->
      let loc = if SL.Variable.equal loc (var v) then old else loc in
      Formula.add_eq (var v) loc f
      |> Void_cast.apply (var v) (Some v.vtype)
    | Expression e ->
      let term x = SL.Variable.to_smt x in
      let e = SMT.substitute e ~var:(SL.Variable.to_smt_var @@ var v) ~by:(term old) in
      Formula.add_pure_constraint f @@ SMT.mk_eq [term @@ var v; e])
  (* TODO: remove *)
  | Mem _, Field (field, NoOffset) when translate_field field = Types.Data -> f
  | Mem e, Field (field, NoOffset) ->
    let src = match ExpressionEvaluation.convert f e with
      | Some (SymbolicLocation src) -> src
      | _ -> Common.unsupported "Store through %a" Cil_printer.pp_exp e
    in
    match value with
    | SymbolicLocation loc ->
      Formula.change_pto_target src (translate_field field) loc f
    | Expression e ->

  | _ -> Common.unsupported "Complex lhs assignment: %a" Cil_printer.pp_lval lhs
*)
