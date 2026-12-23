(** Transfer functions for built-int functions. *)

open Cil_types

open Astral
open Transfer
open Materialization

let rec convert_exp_as_var formula exp =
  match exp.enode with
  | Lval lval -> AbstractEvaluation.eval_lvalue formula lval
  | CastE (_, e) when Cil.isZero e -> SL.Variable.nil
  (* Implicit pointer cast needs no special treatment. *)
  | CastE (typ, e) when Ast_types.is_ptr typ && Ast_types.is_ptr (Cil.typeOf e) ->
    convert_exp_as_var formula e
  | _ -> Common.unsupported "Complex RHS expression: %a" Cil_printer.pp_exp exp

let interpret formula lhs kf args =
  let name = Kernel_function.get_name kf in
  match name, lhs, args with
  | "malloc", lhs, [size] ->
    let formula, addr = Allocation.malloc formula size lhs in
    let lhs = Option.get lhs in
    [store lhs addr formula]
  | "free", _, [ptr] ->
    materialize_dependencies ptr formula
    |> List.concat_map (fun f -> Allocation.free (convert_exp_as_var f ptr) f)

  | ("abort" | "exit") , _, _ -> []

  | "__VERIFIER_nondet_int", None, [] -> [formula]
  | "__VERIFIER_nondet_int", Some lhs, [] ->
    let value = SMT.mk_fresh_var "nondet" Formula.int_sort in
    [store lhs (AbstractEvaluation.Expression value) formula]

  | "__VERIFIER_print_state", _, [] ->
      Config.Self.result ~current:true "\027[36m%a\027[0m" Formula.pp_formula formula;
      [formula]
  | _ ->
    Common.unsupported "Call of %s (no built-in definition)" name
