open Transfer
open Materialization

module KF = Kernel_function
module SL = Astral.SL
module SMT = Astral.SMT

(* Utils *)

let return_exp kf =
  match (KF.find_return kf).skind with
  | Return (Some e, _) -> Some e
  | _ -> None

(* *)

let mk_anchor kf v =
  let name = Format.asprintf "A$%s" (SL.Variable.get_name v) in
  SL.Variable.mk name (SL.Variable.get_sort v)

let get_anchors kf =
  KF.get_formals kf
  |> List.map GlobalInfo.varinfo_to_var
  |> List.map (mk_anchor kf)

let forget_callee_variables kf formula =
  let formals = KF.get_formals kf in
  let locals = KF.get_locals kf in
  let anchors = get_anchors kf in
  let vars = List.map GlobalInfo.varinfo_to_var (formals @ locals) in
  Simplification.convert_vars_to_fresh (vars @ anchors) formula

let bind_parameter kf formula param value =
  let anchor = mk_anchor kf param in
  match Option.get @@ AbstractEvaluation.convert formula value with
  | AbstractEvaluation.SymbolicLocation v ->
    formula |> Formula.add_eq param v |> Formula.add_eq param anchor
  | AbstractEvaluation.Expression e ->
    let term x = SL.Variable.to_smt x in
    let formula = Formula.add_pure_constraint formula @@ SMT.mk_eq [term param; e] in
    Formula.add_pure_constraint formula @@ SMT.mk_eq [term param; term anchor]

let eval_return_value f e =
  materialize_dependencies e f
  |> List.map (fun f' -> Option.get @@ AbstractEvaluation.convert f' e)

let store_returned_value lval value formula =
  materialize_dependencies_lval lval formula
  |> List.map (store lval value)

let return_to_caller kf lhs f =
  match return_exp kf, lhs with
  | None, _ -> [f] (* No return, nothing to be done. *)
  | _, None -> [f] (* Return value is not stored. *)
  | Some e, Some lhs ->
    let vs = eval_return_value f e in
    List.concat_map (fun v -> store_returned_value lhs v f) vs

let split_frame params f =
  let module VarSet = SL.Variable.Set in
  let vars atom =
    List.filter (fun x -> not @@ SL.Variable.is_nil x) @@ Formula.get_vars [atom]
  in
  let rec compute reached rest frame =
    let is_connected atom =
      List.exists (fun x -> VarSet.mem x reached) @@ vars atom
    in
    match List.partition is_connected frame with
    | [], frame -> frame, rest
    | connected, frame ->
      let new_vars = VarSet.of_list @@ List.concat_map vars connected in
      compute (VarSet.union reached new_vars) (connected @ rest) frame
  in
  let globals = List.filter GlobalInfo.is_global @@ Formula.get_vars f in
  compute (VarSet.of_list (params @ globals)) [] f

(** For each local variable whose address is taken, add a pointer
    representing this address.
let add_stack_pointers kf formula =

  List.fold_left (fun f var ->
*)

(** Interpret function on a single input.

    To decrease the number of existential variables, we apply abstraction
    before returning. It must be ensured that variable representing return
    survives this step. *)
let interpret_one lhs kf formals args formula =
  let do_abstraction f =
    match Config.Abstraction.get () with
    | `None | `Synthesis -> f
    | `Builtin -> Abstraction.apply f
  in
  let bound = List.fold_left2 (bind_parameter kf) formula formals args in
  let frame, input = split_frame formals bound in
  (*|> add_stack_pointers kf*)
  Func_call.get_result_state kf input
  |> List.map (fun result -> result @ frame)
  |> List.concat_map (return_to_caller kf lhs)
  |> List.map (forget_callee_variables kf)
  |> List.map Simplification.remove_irrelevant_atoms
  |> List.map do_abstraction

let interpret formula lhs kf args =
  let formals = List.map GlobalInfo.varinfo_to_var @@ KF.get_formals kf in
  (* Materialize dependencies of all arguments and interpret call on each output. *)
  let cases =
    List.fold_left (fun state actual ->
      List.concat_map (materialize_dependencies actual) state
    ) [formula] args
  in
  List.concat_map (interpret_one lhs kf formals args) cases
