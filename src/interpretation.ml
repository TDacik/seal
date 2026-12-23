open Cil_types
open Common
module A = Abstraction
open Astral

open Transfer
open Materialization

let var = GlobalInfo.varinfo_to_var

let convert_exp f e = match AbstractEvaluation.convert f e with
  | None -> Common.unsupported "Complex RHS expression: %a" Cil_printer.pp_exp e
  | Some v -> v

let interpret_set (lhs : lval) (rhs: exp) formula : Formula.t list =
  materialize_dependencies rhs formula
  |> List.map (fun f -> store lhs (convert_exp f rhs) f)

let interpret_direct_call formula lhs fn args =
  let kf = Globals.Functions.get fn in
  if Kernel_function.is_definition kf
  then FunctionCall.interpret formula lhs kf args
  else BuiltinFunction.interpret formula lhs kf args

let interpret_call lhs fn args formula =
  match fn with
  | Var fn -> interpret_direct_call formula lhs fn args
  | _ -> Common.unsupported "Call via function pointer"

let interpret_instr (instr : instr) (formula : Formula.t) : Formula.t list =
  match instr with
  | Set (lhs, rhs, _) ->
    materialize_dependencies_lval lhs formula
    |> List.concat_map (interpret_set lhs rhs)
  | Call (lhs, fn, args, _) ->
    let formula = match lhs with
      | None -> [formula]
      | Some lhs -> materialize_dependencies_lval lhs formula
    in
    List.concat_map (interpret_call lhs fn args) formula
  | Code_annot _ | Skip _ -> [formula]
  | Local_init _ -> Common.unsupported "Lval init"
  | Asm _ -> Common.unsupported "Inline assembly"
