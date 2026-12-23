(** Transfer functions for allocation. *)

open Astral

open Cil_types
open Cil_datatype

(** Fresh name for allocated memory *)
let fresh_var ?(sort=Sort.loc_nil) name =
  let line = Fileloc.line @@ Current_loc.get () in
  let name = Format.asprintf "%s@%d" name line in
  SL.Variable.mk_fresh name sort

let eval_size formula size = match size.enode with
  | Lval (Var v, NoOffset) -> (
    let v = GlobalInfo.varinfo_to_var v in
    match AbstractEvaluation.eval_int_const formula v with
    | Some i -> i
    | None -> Config.Self.fatal "Cannot evaluate allocation size")
  | _ ->
    match Cil.constFoldToInt ~machdep:true size with
    | Some x -> x
    | None ->
      Common.unsupported "Symbolic-size allocation: %a" Exp.pretty size

(** Transfer function for malloc.

    The function assumes that [formula] is materialized so that lhs
    can be evaluated into a variable. *)
let malloc formula (size : Cil_types.exp) (lhs : Cil_types.lval option) =
  match lhs with
  | None ->
    (* TODO: If no lhs is present, this must be a memory leak. *)
    failwith "raise @@ Formula.InvalidMemtrack (None,  "
  | Some lval ->
    let size = AbstractEvaluation.eval_int formula size in
    let lhs_ctype = Cil.typeOfLval lval in
    let target = fresh_var "uninit" in
    if Ast_types.is_void_ptr lhs_ctype then
      let addr = fresh_var "malloc" in
      let atom = Formula.mk_pto_void addr target size in
      (atom :: formula, AbstractEvaluation.SymbolicLocation addr)
    else
      let addr = fresh_var "malloc" ~sort:(Types.sort_of_type lhs_ctype) in
      let atom = Void_cast.fresh_pto addr target lhs_ctype in
      (atom :: formula, AbstractEvaluation.SymbolicLocation addr)

let free (ptr : Formula.var) f =
  let open Formula in
  if SL.Variable.equal ptr SL.Variable.nil then [f] (* free(NULL) is a no-op *)
  else try
    let free_aux f =
      Formula.remove_spatial_from ptr f
      |> Formula.add_atom (Freed ptr)
    in
    Materialization.materialize ptr f
    |> List.map free_aux
  (* If ptr cannot be materialized, this represents invalid free. *)
  with Bug (Invalid_deref (v, f), pos) -> raise @@ Bug (Invalid_free (v, f), pos)
