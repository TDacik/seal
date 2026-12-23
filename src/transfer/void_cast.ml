(** Implementation of implicit cast from void * to a pointer type. *)

open Cil_types

open Astral
open MemoryModel

open Formula

let pointed_type t =
  match (Ast_types.unroll_deep t).tnode with TPtr t -> t | _ -> assert false

let get_size = function
  | Formula.Void (_, s) -> s
  | _ -> assert false

let fresh_pto src target ctype =
  let name = SL.Variable.show target in
  let compinfo = match (Ast_types.unroll_deep ctype).tnode with
    | TPtr { tnode = TComp compinfo; _ } -> Some compinfo
    | _ -> None
  in
  Types.sort_of_type ctype
  |> Types.get_struct_def
  |> StructDef.get_fields
  |> List.map (fun f -> Field.show f, SL.Variable.mk_fresh name @@ Field.get_sort f)
  |> Formula.mk_pto ?compinfo src

let apply var lhs_ctype formula =
  match lhs_ctype with
  | Some ctype when Ast_types.is_ptr ctype && not (Ast_types.is_void_ptr ctype) -> (
    match Formula.get_spatial_atom_from_opt var formula with
    | Some (PointsTo (_, Void (target, size), _)) ->
      formula
      |> Formula.remove_spatial_from var
      |> Formula.add_atom (fresh_pto var target ctype)
    | _ -> formula)
  | _ -> formula
