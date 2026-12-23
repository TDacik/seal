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
  let sort = Types.sort_of_type ctype in
  let name = SL.Variable.show target in
  let init sort = SL.Variable.mk_fresh name sort in
  let structure = Types.get_struct_def sort in
  let generic () =
    let fields = StructDef.get_fields structure in
    let names = List.map MemoryModel.Field.show fields in
    let values = List.map init @@ List.map Field.get_sort fields in
    Formula.mk_pto src (List.combine names values)
  in
  match (Ast_types.unroll_deep ctype).tnode with
  | TPtr { tnode = TComp structure; _ } -> (
    match Types.get_struct_type structure with
    | Sll info -> Formula.mk_pto_ls info src (init sort)
    | Dll info -> Formula.mk_pto_dls info src (init sort) (init sort)
    | Nl info ->
      let down_sort = Field.get_sort @@ Encoding.field info.down_field in
      Formula.mk_pto_nls info src  (init sort) (init down_sort)
    | Struct s -> generic ()
  )
  | _ -> generic ()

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
