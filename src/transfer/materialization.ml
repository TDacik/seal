(** Materialization *)

open Astral

open Cil_types

(** transforms [formula] so that [var] is a part of a points-to atom, not a list
    segment, multiple formulas can be produced, representing different lengths
    of [ls] (1, 2+) *)
let rec materialize (var : Formula.var) (f : Formula.t) : Formula.t list =
  let open Formula in
  let open Common in
  let fresh_var = mk_fresh_var_from var in
  let f = make_var_explicit_src var f in
  let old_atom = get_spatial_atom_from var f in
  let f = f |> remove_atom old_atom in

  match old_atom with
  | PointsTo _ -> [ add_atom old_atom f ]
  (* ls has minimum length greater than zero -> just decrement and split off PointsTo *)
  | LS ls when ls.min_len > 0 ->
      [
        f
        |> add_atom (mk_pto_partial ls.info.compinfo var [ls.info.next_field, fresh_var])
        |> add_atom @@ mk_ls ls.info fresh_var ls.next (ls.min_len - 1);
      ]
  (* ls has minimum length equal to zero -> case split to 0 and 1+ *)
  | LS ls ->
      (* case where ls has length 1+ *)
      (f
      |> add_atom (mk_pto_partial ls.info.compinfo var [ls.info.next_field, fresh_var])
      |> add_atom @@ mk_ls ls.info fresh_var ls.next 0)
      (* cases where ls has length 0 *)
      :: (f |> add_eq ls.first ls.next |> materialize var)
  (* cases where DLS has minimum length of at least one *)
  | DLS dls when dls.min_len > 0 && SL.Variable.equal var dls.first ->
      let fields = [dls.info.next_field, fresh_var; dls.info.prev_field, dls.prev] in
      [
        f
        |> add_atom (mk_pto_partial dls.info.compinfo var fields)
        |> add_atom
           @@ mk_dls dls.info fresh_var dls.last var dls.next (dls.min_len - 1);
      ]
  | DLS dls when dls.min_len > 0 && SL.Variable.equal var dls.last ->
      let fields = [dls.info.next_field, dls.next; dls.info.prev_field, fresh_var] in
      [
        f
        |> add_atom (mk_pto_partial dls.info.compinfo var fields)
        |> add_atom
           @@ mk_dls dls.info dls.first fresh_var dls.prev var (dls.min_len - 1);
      ]
  (* cases where DLS has minimum length of zero -> case split *)
  | DLS dls when SL.Variable.equal var dls.first ->
      (* length 1+ case *)
      let fields = [dls.info.next_field, fresh_var; dls.info.prev_field, dls.prev] in
      (f
      |> add_atom (mk_pto_partial dls.info.compinfo var fields)
      |> add_atom @@ mk_dls dls.info fresh_var dls.last var dls.next 0)
      (* length 0 cases *)
      :: (f |> add_eq dls.first dls.next |> add_eq dls.last dls.prev
        |> materialize var)
  | DLS dls when SL.Variable.equal var dls.last ->
      let fields = [dls.info.next_field, dls.next; dls.info.prev_field, fresh_var] in
      (f
      |> add_atom (mk_pto_partial dls.info.compinfo var fields)
      |> add_atom @@ mk_dls dls.info dls.first fresh_var dls.prev var 0)
      :: (f |> add_eq dls.first dls.next |> add_eq dls.last dls.prev
        |> materialize var)
  (* case where NLS has minimum length of at least one *)
  | NLS nls when nls.min_len > 0 ->
      (* materalization of NLS produces a LS_0+ from fresh_var to `nls.next` *)
      let ls_sort = MemoryModel.Field.get_sort @@ Encoding.field nls.info.down_field in
      let fresh_ls = SL.Variable.mk_fresh "fresh" ls_sort in
      let fields = [nls.info.top_field, fresh_var; nls.info.down_field, fresh_ls] in
      [
        f
        |> add_atom (mk_pto_partial nls.info.compinfo var fields)
        |> add_atom @@ mk_ls nls.info.sll_info fresh_ls nls.next 0
        |> add_atom
           @@ mk_nls nls.info fresh_var nls.top nls.next (nls.min_len - 1);
      ]
  (* case where NLS has minimum length == 0 *)
  | NLS nls ->
      let ls_sort = MemoryModel.Field.get_sort @@ Encoding.field nls.info.down_field in
      let fresh_ls = SL.Variable.mk_fresh "fresh" ls_sort in
      let fields = [nls.info.top_field, fresh_var; nls.info.down_field, fresh_ls] in
      (* length 1+ case *)
      (f
      |> add_atom (mk_pto_partial nls.info.compinfo var fields)
      |> add_atom @@ mk_ls nls.info.sll_info fresh_ls nls.next 0
      |> add_atom @@ mk_nls nls.info fresh_var nls.top nls.next 0)
      (* length 0 cases *)
      :: (f |> add_eq nls.first nls.top |> materialize var)
  | Predicate (name, xs) ->
      Config.Self.debug "Unfolding predicate %s(%s)" name
        (SL.Variable.show_list xs);
      let res =
        GlobalSID.cases name (List.map SL.Term.of_var xs)
        |> List.map (fun case -> SL.mk_star [ Astral_query.convert f; case ])
        |> List.map Astral2Seal.convert
        |> List.map List.hd (* TODO *)
        |> List.filter Astral_query.check_sat
      in
      assert (not @@ List.is_empty res);
      res
  | _ -> assert false

let rec resolve f expr =
  match expr.enode with
  | CastE (_, e) -> resolve f e
  | Lval (Var v, NoOffset) -> Some (GlobalInfo.varinfo_to_var v)
  | Lval (Mem base, Field (field, NoOffset)) -> (
      match Option.bind (fun src -> Formula.get_spatial_atom_from_opt src f) (resolve f base) with
      | Some (Formula.PointsTo _ as atom) ->
          Some (Formula.get_target_of_atom field atom)
      | _ -> None)
  | _ -> None

(** Compute the list of memory locations that must be materiealized
    in order to evaluate given expression. Currently, this is an
    over-approximation since, e.g., x = 0 ? x->next : y->next gives
    [x; y]. *)
let rec dependencies ?(deref=false) f expr =
  let lval_dependencies ~deref = function
    | Var v, _ when deref -> [GlobalInfo.varinfo_to_var v]
    | Var _, _ -> []
    | Mem e, _ when deref ->
      dependencies ~deref:true f e @ Option.to_list (resolve f expr)
    | Mem e, _ -> dependencies ~deref:true f e
  in
  match expr.enode with
  | Const _ | SizeOf _ | AlignOf _ -> []
  | SizeOfE _ | AlignOfE _ -> []
  | Lval lval -> lval_dependencies ~deref lval
  | AddrOf lval | StartOf lval -> lval_dependencies ~deref lval
  | UnOp (_, e, _) | CastE (_, e) -> dependencies ~deref f e
  | BinOp (_, e1, e2, _) -> dependencies f ~deref e1 @ dependencies ~deref f e2

(** Materialize symbolic locations in [formula] needed to evaluate [expr]. *)
let rec materialize_dependencies expr formula =
  let deps = dependencies formula expr in
  if List.for_all (Formula.is_explicit formula) deps
  then [formula]
  else
    List.fold_left (fun acc var -> List.concat_map (materialize var) acc) [formula] deps
    |> List.concat_map (materialize_dependencies expr)

let materialize_dependencies_lval lval formula =
  let expr = Cil_builder.Exp.(cil_exp ~loc:Fileloc.unknown @@ of_lval lval) in
  materialize_dependencies expr formula
