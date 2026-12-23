open Astral
open Formula

let init ~backend ~encoding ~dump_queries () =
  GlobalSID.reset ();
  Freed.register ();
  Solver.init ~dump_queries ~backend ~encoding ~quantifier_encoding:`Direct
    ~use_builtin_defs:false ~source:"seal" ()

(** Dynamic registration of predicates. *)

let register def =
  let name = InductiveDefinition.name def in
  if not @@ GlobalSID.mem name then GlobalSID.register_user_defined def;
  name

let node_struct compinfo =
  Cil_const.mk_tcomp compinfo
  |> Cil_const.mk_tptr
  |> Types.sort_of_type
  |> Types.get_struct_def

let generic_ls
  (fn : ?structure:MemoryModel.StructDef.t -> ?next:MemoryModel.Field.t -> unit ->  InductiveDefinition.t) (info : AbstractionHint.sll_info) =
  let structure = node_struct info.compinfo in
  let next = Encoding.field info.next_field in
  let def = fn ~structure ~next () in
  register def

let generic_dls
  (fn : ?structure:MemoryModel.StructDef.t -> ?next:MemoryModel.Field.t -> ?prev:MemoryModel.Field.t -> unit ->  InductiveDefinition.t) (info : AbstractionHint.dll_info) =
  let structure = node_struct info.compinfo in
  let next = Encoding.field info.next_field in
  let prev = Encoding.field info.prev_field in
  let def = fn ~structure ~next ~prev () in
  register def

let generic_nls
  (fn : ?structure:MemoryModel.StructDef.t -> ?top:MemoryModel.Field.t -> ?next:MemoryModel.Field.t -> InductiveDefinition.t ->  InductiveDefinition.t) (info : AbstractionHint.nll_info) =
  let sll = info.sll_info in
  let ls = Lists.ls ~structure:(node_struct sll.compinfo) ~next:(Encoding.field sll.next_field) () in
  ignore @@ register ls;
  let structure = node_struct info.compinfo in
  let top = Encoding.field info.top_field in
  let next = Encoding.field info.down_field in
  let def = fn ~structure ~top ~next ls in
  register def

let ls_cons  = generic_ls Lists.ls
let ls2_cons = generic_ls Lists.ls_2plus

let dls_cons  = generic_dls Lists.dls
let dls3_cons = generic_dls Lists.dls_3plus

let dls_simple_cons  = generic_dls Lists.dls_simple
let dls_simple2_cons = generic_dls Lists.dls_simple_2plus

let nls_cons  = generic_nls Lists.nls
let nls2_cons = generic_nls Lists.nls_2plus

let is_unconstrained var formula =
  Common.is_fresh_var var && Formula.count_relevant_occurences var formula == 1

let convert_var v =
  SL.Variable.rename (String.map (function '#' | '$' | '!' -> '_' | c -> c)) v
  |> SL.Term.of_var

let[@warning "-8"] convert f =
  let v = SL.Term.of_var in
  let map_atom = function
    | Eq vars when List.exists (SL.Variable.equal Formula.nondet) vars -> SL.emp
    | Eq vars -> SL.mk_eq (List.map v vars)
    | Distinct (lhs, rhs) -> SL.mk_distinct2 (v lhs) (v rhs)
    | Freed var -> SL_builtins.mk_freed (v var)
    | PointsTo (src, Generic fields, _) ->
        if SL.Variable.is_nil src then SL.ff
        else
          let vars = fields |> List.map snd |> List.map v in
          let struct_def = Types.get_struct_def @@ SL.Variable.get_sort src in
          SL.mk_pto_struct (v src) struct_def vars
    | Predicate (name, params) -> SL.mk_predicate name (List.map v params)
    | LS ls -> (
        let first = v ls.first in
        let next = v ls.next in

        let ls_0 = SL.mk_predicate (ls_cons ls.info) [first; next] in
        let ls_1 = SL.mk_star [ ls_0; SL.mk_distinct2 first next ] in
        let ls_2 = SL.mk_predicate (ls2_cons ls.info) [ first; next ] in
        match ls.min_len with 0 -> ls_0 | 1 -> ls_1 | _ -> ls_2)
    | DLS dls when is_unconstrained dls.last f -> (
        (* When the last allocated location in DLS is unconstrained, we
         may use simplified definition of DLS to simplify the formula. *)
        let first = v dls.first in
        let prev = v dls.prev in
        let next = v dls.next in

        let dls_0 = SL.mk_predicate (dls_simple_cons dls.info) [ first; next; prev ] in
        let dls_1 = SL.mk_star [ dls_0; SL.mk_distinct2 first next ] in
        let dls_2 = SL.mk_predicate (dls_simple2_cons dls.info) [ first; next; prev ] in
        match dls.min_len with
        | 0 -> dls_0
        | 1 -> dls_1
        | 2 -> dls_2
        | _ -> dls_2 (* TODO: dls_3+ is probably useless here *))
    | DLS dls -> (
        let first = v dls.first in
        let last = v dls.last in
        let prev = v dls.prev in
        let next = v dls.next in

        let dls_0 = SL.mk_predicate (dls_cons dls.info) [ first; next; last; prev ] in
        let dls_1 = SL.mk_star [ dls_0; SL.mk_distinct2 first next ] in
        let dls_2 = SL.mk_star [ dls_1; SL.mk_distinct2 first last ] in
        let dls_3 = SL.mk_predicate (dls3_cons dls.info) [ first; next; last; prev ] in

        match dls.min_len with
        | 0 -> dls_0
        | 1 -> dls_1
        | 2 -> dls_2
        | _ -> dls_3)
    | NLS nls -> (
        let first = v nls.first in
        let top = v nls.top in
        let next = v nls.next in
        let nls_0 = SL.mk_predicate (nls_cons nls.info) [first; top; next] in
        let nls_1 = SL.mk_star [ nls_0; SL.mk_distinct2 first top ] in
        let nls_2 = SL.mk_predicate (nls2_cons nls.info) [ first; top; next ] in
        match nls.min_len with 0 -> nls_0 | 1 -> nls_1 | _ -> nls_2)
    | PureConstraint c -> SL.mk_pure c
    | other -> failwith @@ Format.asprintf "%a" Formula.pp_formula [other]
  in
  SL.mk_star (List.map map_atom f)
