open Astral
include Formula

(** This module contains utility function for unit tests, and also unit tests
    themselves for the [Formula] module. *)

let print_warn (msg : string) =
  prerr_string "\027[31;1m";
  prerr_string msg;
  prerr_string "\027[0m"

let print_warn_nl (msg : string) =
  print_warn msg;
  print_warn "\n"

let show_formula (f : t) : unit =
  List.map atom_to_string f |> String.concat " * " |> print_warn_nl

let show_state (state : state) : unit = List.iter show_formula state
let u = SL.Variable.mk "u" SL_builtins.loc_ls
let v = SL.Variable.mk "v" SL_builtins.loc_ls
let w = SL.Variable.mk "w" SL_builtins.loc_ls
let x = SL.Variable.mk "x" SL_builtins.loc_ls
let y = SL.Variable.mk "y" SL_builtins.loc_ls
let z = SL.Variable.mk "z" SL_builtins.loc_ls

(* fresh vars *)
let u' = SL.Variable.mk "u'" SL_builtins.loc_ls
let v' = SL.Variable.mk "v!" SL_builtins.loc_ls
let w' = SL.Variable.mk "w!" SL_builtins.loc_ls
let x' = SL.Variable.mk "x!" SL_builtins.loc_ls
let y' = SL.Variable.mk "y!" SL_builtins.loc_ls
let z' = SL.Variable.mk "z!" SL_builtins.loc_ls

(* DLS sort vars *)
module DLS = struct
  let u = SL.Variable.mk "u" SL_builtins.loc_dls
  let v = SL.Variable.mk "v" SL_builtins.loc_dls
  let w = SL.Variable.mk "w" SL_builtins.loc_dls
  let x = SL.Variable.mk "x" SL_builtins.loc_dls
  let y = SL.Variable.mk "y" SL_builtins.loc_dls
  let z = SL.Variable.mk "z" SL_builtins.loc_dls

  (* fresh vars *)
  let u' = SL.Variable.mk "u'" SL_builtins.loc_dls
  let v' = SL.Variable.mk "v!" SL_builtins.loc_dls
  let w' = SL.Variable.mk "w!" SL_builtins.loc_dls
  let x' = SL.Variable.mk "x!" SL_builtins.loc_dls
  let y' = SL.Variable.mk "y!" SL_builtins.loc_dls
  let z' = SL.Variable.mk "z!" SL_builtins.loc_dls
end

(* NLS sort vars *)
module NLS = struct
  let u = SL.Variable.mk "u" SL_builtins.loc_nls
  let v = SL.Variable.mk "v" SL_builtins.loc_nls
  let w = SL.Variable.mk "w" SL_builtins.loc_nls
  let x = SL.Variable.mk "x" SL_builtins.loc_nls
  let y = SL.Variable.mk "y" SL_builtins.loc_nls
  let z = SL.Variable.mk "z" SL_builtins.loc_nls

  (* fresh vars *)
  let u' = SL.Variable.mk "u'" SL_builtins.loc_nls
  let v' = SL.Variable.mk "v!" SL_builtins.loc_nls
  let w' = SL.Variable.mk "w!" SL_builtins.loc_nls
  let x' = SL.Variable.mk "x!" SL_builtins.loc_nls
  let y' = SL.Variable.mk "y!" SL_builtins.loc_nls
  let z' = SL.Variable.mk "z!" SL_builtins.loc_nls
end

let assert_eq (lhs : t) (rhs : t) : bool =
  if Formula.equal (canonicalize lhs) (canonicalize rhs) then true
  else (
    print_warn_nl "Formulas do not match:";
    print_warn "RESULT: ";
    show_formula lhs;
    print_warn "EXPECTED: ";
    show_formula rhs;
    false)

let assert_eq_state (lhs : state) (rhs : state) : bool =
  if Formula.equal_state (canonicalize_state lhs) (canonicalize_state rhs) then
    true
  else (
    print_warn_nl "States do not match:";
    print_warn "RESULT: ";
    show_state lhs;
    print_warn "EXPECTED: ";
    show_state rhs;
    false)

(* Default predicate infos *)
open AbstractionHint

let loc = Fileloc.unknown

let sll_info =
  let compinfo =
    Cil_const.mkCompInfo true "builtin_sll"
      (fun self ->
        let typ = Cil_const.mk_tptr @@ Cil_const.mk_tcomp self in
        Some [ ("next", typ, None, None, [], loc) ])
      []
  in
  let next_field = List.hd @@ Option.get compinfo.cfields in
  { compinfo; next_field }

let[@warning "-8"] dll_info =
  let compinfo =
    Cil_const.mkCompInfo true "builtin_dll"
      (fun self ->
        let typ = Cil_const.mk_tptr @@ Cil_const.mk_tcomp self in
        Some
          [
            ("next", typ, None, None, [], loc);
            ("prev", typ, None, None, [], loc);
          ])
      []
  in
  let [ next_field; prev_field ] = Option.get compinfo.cfields in
  { compinfo; next_field; prev_field }

let[@warning "-8"] nll_info =
  let compinfo =
    Cil_const.mkCompInfo true "builtin_nll"
      (fun self ->
        let typ = Cil_const.mk_tptr @@ Cil_const.mk_tcomp self in
        let typ_down =
          Cil_const.mk_tptr @@ Cil_const.mk_tcomp sll_info.compinfo
        in
        Some
          [
            ("top", typ, None, None, [], loc);
            ("down", typ_down, None, None, [], loc);
          ])
      []
  in
  let [ top_field; down_field ] = Option.get compinfo.cfields in
  { compinfo; top_field; down_field; sll_info }

let mk_ls = Formula.mk_ls sll_info
let mk_dls = Formula.mk_dls dll_info
let mk_nls = Formula.mk_nls nll_info

let mk_pto_ls src next =
  Formula.mk_pto ~compinfo:sll_info.compinfo src ["next", next]

let mk_pto_dls src next prev =
  Formula.mk_pto ~compinfo:dll_info.compinfo src ["next", next; "prev", prev]

let mk_pto_nls src top down =
  Formula.mk_pto ~compinfo:nll_info.compinfo src ["top", top; "down", down]

(* tests for Formula cannot be in the Formula module due to circular dependency *)
module Tests = struct
  (* we want the bounds sorted [1+, 2+, 3+, ...] so that during deduplication
     the lowest possible bound is picked first *)
  let%test "compare_bounds" =
    let input = [ [ mk_ls x y 1 ]; [ mk_ls x y 2 ] ] in
    Formula.equal_state (List.sort compare_bounds input) input

  let%test "compare_bounds_2" =
    let input = [ [ mk_dls z y u' v' 3 ]; [ mk_dls x y u v 2 ] ] in
    let expected = [ [ mk_dls x y u v 2 ]; [ mk_dls z y u' v' 3 ] ] in
    Formula.equal_state (List.sort compare_bounds input) expected

  let%test "sl struct creation" =
    let sort = Sort.mk_loc "struct_name" in
    let src_var = SL.Term.mk_var "src" sort in
    let field_0_var = SL.Term.mk_var "dst_0" SL_builtins.loc_ls in
    let field_1_var = SL.Term.mk_var "dst_1" SL_builtins.loc_dls in
    let field_0 = MemoryModel.Field.mk "field_0" SL_builtins.loc_ls in
    let field_1 = MemoryModel.Field.mk "field_1" SL_builtins.loc_dls in
    let struct_def =
      MemoryModel.StructDef.mk "struct_name" [ field_0; field_1 ]
    in
    let heap_sort = HeapSort.of_list [ (sort, struct_def) ] in

    (* src |-> {field_0: dst_0, field_1: dst_1} *)
    let pto =
      SL.mk_pto_struct src_var struct_def [ field_0_var; field_1_var ]
    in
    GlobalSID.reset ();
    (* TODO: this should be fixed in Astral *)
    let solver = Solver.init () |> Solver.set_heap_sort heap_sort in
    Solver.check_sat solver pto

  let%test "sl struct without fields" =
    let sort = Sort.mk_loc "struct_name" in
    let src_var = SL.Term.mk_var "src" sort in
    let struct_def = MemoryModel.StructDef.mk "struct_name" [] in
    let heap_sort = HeapSort.of_list [ (sort, struct_def) ] in
    (* src |-> {field_0: dst_0, field_1: dst_1} *)
    let pto = SL.mk_pto_struct src_var struct_def [] in
    GlobalSID.reset ();
    (* TODO: this should be fixed in Astral *)
    let solver = Solver.init () |> Solver.set_heap_sort heap_sort in
    Solver.check_sat solver pto

  let%test "reachability split" =
    let input = [ mk_ls x y 1; mk_ls y z 2; mk_ls z x' 2 ] in
    let result = split_by_reachability [ x ] input |> fst in
    assert_eq result input
end
