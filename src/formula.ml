open Astral
open Config
open Common

(** This module defines the types representing SL formulas in the analyzer, and
    a set of functions for their manipulation *)

open AbstractionHint

type var = SL.Variable.t

type ls = {
  info : sll_info;
  first : SL.Variable.t;
  next : SL.Variable.t;
  min_len : Int.t;
}
[@@deriving compare, equal]

type dls = {
  info : dll_info;
  first : SL.Variable.t;
  last : SL.Variable.t;
  prev : SL.Variable.t;
  next : SL.Variable.t;
  min_len : Int.t;
}
[@@deriving compare, equal]

type nls = {
  info : nll_info;
  first : SL.Variable.t;
  top : SL.Variable.t;
  next : SL.Variable.t;
  min_len : Int.t;
}
[@@deriving compare, equal]

type pto_target =
  | Void of SL.Variable.t * Z.t
  | LS_t of sll_info * SL.Variable.t
  | DLS_t of dll_info * SL.Variable.t * SL.Variable.t
  | NLS_t of nll_info * SL.Variable.t * SL.Variable.t
  | Generic of (String.t * SL.Variable.t) List.t
[@@deriving compare, equal]

type atom =
  | Eq of SL.Variable.t List.t
  | Distinct of SL.Variable.t * SL.Variable.t
  | Freed of SL.Variable.t
  | PointsTo of SL.Variable.t * pto_target
  | LS of ls
  | DLS of dls
  | NLS of nls
  | Predicate of String.t * SL.Variable.t List.t
  | IntEq of SL.Variable.t * Int.t
  | Ref of SL.Variable.t * SL.Variable.t
[@@deriving compare, equal]

type t = atom List.t [@@deriving compare, equal]

(* Exceptions used to report bugs in the analyzed program *)
type bug_type =
  | Invalid_memtrack of atom * t
  | Invalid_memcleanup of atom * t
  | Invalid_deref of var * t
  | Invalid_free of var * t
  | Assertion_failure

exception Bug of bug_type * Filepos.t

let report_bug (bug_type : bug_type) =
  let pos, _ = Current_loc.get () in
  raise @@ Bug (bug_type, pos)

(* state stored by each CFG node in dataflow analysis *)
type state = t List.t [@@deriving compare, equal]

let nil = SL.Variable.nil
let int_sort = Sort.mk_bitvector 32

(* TODO: what sort? does it matter anywhere? *)
let unknown = SL.Variable.mk "_unknown" Sort.loc_nil
let nondet = SL.Variable.mk "_nondet" int_sort

(** Constructors *)

let mk_pto_ls info source next = PointsTo (source, LS_t (info, next))

let mk_pto_dls info source next prev =
  PointsTo (source, DLS_t (info, next, prev))

let mk_pto_nls info source top next = PointsTo (source, NLS_t (info, top, next))

let mk_ls info (first : var) (next : var) (min_len : int) =
  LS { info; first; next; min_len }

let mk_dls info (first : var) (last : var) (prev : var) (next : var)
    (min_len : int) =
  DLS { info; first; last; prev; next; min_len }

let mk_nls info (first : var) (top : var) (next : var) (min_len : int) =
  NLS { info; first; top; next; min_len }

(** Formatters *)

let atom_to_string : atom -> 'a =
  let v var =
    if Config.Print_sort.get () then
      let sort = SL.Variable.get_sort var |> SL.Sort.show in
      SL.Variable.show var ^ ":" ^ sort
    else SL.Variable.show var
  in
  function
  | Eq vars ->
      vars |> List.map v |> String.concat " = " |> Format.sprintf "(%s)"
  | Distinct (lhs, rhs) -> Format.sprintf "(%s != %s)" (v lhs) (v rhs)
  | Freed var -> "freed(" ^ v var ^ ")"
  | PointsTo (src, Void (var, size)) ->
      Format.sprintf "(%s -> void[%s, %s])" (v src) (v var) (Z.to_string size)
  | PointsTo (src, LS_t (_, next)) ->
      Format.sprintf "(%s -> %s)" (v src) (v next)
  | PointsTo (src, DLS_t (_, next, prev)) ->
      Format.sprintf "(%s -> n:%s,p:%s)" (v src) (v next) (v prev)
  | PointsTo (src, NLS_t (_, top, next)) ->
      Format.sprintf "(%s -> t:%s,n:%s)" (v src) (v top) (v next)
  | PointsTo (src, Generic target) ->
      Format.sprintf "(%s -> {%s})" (v src)
        (target
        |> List.map (fun (field, var) -> Format.sprintf "%s:%s" field (v var))
        |> String.concat " ")
  | LS ls -> Format.sprintf "ls_%d+(%s,%s)" ls.min_len (v ls.first) (v ls.next)
  | DLS dls ->
      Format.sprintf "dls_%d+(%s,%s,%s,%s)" dls.min_len (v dls.first)
        (v dls.last) (v dls.prev) (v dls.next)
  | NLS nls ->
      Format.sprintf "nls_%d+(%s,%s,%s)" nls.min_len (v nls.first) (v nls.top)
        (v nls.next)
  | Predicate (name, params) ->
      Format.sprintf "%s(%s)" name (String.concat "," @@ List.map v params)
  | IntEq (var, value) -> Format.sprintf "(%s = %i)" (v var) value
  | Ref (src, target) -> Format.sprintf "ref(%s,%s)" (v src) (v target)

let pp_pto_target fmt target =
  let pp_var = SL.Variable.pp in
  match target with
  | Void (var, size) -> Format.fprintf fmt "void[%a, %s]" pp_var var (Z.to_string size)
  | LS_t (_, next) -> Format.fprintf fmt "LS(next: %a)" pp_var next
  | DLS_t (_, next, prev) ->
      Format.fprintf fmt "DLS(next: %a, prev: %a)" pp_var next pp_var prev
  | NLS_t (_, top, next) ->
      Format.fprintf fmt "NLS(top: %a, next: %a)" pp_var top pp_var next
  | Generic xs ->
      List.map (fun (field, x) -> Format.asprintf "%s: %a" field pp_var x) xs
      |> String.concat ", "
      |> (fun s -> "(" ^ s ^ ")")
      |> Format.fprintf fmt "%s"

let pp_atom (fmt : Format.formatter) (atom : atom) =
  Format.fprintf fmt "%s" (atom_to_string atom)

let pp_formula (fmt : Format.formatter) (formula : t) =
  let formula = formula |> List.map atom_to_string |> String.concat " * " in
  if formula = "" then Format.fprintf fmt "emp"
  else Format.fprintf fmt "%s" formula

let show_formula (f : t) : unit = Common.warning "FORMULA: %a" pp_formula f

let pp_state (fmt : Format.formatter) (state : state) =
  List.iter
    (fun formula ->
      pp_formula fmt formula;
      Format.fprintf fmt "\n")
    state

let pp_bug_type (fmt : Format.formatter) (bug_type : bug_type) =
  match bug_type with
  | Invalid_memtrack (atom, f) ->
      Format.fprintf fmt "Invalid_memtrack: atom '%a' in formula '%a'" pp_atom
        atom pp_formula f
  | Invalid_memcleanup (atom, f) ->
      Format.fprintf fmt "Invalid cleanup: atom '%a' in formula '%a'" pp_atom
        atom pp_formula f
  | Invalid_deref (var, f) ->
      Format.fprintf fmt "Invalid_deref: var '%a' in formula '%a'"
        SL.Variable.pp var pp_formula f
  | Invalid_free (var, f) ->
      Format.fprintf fmt "Invalid_free: var '%a' in formula '%a'" SL.Variable.pp
        var pp_formula f
  | Assertion_failure -> Format.fprintf fmt "Assertion violated"

(** Variables *)

let get_vars (f : t) : var list =
  List.concat_map
    (function
      | Eq vars -> vars
      | Distinct (lhs, rhs) -> [ lhs; rhs ]
      | Freed var -> [ var ]
      | PointsTo (src, Void _) -> [ src ]
      | PointsTo (src, LS_t (_, next)) -> [ src; next ]
      | PointsTo (src, DLS_t (_, next, prev)) -> [ src; next; prev ]
      | PointsTo (src, NLS_t (_, top, next)) -> [ src; next; top ]
      | PointsTo (src, Generic target) -> src :: List.map snd target
      | LS ls -> [ ls.first; ls.next ]
      | DLS dls -> [ dls.first; dls.last; dls.prev; dls.next ]
      | NLS nls -> [ nls.first; nls.top; nls.next ]
      | Predicate (_, params) -> params
      | IntEq (var, _) -> [ var ]
      | Ref (src, target) -> [ src; target ])
    f

let get_fresh_vars (f : t) : var list =
  f |> get_vars |> List.filter is_fresh_var

let subsitute_in_atom (old_var : var) (new_var : var) : atom -> atom =
  let v (var : var) : var = if SL.Variable.equal var old_var then new_var else var in

  function
  | Eq vars -> Eq (List.map v vars)
  | Distinct (lhs, rhs) -> Distinct (v lhs, v rhs)
  | Freed var -> Freed (v var)
  | PointsTo (src, Void (var, size)) -> PointsTo (v src, Void (v var, size))
  | PointsTo (src, LS_t (info, next)) -> PointsTo (v src, LS_t (info, v next))
  | PointsTo (src, DLS_t (info, next, prev)) ->
      PointsTo (v src, DLS_t (info, v next, v prev))
  | PointsTo (src, NLS_t (info, top, next)) ->
      PointsTo (v src, NLS_t (info, v top, v next))
  | PointsTo (src, Generic target) ->
      PointsTo
        (v src, Generic (target |> List.map (fun (name, var) -> (name, v var))))
  | LS ls -> LS { ls with first = v ls.first; next = v ls.next }
  | DLS dls ->
      DLS
        {
          dls with
          first = v dls.first;
          last = v dls.last;
          prev = v dls.prev;
          next = v dls.next;
        }
  | NLS nls ->
      NLS { nls with first = v nls.first; top = v nls.top; next = v nls.next }
  | Predicate (name, params) -> Predicate (name, List.map v params)
  | IntEq (lhs, value) -> IntEq (v lhs, value)
  | Ref (src, target) -> Ref (v src, v target)

let substitute (f : t) ~(var : var) ~(by : var) : t =
  List.map (subsitute_in_atom var by) f

let substitute_by_fresh (var : var) : t -> t =
  substitute ~var ~by:(mk_fresh_var_from var)

let swap_vars (var1 : var) (var2 : var) (f : t) =
  let tmp_name = SL.Variable.mk "__tmp_var" SL.Sort.loc_nil in
  f
  |> substitute ~var:var1 ~by:tmp_name
  |> substitute ~var:var2 ~by:var1
  |> substitute ~var:tmp_name ~by:var2

(** sets the names of fresh variables to a sequence of [!0], [!1], ... *)
let standardize_fresh_var_names (f : t) : t =
  let vars = get_fresh_vars f |> List.sort_uniq SL.Variable.compare in
  let names =
    List.mapi
      (fun idx var ->
        SL.Variable.mk ("!" ^ string_of_int idx) (SL.Variable.get_sort var))
      vars
  in
  List.fold_left2 (fun f var by -> substitute ~var ~by f) f vars names

(** Atoms *)

let add_atom (atom : atom) (f : t) : t = atom :: f

let remove_atom (atom : atom) (f : t) : t =
  BatList.remove_if (equal_atom atom) f

(** Equivalence classes *)

let get_equiv_classes : t -> var list list =
  List.filter_map (function Eq list -> Some list | _ -> None)

let find_equiv_class (var : var) (f : t) : var list option =
  f |> get_equiv_classes |> List.filter (BatList.mem_cmp SL.Variable.compare var) |> function
  | [] -> None
  | xs -> Some (SL.Variable.MonoList.unique @@ List.concat xs)

let map_equiv_classes (fn : var list -> var list) : t -> t =
  List.map (function Eq vars -> Eq (fn vars) | other -> other)

let add_equiv_class (equiv_class : var list) (f : t) =
  add_atom (Eq equiv_class) f

let remove_equiv_class (equiv_class : var list) (f : t) =
  remove_atom (Eq equiv_class) f

let is_eq (lhs : var) (rhs : var) (f : t) : bool =
  if SL.Variable.equal lhs rhs then true
  else
    f |> find_equiv_class lhs
    |> Option.map (List.exists (SL.Variable.equal rhs))
    |> Option.value ~default:false

(** Spatial atoms *)

let is_spatial_atom : atom -> bool = function
  | PointsTo _ | LS _ | DLS _ | NLS _ | Predicate _ -> true
  | _ -> false

let get_spatial_atoms : t -> t = List.filter is_spatial_atom

let is_spatial_source (src : var) : atom -> bool = function
  | PointsTo (var, _) -> SL.Variable.equal src var
  | LS ls -> SL.Variable.equal ls.first src
  | DLS dls -> SL.Variable.equal dls.first src || SL.Variable.equal dls.last src
  | NLS nls -> SL.Variable.equal nls.first src
  | Predicate (_, x :: _) ->
      SL.Variable.equal x src (* TODO: make sure that x is always root *)
  | _ -> false

let is_spatial_source_first (src : var) : atom -> bool = function
  | PointsTo (var, _) -> SL.Variable.equal src  var
  | LS ls -> SL.Variable.equal ls.first src
  | DLS dls -> SL.Variable.equal dls.first src
  | NLS nls -> SL.Variable.equal nls.first src
  | Predicate (_, x :: _) ->
      SL.Variable.equal x src (* TODO: make sure that x is always root *)
  | _ -> false

let make_var_explicit_src (var : var) (f : t) : t =
  find_equiv_class var f |> function
  | Some equiv_class -> (
      let current_src =
        List.find_opt
          (fun src -> List.exists (is_spatial_source src) f)
          equiv_class
      in
      match current_src with
      | Some current_src ->
          let spatial_atoms, rest = List.partition is_spatial_atom f in
          (* swap vars only in spatial atoms to not break Ref atoms *)
          swap_vars current_src var spatial_atoms @ rest
      | None -> f)
  | None -> f

let get_spatial_atom_from_opt (src : var) (f : t) : atom option =
  match find_equiv_class src f with
  | None -> List.find_opt (fun atom -> is_spatial_source src atom) f
  | Some cls ->
      List.find_opt
        (fun atom -> List.exists (fun v -> is_spatial_source v atom) cls)
        f

let get_spatial_atom_from_first_opt (src : var) (f : t) : atom option =
  f |> make_var_explicit_src src |> List.find_opt (is_spatial_source_first src)

let get_spatial_atom_from (src : var) (f : t) : atom =
  get_spatial_atom_from_opt src f |> function
  | Some atom -> atom
  | None -> report_bug @@ Invalid_deref (src, f)

let get_target_of_atom (field : Types.field_type) (atom : atom) : var =
  match (atom, field) with
  | PointsTo (_, LS_t (_, next)), Next -> next
  | PointsTo (_, DLS_t (_, next, _)), Next -> next
  | PointsTo (_, DLS_t (_, _, prev)), Prev -> prev
  | PointsTo (_, NLS_t (_, top, _)), Top -> top
  | PointsTo (_, NLS_t (_, _, next)), Next -> next
  | PointsTo (_, Generic target), Other field -> List.assoc field target
  | LS ls, Next -> ls.next
  | DLS dls, Next -> dls.next
  | DLS dls, Prev -> dls.prev
  | NLS nls, Top -> nls.top
  | NLS nls, Next -> nls.next
  | _ -> assert false

let get_targets_of_atom : atom -> var list = function
  | PointsTo (_, LS_t (_, next)) -> [ next ]
  | PointsTo (_, DLS_t (_, next, prev)) -> [ next; prev ]
  | PointsTo (_, NLS_t (_, top, next)) -> [ top; next ]
  | PointsTo (_, Generic vars) -> List.map snd vars
  | LS ls -> [ ls.next ]
  | DLS dls -> [ dls.prev; dls.next ]
  | NLS nls -> [ nls.top; nls.next ]
  | Predicate (_, xs) -> xs
  | _ -> assert false

let is_spatial_target (target : var) (f : t) : bool =
  f |> get_spatial_atoms
  |> List.exists (fun atom ->
      get_targets_of_atom atom |> List.exists (fun var -> is_eq target var f))

let get_spatial_target (src : var) (field : Types.field_type) (f : t) : var =
  get_spatial_atom_from_opt src f |> function
  | Some var -> get_target_of_atom field var
  | None -> report_bug @@ Invalid_deref (src, f)

let get_spatial_target_opt (src : var) (field : Types.field_type) (f : t) :
    var option =
  get_spatial_atom_from_opt src f |> Option.map (get_target_of_atom field)

let remove_spatial_from (src : var) (f : t) : t =
  let f = make_var_explicit_src src f in
  get_spatial_atom_from_opt src f |> function
  | Some original_atom -> remove_atom original_atom f
  | None -> f

let change_pto_target (src : var) (field : Types.field_type) (new_target : var)
    (f : t) : t =
  let f = make_var_explicit_src src f in
  let old_struct =
    match get_spatial_atom_from src f with
    | PointsTo (_, old_struct) -> old_struct
    | _ -> assert false
  in
  let new_struct =
    match (field, old_struct) with
    | Next, LS_t (info, _) -> LS_t (info, new_target)
    | Next, DLS_t (info, _, prev) -> DLS_t (info, new_target, prev)
    | Next, NLS_t (info, top, _) -> NLS_t (info, top, new_target)
    | Prev, DLS_t (info, next, _) -> DLS_t (info, next, new_target)
    | Top, NLS_t (info, _, next) -> NLS_t (info, new_target, next)
    | Other field, Generic vars ->
        let matches = ref 0 in
        let values =
          (List.map
             (fun ((field', _) as old) ->
               if String.equal field field' then
                 let _ = incr matches in
                 (field', new_target)
               else old)
          vars)
        in
        (match !matches with
        | 1 -> Generic values
        | 0 -> Common.fail "Cannot find field %s among %s"
                 field (String.concat ", " @@ List.map fst vars)
        | _ -> Common.fail "Multiple matches of field %s among %s"
                 field (String.concat ", " @@ List.map fst vars)
        )
    | field, old_struct ->
        Self.abort "Field %a is not compatible with struct %a"
          Types.pp_field_type field pp_pto_target old_struct
  in
  f |> remove_spatial_from src |> add_atom (PointsTo (src, new_struct))

let get_spatial_atom_min_length : atom -> int = function
  | LS ls -> ls.min_len
  | DLS dls -> dls.min_len
  | NLS nls -> nls.min_len
  | PointsTo _ -> 1
  | _ -> assert false

let assert_allocated (var : var) (f : t) : unit =
  ignore @@ get_spatial_atom_from var f

let pto_to_list : atom -> atom = function
  | PointsTo (first, LS_t (info, next)) -> LS { info; first; next; min_len = 1 }
  | PointsTo (src, DLS_t (info, next, prev)) ->
      DLS { info; first = src; last = src; next; prev; min_len = 1 }
  | PointsTo (first, NLS_t (info, top, next)) ->
      NLS { info; first; top; next; min_len = 1 }
  | other -> other

let drop_freed f =
  List.filter (function Freed _ -> false | _ -> true) f

(** Pure atoms *)

let add_eq (lhs : var) (rhs : var) (f : t) : t =
  let lhs_class = find_equiv_class lhs f in
  let rhs_class = find_equiv_class rhs f in

  (* Two variables are compatible when they have exactly the same sort.
     When one of them is nil, we cannot merge their classes. *)
  let are_compatible =
    Sort.equal (SL.Variable.get_sort lhs) (SL.Variable.get_sort rhs)
  in

  match (lhs_class, rhs_class) with
  (* both variables are already in the same equiv class - do nothing *)
  | Some lhs_class, Some rhs_class when SL.Variable.MonoList.equal lhs_class rhs_class -> f
  (* each variable is already in a different equiv class - merge classes *)
  | Some lhs_class, Some rhs_class when are_compatible ->
      f
      |> remove_equiv_class lhs_class
      |> remove_equiv_class rhs_class
      |> add_equiv_class (lhs_class @ rhs_class)
  (* one of the variables is in no existing class - add it to the existing one *)
  | Some lhs_class, None when are_compatible ->
      f |> remove_equiv_class lhs_class |> add_equiv_class (rhs :: lhs_class)
  | None, Some rhs_class when are_compatible ->
      f |> remove_equiv_class rhs_class |> add_equiv_class (lhs :: rhs_class)
  (* no variable is in an existing class - create a new class *)
  | _ -> f |> add_equiv_class [ lhs; rhs ]

let add_distinct (lhs : var) (rhs : var) (f : t) : t =
  let try_increase_bound lhs rhs =
    let f = make_var_explicit_src lhs f in
    let eq a b = is_eq a b f in
    match get_spatial_atom_from_opt lhs f with
    | Some (LS ls) when ls.min_len = 0 && eq ls.next rhs ->
        Some (f |> remove_atom (LS ls) |> add_atom (LS { ls with min_len = 1 }))
    (* first != last means length at least 2 *)
    | Some (DLS dls) when dls.min_len < 2 && eq dls.first lhs && eq dls.last rhs
      ->
        Some
          (f |> remove_atom (DLS dls) |> add_atom (DLS { dls with min_len = 2 }))
    (* first != next means length at least 1 *)
    | Some (DLS dls) when dls.min_len = 0 && eq dls.first lhs && eq dls.next rhs
      ->
        Some
          (f |> remove_atom (DLS dls) |> add_atom (DLS { dls with min_len = 1 }))
    (* last != prev means length at least 1 *)
    | Some (DLS dls) when dls.min_len = 0 && eq dls.last lhs && eq dls.prev rhs
      ->
        Some
          (f |> remove_atom (DLS dls) |> add_atom (DLS { dls with min_len = 1 }))
    | Some (NLS nls) when nls.min_len = 0 && eq nls.top rhs ->
        Some
          (f |> remove_atom (NLS nls) |> add_atom (NLS { nls with min_len = 1 }))
    | _ -> None
  in

  match (try_increase_bound lhs rhs, try_increase_bound rhs lhs) with
  | Some f, _ -> f
  | _, Some f -> f
  | _ -> f |> add_atom (Distinct (lhs, rhs))

(** Stack pointers *)

let get_ref_opt (var : var) (f : t) : var option =
  let eq_class = Option.value ~default:[ var ] @@ find_equiv_class var f in
  List.find_map
    (function
      | Ref (src, target) when SL.Variable.MonoList.mem src eq_class ->
          Some target
      | _ -> None)
    f

let get_ref (src : var) (f : t) : var =
  get_ref_opt src f |> function
  | Some target -> target
  | None -> report_bug @@ Invalid_deref (src, f)

let update_ref (var : var) (target : var) (f : t) : t =
  if get_ref_opt var f |> Option.is_some then
    List.map
      (function
        | Ref (src, _) when SL.Variable.equal src var -> Ref (src, target)
        | a -> a)
      f
  else add_atom (Ref (var, target)) f

(** Integers *)

let get_int_val_opt (var : var) : t -> int option =
  List.find_map (function
    | IntEq (v, value) when SL.Variable.equal var v -> Some value
    | _ -> None)

let get_int_val (var : var) (f : t) : int = get_int_val_opt var f |> Option.get

let remove_int_val (var : var) : t -> t =
  List.filter (function IntEq (v, _) -> var <> v | _ -> true)

let update_int_eq (var : var) (value : int) (f : t) : t =
  match get_int_val_opt var f with
  | _ when not @@ Config.Int_domain.get () -> f
  | Some _ ->
      List.map
        (function IntEq (v, _) when SL.Variable.equal var v -> IntEq (v, value) | a -> a)
        f
  | None -> add_atom (IntEq (var, value)) f

(** Reachability *)

let rec split_by_reachability_from ((spatial, rest) : t * t) (src : var) : t * t
    =
  let rest = make_var_explicit_src src rest in
  (get_spatial_atom_from_opt src rest, get_ref_opt src rest) |> function
  | Some atom, _ ->
      let targets = get_targets_of_atom atom in
      List.fold_left split_by_reachability_from
        (atom :: spatial, remove_atom atom rest)
        targets
  | _, Some target ->
      let atom = Ref (src, target) in
      split_by_reachability_from (atom :: spatial, remove_atom atom rest) target
  | _ -> (spatial, rest)

(** Splits a formula into a reachable and an unreachable subformula by the
    reachability from a set of variables *)
let split_by_reachability (vars : var list) (f : t) : t * t =
  let reachable_spatials, rest =
    List.fold_left split_by_reachability_from ([], f) vars
  in

  let globals = get_vars f |> List.filter GlobalInfo.is_global in
  (* always include the function args and nil so that they remain in equiv classes *)
  let reachable_vars = (nil :: vars) @ globals @ get_vars reachable_spatials in

  let reachable_equiv_classes =
    rest |> get_equiv_classes
    |> List.filter
         (List.exists (fun var -> SL.Variable.MonoList.mem var reachable_vars))
    |> List.map (fun cls -> Eq cls)
  in

  let other_reachable_atoms =
    List.filter
      (function
        | Distinct (lhs, rhs) ->
            SL.Variable.MonoList.mem lhs reachable_vars
            && SL.Variable.MonoList.mem rhs reachable_vars
        | Freed var | IntEq (var, _) | Ref (var, _) ->
            SL.Variable.MonoList.mem var reachable_vars
        | _ -> false)
      rest
  in

  let reachable =
    reachable_equiv_classes @ reachable_spatials @ other_reachable_atoms
  in
  let unreachable =
    List.filter
      (fun atom -> not @@ BatList.mem_cmp compare_atom atom reachable)
      rest
  in
  (reachable, unreachable)

(** Miscellaneous *)

(** Counts the occurrences of a variable in spatial atoms and equalities,
    [Distinct] and [Freed] atoms are ignored *)
let count_relevant_occurences (var : var) (f : t) : int =
  f
  |> List.filter (function Distinct _ | Freed _ -> false | _ -> true)
  |> get_vars |> Common.list_count SL.Variable.equal var

(** Converts a formula into a canonical form by sorting variables and atoms *)
let canonicalize ?(rename_fresh = true) (f : t) : t =
  let c = SL.Variable.compare in
  let vars = f |> get_vars |> List.sort_uniq c in
  let standardize_fresh_var_names =
    if rename_fresh then standardize_fresh_var_names else Fun.id
  in

  List.fold_left (fun f var -> make_var_explicit_src var f) f vars
  |> List.map (function
    | Eq vars -> Eq (List.sort_uniq c vars)
    | Distinct (lhs, rhs) ->
        if c lhs rhs > 0 then Distinct (lhs, rhs) else Distinct (rhs, lhs)
    | atom -> atom)
  |> List.sort_uniq compare_atom
  |> standardize_fresh_var_names

let canonicalize_state ?(rename_fresh = true) (state : state) : state =
  state |> List.map (canonicalize ~rename_fresh) |> List.sort_uniq compare

let bound_of_atom (with_ptos : bool) : atom -> int = function
  | LS { min_len; _ } | DLS { min_len; _ } | NLS { min_len; _ } -> min_len
  | PointsTo _ when with_ptos -> 1
  | _ -> 0

let sum_of_bounds (with_ptos : bool) (f : t) : int =
  let result =
    f |> List.map (bound_of_atom with_ptos) |> List.fold_left ( + ) 0
  in
  if List.exists (function LS _ | DLS _ | NLS _ -> true | _ -> false) f then
    result - 1
  else result

(** Sorts two formulas so that it is possible that the entailment of these
    formulas will hold *)
let compare_bounds (lhs : t) (rhs : t) : int =
  let with_ptos = sum_of_bounds true lhs - sum_of_bounds true rhs in
  let without_ptos = sum_of_bounds false lhs - sum_of_bounds false rhs in
  if with_ptos = 0 then without_ptos else with_ptos
