open Cil
open Cil_types
open Astral
open Config

(** This module implements the analysis of C types that determines, which list
    types they represent *)

(** Classification of structs *)
type struct_type =
  | Sll of AbstractionHint.sll_info
  | Dll of AbstractionHint.dll_info
  | Nl of AbstractionHint.nll_info
  | Struct of compinfo

let rec pp_struct_type fmt stype =
  let open Cil_printer in
  match stype with
  | Sll { compinfo; next_field } ->
      Format.fprintf fmt "%a[%a]" Cil_printer.pp_compinfo compinfo pp_field
        next_field
  | Dll { compinfo; next_field; prev_field } ->
      Format.fprintf fmt "%a[%a, %a]" Cil_printer.pp_compinfo compinfo pp_field
        next_field pp_field prev_field
  | Nl { compinfo; top_field; down_field; sll_info } ->
      Format.fprintf fmt "%a[%a, %a, %a]" Cil_printer.pp_compinfo compinfo
        pp_field top_field pp_field down_field pp_struct_type (Sll sll_info)
  | Struct compinfo -> Format.fprintf fmt "%a" Cil_printer.pp_compinfo compinfo

let pp_typ_node fmt tnode = Cil_printer.pp_typ fmt { tnode; tattr = [] }

let is_relevant_type (typ : typ) : bool =
  match Ast_types.unroll_deep_node typ with
  | TPtr {tnode = TFun _; _} -> false
  | TPtr _ -> true
  | _ -> false

let is_relevant_var (var : varinfo) = is_relevant_type var.vtype

let get_struct_pointer_fields (structure : compinfo) : fieldinfo list =
  structure.cfields |> Option.get
  |> List.filter (fun field -> is_relevant_type field.ftype)

let rec get_self_and_sll_fields (structure : compinfo) :
    fieldinfo list * (fieldinfo * AbstractionHint.sll_info) list =
  let self_pointers, other_pointers =
    structure |> get_struct_pointer_fields
    |> List.partition (fun field ->
        match Ast_types.unroll_deep_node field.ftype with
        | TPtr { tnode = TComp target_struct; _ } ->
            target_struct.ckey = structure.ckey
        | _ -> false)
  in
  let sll_pointers =
    List.filter_map
      (fun field ->
        match Ast_types.unroll_deep_node field.ftype with
        | TPtr { tnode = TComp structure; _ } -> (
            match get_struct_type structure with
            | Sll sll_info -> Some (field, sll_info)
            | _ -> None)
        | _ -> None)
      other_pointers
  in
  (self_pointers, sll_pointers)

(** Determines, which list type a structure represents based on its fields *)
and get_struct_type (compinfo : compinfo) : struct_type =
  let self_pointers, sll_pointers = get_self_and_sll_fields compinfo in

  match (self_pointers, sll_pointers) with
  | _ when (Config.Validator.is_enabled ())
      || not @@ Config.Abstraction.is_builtin () -> Struct compinfo
  | [next_field], [] -> Sll {compinfo; next_field}
  | [top_field], [(down_field, sll_info)] -> Nl {compinfo; top_field; down_field; sll_info}
  | [next_field; prev_field], [] -> Dll {compinfo; next_field; prev_field}
  | _ -> Struct compinfo

module HT = Cil_datatype.Typ.Hashtbl

let type_info : (Sort.t * MemoryModel.StructDef.t) HT.t =
  HT.create 113

let structures : struct_type list ref = ref []

(** Convert C type to Astral sort. *)

let c_struct_to_astral structure =
  let c_fields = Option.get structure.cfields in
  let fields = List.map Encoding.field c_fields in
  MemoryModel.StructDef.mk structure.cname fields

let ghost_wrapper_field_name sort =
  Format.asprintf "%s_next" (Sort.name sort)

let atomic_type_struct sort =
  let field_name = ghost_wrapper_field_name sort in
  MemoryModel.StructDef.lift_sort ~field_name sort

let c_atomic_type_to_astral_struct typ =
  let sort = Encoding.ctype typ in
  atomic_type_struct sort

let missing_fields typ def =
  let heap_sort = Solver.get_heap_sort (Option.get !Common.solver) in
  let missing =
    MemoryModel.StructDef.get_fields def
    |> List.filter (fun field ->
           let sort = MemoryModel.Field.get_sort field in
           Sort.is_loc sort && not (HeapSort.is_loc_sort heap_sort sort))
  in
  match (Ast_types.unroll_deep typ).tnode with
  | TPtr { tnode = TComp structure; _ } ->
      Option.get structure.cfields
      |> List.filter (fun (cfield : fieldinfo) ->
             List.exists
               (fun field -> MemoryModel.Field.get_name field = cfield.fname)
               missing)
      |> List.map (fun (cfield : fieldinfo) -> cfield.ftype)
  | TPtr t when not (List.is_empty missing) -> [ t ]
  | _ -> []


let rec get_type_info typ =
  let default_sort = Encoding.ctype typ in
  let sort, struct_def =
    match (Ast_types.unroll_deep typ).tnode with
    | TPtr { tnode = TVoid; _ } -> (default_sort, None)
    | TPtr { tnode = TComp structure; _ } ->
      structures := get_struct_type structure :: !structures;
      (default_sort, Option.some @@ c_struct_to_astral structure)
    | TPtr t -> (default_sort, Option.some @@ c_atomic_type_to_astral_struct t)
    | _ -> (default_sort, None)
  in
  let _ = match struct_def with
  | None -> ()
  | Some def ->
      let heap_sort = HeapSort.of_list [(sort, def)] in
      Common.solver := Some (Solver.add_heap_sort heap_sort (Option.get !Common.solver));

      HT.add type_info typ (sort, def);
      (* Register targets of pointer fields recursively *)
      List.iter (fun t -> ignore @@ get_type_info t) (missing_fields typ def)

  in
  (sort, struct_def)

let get_struct_def_aux (sort : Sort.t) : MemoryModel.StructDef.t =
  assert (not @@ Sort.is_nil sort);
  let aux sort =
    let struct_name = String.drop_first 4 @@ Sort.name sort in
    match Globals.Types.find_type Logic_typing.Struct struct_name with
    | { tnode = TComp comp; _ } -> c_struct_to_astral comp
    | ctype -> c_atomic_type_to_astral_struct ctype
  in
  if Sort.is_loc sort
  then aux sort
  else atomic_type_struct sort

let get_struct_def sort =
  try snd @@ Option.get @@ Seq.find (fun (s, _) -> Sort.equal sort s) @@ HT.to_seq_values type_info
  with _ -> get_struct_def_aux sort

let sort_of_type typ =
  if Ast_types.is_void_ptr typ then Sort.loc_nil
  else
    try fst @@ HT.find type_info typ
    with _ ->
      let sort, def = get_type_info typ in
      match def with
      | None -> sort
      | Some def ->
        let heap_sort = HeapSort.of_list [(sort, def)] in
        Common.solver := Some (Solver.add_heap_sort heap_sort (Option.get !Common.solver));
        sort

let is_builtin_type typ =
  match (Ast_types.unroll_deep typ).tnode with
  | TPtr { tnode = TComp structure; _ } ->
    if Config.Validator.is_enabled () || not @@ Config.Abstraction.is_builtin ()
    then false
    else (
          let st = get_struct_type structure in
          match st with
          | Sll _ | Dll _ | Nl _ -> true
          | _ -> false)
  | _ -> false

let get_target_struct_def varinfo =
  sort_of_type varinfo.vtype
  |> get_struct_def
