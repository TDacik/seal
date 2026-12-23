(* TODO: handle width properly *)

open Cil_types
open Cil_datatype

open Astral

let integer ?(width=32) (x : Z.t) =
  if Z.fits_nativeint x then
    let x = Z.to_int x in
    SMT.of_constant @@ Constant.mk_bitvector_of_int x ~width
  else Common.unsupported "Too large constant: %s" (Z.to_string x)

(** Memory model *)

(** Encoding of C type as an Astral sort. *)
let rec encode_ctype typ =
  match (Ast_types.unroll_deep typ).tnode with
  | TInt _ -> Sort.mk_bitvector @@ Cil.bitsSizeOf typ
  | TPtr {tnode = TVoid; _} -> Sort.loc_nil
  | TPtr {tnode = TComp structure; _} -> Sort.mk_loc ("Ptr_" ^ structure.cname)
  | TPtr t -> Sort.mk_loc ("Ptr_" ^ Sort.name @@ encode_ctype t)
  | TVoid -> Common.unsupported "void type"
  | TFloat _ -> Common.unsupported "float type"
  | TArray _ -> Common.unsupported "array type: %a" Cil_printer.pp_typ typ
  | TFun _ -> assert false
  | TNamed _ -> assert false
  | TEnum enum -> Sort.mk_bitvector @@ Cil.bitsSizeOfInt enum.ekind
  | TComp _ ->
      if Cil.isCompleteType typ
      then Config.Self.fatal "Comp: %a" Cil_printer.pp_typ typ
      else assert false
  | TBuiltin_va_list ->
      Config.Self.abort "Builtin_va_list: %a" Cil_printer.pp_typ typ

let encode_field field =
  let name = field.fname in
  let sort = encode_ctype field.ftype in
  MemoryModel.Field.mk name sort

(** API *)
let ctype = encode_ctype
let field = encode_field
