(* TODO: handle width properly *)

open Astral

let integer ?(width=32) (x : Z.t) =
  if Z.fits_nativeint x then
    let x = Z.to_int x in
    SMT.of_constant @@ Constant.mk_bitvector_of_int x ~width
  else Common.unsupported "Too large constant: %s" (Z.to_string x)
