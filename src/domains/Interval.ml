
type t = Z.t Option.t * Z.t Option.t [@@deriving equal, compare]

let show (min, max) =
  let min = match min with None -> "-inf" | Some x -> Z.to_string x in
  let max = match max with None -> "+inf" | Some x -> Z.to_string x in
  Format.asprintf "[%s, %s]" min max

let join (min1, max1) (min2, max2) =
  (min min1 min2), (max max1 max2)

let widen treshold ((min1, max1) as lhs) ((min2, max2) as rhs) =
  let min, max = join lhs rhs in
  failwith "TODO"

let min = fst

let max = snd

let z_to_bv width =
  let open Astral in
  Option.map (fun z ->
    assert (Z.fits_int z);
    SMT.Bitvector.mk_const_of_int ~width @@ Z.to_int z
  )

(** Translation to SMT *)
let to_smt x interval =
  let open Astral in
  let x = SL.Variable.to_smt x in
  let width = SMT.Bitvector.get_width x in
  let lb = z_to_bv width @@ min interval in
  let ub = z_to_bv width @@ max interval in
  let bound_min = Option.map (fun lb -> SMT.Bitvector.mk_lesser_eq lb x) lb in
  let bound_max = Option.map (fun ub -> SMT.Bitvector.mk_lesser_eq x ub) ub in
  SMT.Boolean.mk_and @@ List.filter_map Fun.id [bound_min; bound_max]
