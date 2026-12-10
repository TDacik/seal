open Astral
open CorrectnessWitness
open Invariant

let witness = ref CorrectnessWitness.empty

let register_predicates w =
  List.iter Astral.GlobalSID.register_user_defined w.predicates

let set w =
  register_predicates w;
  witness := w

let check_predicate pred =
  if InductiveDefinition.is_unsat pred then
    Config.Self.warning "Predicate %s is not satisfiable" pred.name
  else ()

let check_invariant _ invariant =
  if invariant.kind = LoopInvariant && not @@ Common.is_loop invariant.stmt then
    let msg = Format.asprintf "Loop invariant at line %d is not at loop head" (Invariant.get_line invariant) in
    raise @@ Exceptions.WitnessSyntaxError msg

let check () =
  List.iter check_predicate !witness.predicates;
  InvariantMap.iter check_invariant !witness.invariants

let get_loop_invariant stmt =
  let line = Common.stmt_line stmt in
  InvariantMap.find_opt line !witness.invariants

let get_location_invariant stmt =
  let line = Common.stmt_line stmt in
  InvariantMap.find_opt line !witness.invariants
