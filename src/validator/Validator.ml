(** Validator's entry point. *)

open Config
open Astral

(** Verdicts *)
let success = "Witness validated"

let reject = "Witness rejected"
let unknown = "Validation inconclusive"
let error = "Witness has errors"

exception DryRun

let print_result () =
  match Config.Validator.Strategy.get () with
  | `Verify -> Self.result "%s" success
  | `Refute -> Self.result "%s" unknown

let print_rejection bug_type pos =
  Self.result ~source:pos "%a" Formula.pp_bug_type bug_type;
  match Config.Validator.Strategy.get () with
  | `Verify -> Self.result "%s" unknown
  | `Refute -> Self.result "%s" reject

let print_not_invariant state invariant =
  let open CorrectnessWitness.Invariant in
  let invariant_status, verdict = match Config.Validator.Strategy.get () with
    | `Verify -> "may not be", unknown
    | `Refute -> "is not", reject
  in
  Self.result "Formula provided for line %d %s an invariant:" (Common.stmt_line invariant.stmt) invariant_status;
  Self.result "%s" (SL.show invariant.content);
  Self.debug "State is:\n%a" Formula.pp_state state;
  Self.result "%s" verdict

let run_validation witness_path =
  Self.debug "Validating witness %a" Filepath.pretty_rel witness_path;
  let file = Ast.get () in

  let w =
    YamlParser.parse @@ Format.asprintf "%a" Filepath.pretty_abs witness_path
  in
  Self.debug "Input witness:\n%a" CorrectnessWitness.pp w;
  GlobalWitness.set w;
  GlobalWitness.check ();

  if Validator.DryRun.get () then raise DryRun else Verifier.run_analysis ();
  print_result ()

let validate witness_path =
  try run_validation witness_path
  with e -> (
    match e with
    | Exceptions.MissingInvariant line ->
        Self.result "Invariant is missing for line %d" line;
        Self.result "%s" unknown
    | Exceptions.NotInvariant (state, invariant) ->
       print_not_invariant state invariant
    | Exceptions.UnknownVariable (invariant, name) ->
        Self.abort
          "Error when parsing invariant for line %d: %s: Variable %s does not \
           exist in the current context"
          invariant.location invariant.raw_content name
    | Exceptions.SyntaxError expr ->
        Self.debug "Expression: %s" expr;
        Self.abort "Syntax error when parsing expression"
    | Exceptions.WitnessSyntaxError msg ->
        Self.abort "Witness error: %s" msg
    | Exceptions.Unsupported msg ->
        Self.not_yet_implemented "%s" msg
    | Formula.Bug (bug_type, pos) ->
        print_rejection bug_type pos
    | DryRun -> Self.result "%s (dry run)" unknown
    | e ->
        let backtrace = Printexc.get_backtrace () in
        Common.warning "BACKTRACE: \n%s" backtrace;
        raise e)
