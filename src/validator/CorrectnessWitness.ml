open Astral

type invariant_kind =
  | LoopInvariant
  | LocationInvariant

let show_kind = function
  | LoopInvariant -> "loop-invariant"
  | LocationInvariant -> "location-invariant"

module RawInvariant = struct
  type t = {
    kind : invariant_kind;
    location : int; (*TODO: Cil_types.location*)
    raw_content : string;
    should_be_inductive : bool;
  }
end

module Invariant = struct
  type t = {
    kind : invariant_kind;
    stmt : Cil_types.stmt;
    raw_content : string;
    should_be_inductive : bool;
    content : SL.t;
  }

  let show self =
    match SL.view self.content with
    | Or psis ->
        List.map (fun psi -> Format.asprintf "    -> %s" (SL.show psi)) psis
        |> String.concat "\n"
    | _ ->
        List.map
          (fun psi -> Format.asprintf "    -> %s" (SL.show psi))
          [ self.content ]
        |> String.concat "\n"

  let get_line invariant =
    Common.stmt_line invariant.stmt

end

module InvariantMap = struct
  open Invariant
  include Map.Make (Int)

  let show self =
    bindings self
    |> List.map (fun (line, invariant) ->
        Format.asprintf " - line %d (%a) (%s):\n %s" line Common.pretty_stmt_loc invariant.stmt (show_kind invariant.kind) (Invariant.show invariant))
    |> String.concat "\n"
end

module Contract = struct
  type t = {
    pre_condition: SL.t;
    post_condition: SL.t;
    raw_pre_condition : string;
    raw_post_condition : string;
  }

  let show c = Format.asprintf "    Pre: %s\n    Post: %s" (SL.show c.pre_condition) (SL.show c.post_condition)

end

module ContractMap = struct
  open Contract
  include Map.Make (String)

  let show self =
    bindings self
    |> List.map (fun (fn, contract) ->
        Format.asprintf " - function %s:\n%s\n" fn (Contract.show contract))
    |> String.concat "\n"
end


type witness = {
  (*input_file : string;
  input_file_hash : string;*)
  predicates : InductiveDefinition.t list;
  invariants : Invariant.t InvariantMap.t;
  contracts : Contract.t ContractMap.t;
}

let empty = { predicates = []; invariants = InvariantMap.empty; contracts = ContractMap.empty }

let pp fmt witness =
  Format.fprintf fmt "@[<v>Predicates:@,";
  List.iter (fun id -> InductiveDefinition.pp fmt id) witness.predicates;
  Format.fprintf fmt "@,\nInvariants:\n@,%s@]"
    (InvariantMap.show witness.invariants);
  Format.fprintf fmt "@,\nContracts:\n@,%s@]"
    (ContractMap.show witness.contracts)

