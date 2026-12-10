open CorrectnessWitness

exception SyntaxError of string
(** Syntax error in witness expression. *)

exception WitnessSyntaxError of string
(** Syntax error outside of expressions. *)

exception MissingInvariant of int
(** Missing invariant for particular line. *)

exception UnknownVariable of RawInvariant.t * string

exception NotInvariant of Formula.state * Invariant.t

exception NotInductive of Invariant.t

exception Unsupported of string
