(** This module contains the definitions of the command-line parameters *)

open Astral

module Self = Plugin.Register (struct
  let name = "SEAL Static Analyzer"
  let shortname = "seal"
  let help = "Static analysis using separation logic"
end)

module Enable_analysis = Self.False (struct
  let option_name = "-seal"
  let help = "Run analysis"
end)

module Dump_queries = Self.False (struct
  let option_name = "-seal-dump-queries"
  let help = "Dump Astral queries to 'astral_queries' directory."
end)

module Abstraction = struct
  include Self.Enum (struct
    let option_name = "-seal-abstraction"
    let help = "TODO"

    type t = [ `None | `Builtin | `Synthesis ]

    let default = `Builtin
    let values = [ (`Builtin, "builtin"); (`Synthesis, "synthesis"); (`None, "none") ]
  end)

  let is_builtin () = get () = `Builtin
end

module Edge_abstraction = Self.False (struct
  let option_name = "-seal-edge-abstraction"

  let help =
    "Do abstraction on every edge between stmts (default: abstraction is done \
     on loop return)"
end)

module Edge_deduplication = Self.True (struct
  let option_name = "-seal-edge-deduplication"

  let help =
    "Deduplicate states using join (entailments) on every edge between stmts"
end)

module Backend_solver = Self.Enum (struct
  let option_name = "-seal-backend-solver"
  let help = "Which solver should be used by Astral, default: Auto"

  type t = AstralConfig.Backend.t

  let default = `Bitwuzla
  let values = AstralConfig.Backend.values_with_names
end)

module Astral_mode = Self.Enum (struct
  let option_name = "-seal-astral-mode"

  let help =
    "Old == builtin predicate encoding, New == user defined predicates \
     (default)"

  type t = [ `Old | `New | `New2 ]

  let default = `New2
  let values = [ (`Old, "old"); (`New, "new"); (`New2, "new2") ]
end)

module Astral_encoding = Self.Enum (struct
  let option_name = "-seal-astral-encoding"
  let help = "Which location encoding should Astral use, default: Bitvectors"

  type t = AstralConfig.Encoding.t

  let default = `Bitvectors
  let values = AstralConfig.Encoding.values_with_names
end)

module Print_sort = Self.False (struct
  let option_name = "-seal-print-sort"
  let help = "Print sort of variables along with their names"
end)

module Simple_join = Self.True (struct
  let option_name = "-seal-simple-join"
  let help = "Compute join of states using entailment on single formulas"
end)

module Astral_debug = Self.False (struct
  let option_name = "-seal-astral-debug"
  let help = "Print info about queries to Astral"
end)

module Svcomp_mode = Self.False (struct
  let option_name = "-seal-svcomp-mode"

  let help =
    "SV-COMP exit functions are treated as exits, allocations are infallible"
end)

module Max_loop_cycles = Self.Int (struct
  let option_name = "-seal-max-loop-cycles"

  let help =
    "If set, the analysis will traverse loops only N times (default: disabled)"

  let arg_name = "N"
  let default = -1
end)

module Catch_exceptions = Self.True (struct
  let option_name = "-seal-catch-exceptions"

  let help =
    "Catch and print exceptions in main function (disable for benchmarks)"
end)

module Int_domain = Self.True (struct
  let option_name = "-seal-int-domain"
  let help = "Enable tracking integer values in analysis"
end)

module Max_int_value = Self.Int (struct
  let option_name = "-seal-max-int"
  let default = 5
  let arg_name = "N"

  let help =
    Format.sprintf "Represent only integers within range [-N, N] (default: %i)"
      default
end)

module Check_memcleanup = Self.False (struct
  let option_name = "-seal-memcleanup"

  let help =
    "Report memory leaks for blocks that remain reachable but are not \
     explicitly freed when program terminates."
end)

module Specification = struct
  include Self.Enum (struct
    let option_name = "-seal-check"
    let help = "Property to be checked (default all supported)"
    type t = [ `All | `MemSafety | `MemCleanup | `Assertions ]
    let default = `All
    let values = [
      (`All, "all");
      (`MemSafety, "mem-safety");
      (`MemCleanup, "mem-cleanup");
      (`Assertions, "assertions")
    ]
  end)

  let check_assertions () = match get () with
    | `All | `Assertions -> true
    | _ -> false

  let check_memcleanup () = match get () with
    | `All | `MemCleanup -> true
    | _ -> Check_memcleanup.get ()

end

module Output_witness = Self.Filepath (struct
  let option_name = "-seal-witness"
  let help = "Generate witness"
  let arg_name = "path"
  let existence = Frama_c_kernel.Filepath.Indifferent
  let file_kind = "yml"
end)

module Popper_path = Self.Filepath (struct
  let option_name = "-seal-popper-path"
  let help = ""
  let arg_name = "path"
  let existence = Frama_c_kernel.Filepath.Must_exist
  let file_kind = ""
end)


module Print_version = Self.False (struct
  let option_name = "-seal-version"
  let help = "Print version and exit"
end)

(** Witness validation *)
module Validator = struct
  let group = Self.add_group "Witness validation"
  let () = Parameter_customize.set_group group

  module DryRun = Self.False (struct
    let option_name = "-seal-validator-dry-run"
    let help = "Parse the witness only"
  end)

  let () = Parameter_customize.set_group group

  module Input = Self.Filepath (struct
    let option_name = "-seal-validate-witness"
    let help = "Validate memory safety correctness witness in format 2.2"
    let arg_name = "path"
    let existence = Frama_c_kernel.Filepath.Must_exist
    let file_kind = "yml"
  end)

  let () = Parameter_customize.set_group group

  module Strategy = Self.Enum (struct
    let option_name = "-seal-validation-mode"
    let help = ""
    type t = [`Verify | `Refute]
    let default = `Verify
    let values = [(`Verify, "verify"); (`Refute, "refute")]
  end)

  module EntailmentStrategy = Self.Enum (struct
    let option_name = "-seal-validator-entailment"
    let help = "Parse the witness only"

    type t = [ `Precise | `TryApproximate | `ApproximateOnly ]

    let default = `TryApproximate

    let values =
      [
        (`Precise, "precise");
        (`TryApproximate, "try-approx");
        (`ApproximateOnly, "approx");
      ]
  end)

  let is_enabled () = not @@ Input.is_default ()
end
