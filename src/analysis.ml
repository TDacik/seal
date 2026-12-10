open Cil_types
open Common
open Dataflow2

module Self = Config.Self

(** This module contains the implementation of the dataflow analysis, this
    module implements the [Dataflow2.ForwardsTransfer] interface *)

let name = "seal"
let debug = false

type t = Formula.state

let copy state = state
let pretty fmt state = Formula.pp_state fmt state
let var = GlobalInfo.varinfo_to_var

(** this is the transfer function for instructions, we take the instr and
    previous state, and create new state *)
let doInstr _ (instr : instr) (prev_state : t) : t =
  (* this allows Ivette to load the current
     state of analysis (messages, AST properties, etc) *)
  Async.yield ();

  let new_state =
    List.concat_map (Interpretation.interpret_instr instr) prev_state
  in

  Self.debug ~current:true ~dkey:Printing.do_instr
    "previous state:\n%anew state:\n%a" Formula.pp_state prev_state
    Formula.pp_state new_state;
  new_state

let computeFirstPredecessor _ state = state

(** Iterate through all formulas of new_state [phi], and each one that doesn't
    satisfy (phi => old) has to be added to [old]. If old is not changed, None
    is returned. *)
let combinePredecessors stmt ~old:(old_state : t) (new_state : t) : t option =
  Async.yield ();

  let joined_state =
    Simplification.deduplicate_formulas @@ new_state @ old_state
  in

  let comment = Format.asprintf "Join at line %d" (Common.stmt_line stmt) in
  let state_changed joined_state old_state =
    if Config.Simple_join.get () then
      List.for_all
        (fun joined_formula ->
          List.exists
            (fun old_formula ->
              Astral_query.check_entailment ~comment [ joined_formula ] [ old_formula ])
            old_state)
        joined_state
    else Astral_query.check_entailment ~comment joined_state old_state
  in

  if state_changed joined_state old_state then (
    Self.debug ~current:true ~dkey:Printing.combine_predecessors
      "old state:\n%anew state:\n%a<state did not change>" Formula.pp_state
      old_state Formula.pp_state new_state;
    None)
  else (
    Self.debug ~current:true ~dkey:Printing.combine_predecessors
      "old state:\n%anew state:\n%acombined state:\n%a" Formula.pp_state
      old_state Formula.pp_state new_state Formula.pp_state joined_state;
    Some joined_state)

let unknown_condition_reached = ref false

(* Filter the formulas of [state] for each branch to only those,
   which are satisfiable in each of the branches *)
let doGuard stmt (condition : exp) (state : t) : t guardaction * t guardaction =
  Async.yield ();

  let formulas =
    List.concat_map (fun formula -> Interpretation.eval formula condition) state
  in

  let false_f = [] |> Formula.add_distinct Formula.nil Formula.nil in

  let rel exp = Cil.typeOf exp |> Types.is_relevant_type in
  let th, el =
    List.concat_map
      (fun (formula, var) ->
        match condition.enode with
        (* nondeterministic conditions *)
        | _ when Formula.is_eq var Formula.nondet formula ->
            [ (formula, formula) ]
        (* pointer variable conditions *)
        | _ when rel condition ->
            [
              ( Formula.add_distinct var Formula.nil formula,
                Formula.add_eq var Formula.nil formula );
            ]
        (* integer conditions *)
        | _ when Formula.get_int_val_opt var formula |> Option.is_some ->
            if Formula.get_int_val var formula = 0 then [ (false_f, formula) ]
            else [ (formula, false_f) ] (* unknown conditions *)
        (* pointer comparison conditions *)
        | BinOp (((Eq | Ne) as op), lhs, rhs, _) when rel lhs && rel rhs ->
            List.concat_map
              (fun (formula, lhs) ->
                List.map
                  (fun (formula, rhs) ->
                    let eq = Formula.add_eq lhs rhs formula in
                    let ne = Formula.add_distinct lhs rhs formula in
                    if op = Eq then (eq, ne) else (ne, eq))
                  (Interpretation.eval formula rhs))
              (Interpretation.eval formula lhs)
        | _ ->
            Common.warning "unknown condition reached: %a" Printer.pp_exp
              condition;
            unknown_condition_reached := true;
            [ (formula, formula) ])
      formulas
    |> List.split
  in

  let comment = Format.asprintf "Then branch at line %d" (Common.stmt_line stmt) in
  let th = List.filter (Astral_query.check_sat ~comment) th in

  let comment = Format.asprintf "Else branch at line %d" (Common.stmt_line stmt) in
  let el = List.filter (Astral_query.check_sat ~comment) el in

  if List.is_empty th && List.is_empty el then failwith "Both branches dead"
  else ();

  Self.debug ~current:true ~dkey:Printing.do_guard
    "state:\n%athen branch:\n%aelse branch:\n%a" Formula.pp_state state
    Formula.pp_state th Formula.pp_state el;

  let th = if List.is_empty th then GUnreachable else GUse th in
  let el = if List.is_empty el then GUnreachable else GUse el in
  (th, el)

let get_inner_loops (block : block) =
  let loops = ref [] in
  let visitor =
    object
      inherit Cil.nopCilVisitor

      method! vstmt s =
        (match s.skind with Loop _ -> loops := s :: !loops | _ -> ());
        DoChildren
    end
  in
  ignore (Cil.visitCilBlock visitor block);
  !loops

(** Decides whether to stop the analysis *)
let doStmt_verifier (stmt : stmt) (state : t) : t stmtaction =
  let loop_cycles = !Func_call.function_context.loop_cycles in
  Invariants.add stmt state;
  match stmt.skind with
  (* stop when reaching the maximum number of loop
      iterations in underapproximation mode *)
  | Loop (_, block, _, _, _) when Config.Max_loop_cycles.is_set () -> (
      match Hashtbl.find_opt loop_cycles stmt with
      | Some x when x > 0 ->
          Hashtbl.replace loop_cycles stmt (x - 1);
          (* reset counters for all inner loops of the loop we are entering *)
          get_inner_loops block
          |> List.iter (fun key ->
              Common.debug "removing loop %a" Printer.pp_stmt key;
              Hashtbl.remove loop_cycles key);
          SDefault
      | Some _ ->
          warning "Skipping loop cycle";
          SDone
      | None ->
          Hashtbl.replace loop_cycles stmt (Config.Max_loop_cycles.get ());
          SDefault)
  | Instr instr when Config.Svcomp_mode.get () -> (
      match instr with
      | Call (_, Var fn, _, _) ->
          if List.mem fn.vname [ "myexit"; "fail"; "exit" ] then
            SDone
          else SDefault
      | _ -> SDefault)
  | _ -> SDefault

let doStmt_validator (stmt : stmt) (orig_state : t) : t stmtaction =
  let is_first_iteration stmt =
    try Hashtbl.find !Func_call.function_context.loop_cycles stmt == 0
    with Not_found -> true
  in
  match stmt.skind with
  | Loop _ ->
      let line = Common.stmt_line stmt in
      let invariant =
        match GlobalWitness.get_loop_invariant stmt with
        | None -> raise @@ Exceptions.MissingInvariant line
        | Some invariant -> invariant
      in
      let rec invariant_add invariant f =
        match Astral.SL.view invariant with
        | Or psis ->
            Astral.SL.mk_or @@ List.map (fun psi -> invariant_add psi f) psis
        | Exists (xs, body) -> Astral.SL.mk_exists xs @@ invariant_add body f
        | _ -> Astral.SL.mk_star [ invariant; f ]
      in
      if is_first_iteration stmt then (
        Self.debug "Checking invariant %s (%d) [%d]"
          (Astral.SL.show invariant.content)
          line (List.length orig_state);
        let state = List.map Astral_query.convert orig_state in
        let frames, rests =
          List.split @@ List.map (FrameInference.compute stmt) state
        in
        let _ =
          Self.debug ">> Invariant: %s" (Astral.SL.show invariant.content)
        in
        let _ = Self.debug ">> Frames: %s" (Astral.SL.show_list frames) in
        let _ = Self.debug ">> Rests : %s" (Astral.SL.show_list rests) in
        if Astral_query.check_entailment' state invariant.content then
          let _ = Self.debug "Invariant for line %d holds on entry" line in
          let atoms frame =
            match Astral.SL.view frame with
            | Emp -> []
            | Star psis -> psis
            | _ when Astral.SL.is_atom frame -> [frame]
            | _ -> assert false
          in
          let common_frame =
            match List.map atoms frames with
            | [] -> []
            | f :: tl ->
                List.filter
                  (fun atom ->
                    List.for_all (BatList.mem_cmp Astral.SL.compare atom) tl)
                  f
          in

          let res =
            invariant_add invariant.content (Astral.SL.mk_star common_frame)
          in

          let res = Astral2Seal.convert res in
          match Config.Validator.Strategy.get () with
          | `Verify -> SUse res
          | `Refute -> SDefault
        else raise @@ Exceptions.NotInvariant (orig_state, invariant))
      (* Fixpoint wasn't reached using user-provided invariant *)
        else raise @@ Exceptions.NotInductive invariant
  | _ ->
    match GlobalWitness.get_location_invariant stmt with
    | Some invariant ->
      let state = List.map Astral_query.convert orig_state in
      if Astral_query.check_entailment' state invariant.content
      then SDefault
      else raise @@ Exceptions.NotInvariant (orig_state, invariant)
    | None -> SDefault

let doStmt (stmt : stmt) (state : t) : t stmtaction =
  if List.is_empty state then SDone
  else if Config.Validator.is_enabled () then doStmt_validator stmt state
  else doStmt_verifier stmt state

(* Simplify and deduplicate formulas *)
let doEdge (prev_stmt : stmt) (next_stmt : stmt) (state : t) : t =
  Async.yield ();

  let end_of_scope_locals =
    Kernel_function.blocks_closed_by_edge prev_stmt next_stmt
    |> List.concat_map (fun block -> block.blocals)
    |> List.filter Types.is_relevant_var
    |> List.map GlobalInfo.varinfo_to_var
  in

  let get_iteration () =
    try List.length @@ Hashtbl.find !Func_call.function_context.results next_stmt
    with Not_found -> 0
  in

  let abstraction_fn formula =
    match Config.Abstraction.get () with
    | `Builtin -> [Abstraction.apply formula]
    | `Synthesis when get_iteration () >= 3 -> (
        let previous_states =
          Hashtbl.find_opt !Func_call.function_context.results next_stmt
          |> Option.get
        in
        Self.debug ~current:true "Applying synthesis";
        List.iter (fun s -> Self.debug "\n  %a" Formula.pp_formula s) previous_states;
        (* TODO: move *)
        let existence_closure f =
          let fresh_vars = Astral.SL.get_vars f |> List.filter is_fresh_var in
          Astral.SL.mk_exists fresh_vars f
        in
        let res =
          previous_states
          |> List.map Astral_query.convert
          |> List.map Astral_query.drop_freed
          |> List.map existence_closure
          |> Astral.Abstraction.compute (Option.get !Common.solver)
        in
        match res with
        | None ->
          let _ = Self.debug ">> fail" in
          [formula]
        | Some (f, preds) ->
          let f = Astral2Seal.convert_sh f in
          let _ = Self.debug "Abstrqaction result: >> %a" Formula.pp_formula f in
          List.iter Astral.InductiveDefinition.print preds;
          [f]
      )
    | _ ->
        Self.debug ~level:3 "Delaying abstraction %a: %d" Common.pretty_stmt_loc next_stmt (get_iteration ());
        Self.debug ~level:3 "%a" Formula.pp_formula formula;
        [formula]
  in

  let do_abstraction (formula : Formula.t) : Formula.state =
    match next_stmt.skind with
    | _ when Config.Edge_abstraction.get () -> abstraction_fn formula
    | Loop _ -> abstraction_fn formula
    | _ -> [formula]
  in

  let deduplicate_states : t -> t =
    if Config.Edge_deduplication.get () then Simplification.deduplicate_formulas
    else Fun.id
  in

  let open Simplification in
  let modified =
    state
    |> List.map (convert_vars_to_fresh end_of_scope_locals)
    |> List.map remove_leaks
    |> List.map reduce_equiv_classes
    |> List.concat_map do_abstraction
    |> List.map remove_irrelevant_atoms
    |> List.map remove_empty_lists
    |> Formula.canonicalize_state ~rename_fresh:false
    |> Common.list_map_pairs generalize_similar_formulas
    (* deduplicate formulas syntactically *)
    |> List.sort_uniq Formula.compare
    (* deduplicate formulas semantically *)
    |> deduplicate_states
  in

  Self.debug ~current:true ~dkey:Printing.do_edge
    "original state:\n%anew state:\n%a" Formula.pp_state state Formula.pp_state
    modified;
  modified

module StmtStartData = struct
  type data = t

  let clear () = Hashtbl.clear !Func_call.function_context.results

  (* we cannot just assign `let mem = Hashtbl.mem !results`, that would
      evaluate `!results` immediately, but we need it to be evaluated each time
      (inside function calls, `results` refers to a different hashtable *)
  let mem stmt = Hashtbl.mem !Func_call.function_context.results stmt
  let find stmt = Hashtbl.find !Func_call.function_context.results stmt
  let replace stmt = Hashtbl.replace !Func_call.function_context.results stmt
  let add stmt = Hashtbl.add !Func_call.function_context.results stmt
  let iter f = Hashtbl.iter f !Func_call.function_context.results
  let length () = Hashtbl.length !Func_call.function_context.results
end
