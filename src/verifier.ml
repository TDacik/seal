open Dataflow2

(** This module is the entrypoint of the analysis, it runs the preprocessing and
    the dataflow analysis itself *)

module Self = Config.Self
module ForwardsAnalysis = Forwards (Analysis)

let witness_produced = ref None

let witness_status () = match !witness_produced with
  | None -> "no attempt"
  | Some true -> "yes"
  | Some false -> "error"

(** Check if there are any allocations left after the main function *)
let check_memcleanup main =
  let return_stmt = Kernel_function.find_return main in
  let final_state =
    try Hashtbl.find !Func_call.function_context.results return_stmt
    with Not_found ->
      (* Return is unreachable *)
      []
  in
  List.iter
    (fun formula ->
      Formula.get_spatial_atoms formula |> function
      | atom :: _ -> Formula.report_bug (Invalid_memcleanup (atom, formula))
      | _ -> ())
    final_state

let produce_correctness_witness () =
  if not @@ Config.Output_witness.is_default () then (
    try
        let results = Invariants.get () in
        let path = Filepath.to_string_abs @@ Config.Output_witness.get () in
        Correctness_witness.write results path;
        witness_produced := Some true
    with e -> (
        witness_produced := Some false;
        Config.Self.warning "Internal error when generating correctness witness: %s"
          (Printexc.to_string e)
    ))
  else ()

let is_frama_c_builtin var =
  Cil_builtins.is_builtin var
  || Ast_attributes.(contains fc_stdlib var.vattr)

let compute_initial_state () =
  let open Cil_types in
  let open Astral in
  let open MemoryModel in
  let is_var_pointer var = Ast_types.is_ptr var.vtype in
  Globals.Vars.fold (fun var init acc ->
    if is_var_pointer var && var.vreferenced && not @@ is_frama_c_builtin var
    then
      let v = GlobalInfo.varinfo_to_var var in
      match init.init with
      | None ->
          Formula.Eq [v; SL.Variable.nil] :: acc
      | Some (CInit (SingleInit exp)) ->
          failwith "TODO" (*
          let formula', value  =
            match Interpretation.eval acc exp with
            | [x] -> x
            | _ -> assert false
          in
          Formula.Eq [v; value] :: formula'*)
      | Some (CInit (CompoundInit _)) ->
        Config.Self.not_yet_implemented "TODO: compound init of %a" Cil_datatype.Varinfo.pretty var

      | Some (StrInit _ ) -> failwith "TODO"

      (*
      let struct_def = Types.get_target_struct_def var in
      let fields = StructDef.get_fields struct_def in
      let target = List.map (fun f -> (Field.show f, SL.Variable.nil)) fields in
      Formula.PointsTo (GlobalInfo.varinfo_to_var var, Generic target) :: acc*)
    else if Ast_types.is_integral var.vtype && not @@ is_frama_c_builtin var then
      let v = GlobalInfo.varinfo_to_var var in
      match init.init with
      | None -> failwith "Formula.IntEq (v, 0) :: acc"
      | Some (CInit (SingleInit exp)) ->
          failwith "TODO" (*let formula', value  =
            match Interpretation.eval acc exp with
            | [x] -> x
            | _ -> assert false
          in
          Formula.Eq [v; value] :: formula'*)
      | _ -> failwith "TODO: int"
    else acc
  ) []

let run_analysis () =
  Func_call.compute_function := ForwardsAnalysis.compute;

  (* run the preprocessing passes *)
  Preprocessing.preprocess ();

  let main, _ = Globals.entry_point () in
  let first_stmt = Kernel_function.find_first_stmt main in

  (* set [emp] as the initial state for the analysis *)
  let init = compute_initial_state () in
  Self.debug "Initial state of globals:\n  %a" Formula.pp_formula init;
  Hashtbl.add !Func_call.function_context.results first_stmt [ init ];

  (* run the dataflow analysis *)
  ForwardsAnalysis.compute [ first_stmt ];

  Func_call.merge_all_results ();
  produce_correctness_witness ();

  if Config.Specification.check_memcleanup () && not @@ Config.Validator.is_enabled ()
  then check_memcleanup main else ()

let verify () =
  (* run the analysis and catch exceptions representing bug detections *)
  try
    run_analysis ();
    Self.result "Successful_verification"
  with
  | (Log.AbortError _ | Log.AbortFatal _ | Log.FeatureRequest _) as e -> raise e
  | e -> (
      let backtrace = Printexc.get_backtrace () in
      Common.warning "BACKTRACE: \n%s" backtrace;

      if !Analysis.unknown_condition_reached then Self.result "Unknown_result";

      match e with
      | Formula.Bug (bug_type, pos) ->
          if Config.Svcomp_mode.get () then (
            try
              Witness.write_witness bug_type pos;
              witness_produced := Some true
            with e -> (
              witness_produced := Some false;
              Config.Self.warning "Internal error when generating correctness witness: %s"
                (Printexc.to_string e)
          ));
          (* print the type of detected bug *)
          Self.result ~source:pos "%a" Formula.pp_bug_type bug_type
      | e ->
          Common.warning "EXCEPTION: %s" (Printexc.to_string e);
          if not @@ Config.Catch_exceptions.get () then raise e)
