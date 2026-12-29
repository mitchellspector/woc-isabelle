theory Stage5_Check
  imports Third_Proof Common_Ground
begin

text \<open>Check the entire Stage 5 ancestry, inspect both paths through the lift,
  and print the exported propositions with abbreviations expanded.\<close>

ML \<open>
local
  val ctxt = Config.put Proof_Context.show_abbrevs false @{context}
  val thy = Proof_Context.theory_of ctxt
  val zf = @{theory ZF}
  fun say s = writeln ("STAGE5-CHECK  " ^ s)
  fun check s b = if b then say ("PASS  " ^ s) else error ("FAILED  " ^ s)
  fun n xs = string_of_int (length xs)
  val src = filter (String.isPrefix "WOC_Stage5." o Context.theory_long_name) (Theory.ancestors_of thy)
  val facts = maps (fn th => Global_Theory.dest_thms true (Theory.parents_of th) th) src |> map (Thm.transfer thy o #2)
  val parents = map Context.theory_long_name (Theory.ancestors_of thy)
  val defs = map #2 (Defs.dest_constdefs [] (Theory.defs_of thy))
  val base = map #1 (Theory.all_axioms_of zf)
  val added = subtract (op =) base (map #1 (Theory.all_axioms_of thy))
  val unexplained = subtract (op =) defs added
  val targets = space_explode " " "internal_catalogue internal_choice_graph internal_row_hits ground.ROD_amenable ground.ROD_param ground.ROD_Ord amenable.SEP_ROD inner.ROD_level_index inner.ROrder_wo inner.RLeast_mem amenable.FN_ROrder amenable.FN_RLeast ground.ROD_trans amenable.K_baire amenable.K_tail_code amenable.K_recursive_tree_branch ground.Proposition_4_2_in ROD_universe ROD2_universe ground.ROD_pair_iff ground.RReals_two_parameters ground.Proposition_4_2_two ground.relative_catalogue ground.relative_hits_list ground.relative_common_parameter ground.relative_OD_witness Proposition_6_3_in real_in_VV internal_6_3 inside_6_3 Third_proof_with_isomorphism Third_proof_in_HOD_X Third_proof_of_Theorem_A" @
    space_explode " " "omega1_universe ground.omega1_inj_iff ground.omega1_Limit ground.omega1_bounded ground.ground_wf_iff ground.ground_wf ground.ground_gless_wf inner.ground_rank_separation inner.ground_key_N ground_segment.ground_endpoint_injection ground_segment.ground_function_agreement ground_segment.ground_projection_map ground_segment.ground_subsets ground_segment.ground_invariant ground_segment.ground_ordered_cover SVC_reduction ground_segment.ground_transfer ground.ground_HOD_choice ground.ground_SVC ground.ground_large ground.ground_transfer_HOD ground.ground_symmetric Theorem_C_common_ground Theorem_C_for_every_ground_set Theorem_C_countable_case"
  fun lookup id = Proof_Context.get_thms ctxt id |> map (Thm.transfer thy)
  val results = maps lookup targets
  fun closed th = null (Thm.hyps_of th) andalso null (Thm.tpairs_of th) andalso null (Thm.extra_shyps th)
  fun dump id =
    let val ths = lookup id
    in say (id ^ "  (" ^ n ths ^ ")"); List.app (fn th =>
      writeln ("  " ^ Syntax.string_of_term ctxt (Thm.prop_of th))) ths end
  fun names id = Proofterm.fold_body_thms
    (fn {thm_name = (s,_), ...} => if s = "" then I else Symset.insert s)
    (Thm.proof_bodies_of (lookup id)) Symset.empty |> Symset.dest
  val core = ["relative_OD_witness","relative_catalogue","relative_common_parameter",
      "relative_hits_list","relative_first_order","ROD_amenable","ROrder_wo","RLeast_mem",
      "FN_RLeast","Proposition_4_2_in","ROD_pair_iff","Proposition_4_2_two","K_recursive_tree_branch","K_tail_code","Lemma_4_1"]
  val lifting = ["inside_6_3","Theorem_C_HOD","Theorem_C","Proposition_6_2",
      "Proposition_6_2_choice","Lemma_6_1_for_X","Lemma_6_1","WOC_implies_DC",
      "SVC_in_Adjoin","lift_unbounded_family"]
  val excluded = ["Theorem_A","Theorem_A_from_cover","First_proof_of_Theorem_A",
      "unbounded_family_from_WOC","Proposition_6_3","Proposition_6_3_OD","Proposition_4_2",
      "Corollary_4_3","covering_from_SVC","internal_row_hits","Phi_shrinks","some_stage_empty","main_theorem"]
  fun route id required more_excluded =
    let val ns = names id
        val ds = map Long_Name.base_name ns
        val bad = filter (member (op =) ds) (excluded @ more_excluded)
        val missing = filter_out (member (op =) ds) required
    in say ("Selected dependencies for " ^ id ^ "  " ^
           commas (filter (member (op =) (required @ excluded @ more_excluded) o Long_Name.base_name) ns));
       check (id ^ " has required dependencies, missing [" ^ commas missing ^ "]") (null missing);
       check (id ^ " avoids excluded dependencies, found [" ^ commas bad ^ "]") (null bad) end
  val ground_chain = ["ground_transfer_HOD","ground_transfer","SVC_reduction","ground_SVC",
      "ground_HOD_choice","SVC_in_Adjoin","ground_wf","omega1_bounded","ground_gless_wf",
      "ground_rank_separation","ground_ordered_cover","ground_invariant","ground_key_N",
      "ground_function_agreement","ground_endpoint_injection","ground_symmetric","individual",
      "Q_system","generic_mono"]
  val ground_avoid = ["Theorem_C_HOD","Theorem_C","Proposition_6_2","WOC_implies_DC",
      "wf_from_DC","generic_filters_exist","Theorem_C_symmetric"]
  fun atom (Proofterm.PAxm (s,_,_)) = Symset.insert s
    | atom (Proofterm.Oracle (s,_,_)) = error ("Proof oracle: " ^ s)
    | atom Proofterm.MinProof = error "Incomplete proof recording (use record_proofs=2)"
    | atom _ = I
  fun prim ths = Proofterm.fold_proof_atoms true atom (map Thm.proof_of ths) Symset.empty
                 |> Symset.dest |> subtract (op =) defs
  fun check_prims (id, ths) =
    let val ps = prim ths
    in check ("every nondefinition axiom for " ^ id ^ " belongs to the base ZF theory")
         (not (null ps) andalso null (subtract (op =) base ps));
       say ("Nondefinition axioms for " ^ id ^ "  " ^ commas ps) end
in
  val _ = check ("all Stage 5 proof theories in scope (" ^ n src ^ ")") (sort_strings (map (Long_Name.base_name o Context.theory_long_name) src) =
        sort_strings (space_explode " " "Common_Ground Ground_Agreement Ground_Bounds Ground_Cover Ground_DC Ground_Omega Ground_Projections Ground_Rank_Closure Ground_Ranks Ground_SVC Ground_Transfer Relative_Branch Relative_Codes Relative_Definitions Relative_Formula_Order Relative_Lists Relative_OD Relative_Parameters Relative_SVC Relative_Sequences Relative_Tails Stage5_Start Third_Proof"))
  val _ = check "ZF in ancestry, no ZF.AC or ZFC" (member (op =) parents "ZF" andalso
                 not (exists (fn s => s = \<^unchecked_name>\<open>ZF.AC\<close> orelse s = "ZFC") parents))
  val _ = say ("Unexplained axiom names: [" ^ commas unexplained ^ "]")
  val _ = check ("all " ^ n added ^ " axiom-table additions over the ZF theory are registered constant definitions") (null unexplained)
  val _ = check "proof skipping disabled"
    (not (Options.default_bool "skip_proofs") andalso not (Options.default_bool "quick_and_dirty"))
  val _ = check "oracle recording enabled" (Proofterm.oracle_enabled (Proofterm.get_proofs_level ()))
  val _ = check ("no transitive oracles for " ^ n facts ^ " Stage 5 static fact entries")
    (not (null facts) andalso null (Thm_Deps.all_oracles facts))
  val _ = check ("no residual hypotheses, flex-flex pairs or extra sort hypotheses for " ^
    n results ^ " propositions under " ^ n targets ^ " names") (forall closed results)
  val _ = check "no transitive oracle for any listed proposition" (null (Thm_Deps.all_oracles results))
  val _ = check "full proof recording enabled" (Proofterm.proof_enabled (Proofterm.get_proofs_level ()))
  val _ = check_prims ("all selected Stage 5 results", results)
  val _ = check_prims ("all Stage 5 static facts", facts)
  val _ = route "internal_6_3" core
    (lifting @ ["Theorem_5_3","Corollary_5_6","Theorem_C_symmetric"])
  val _ = route "Third_proof_with_isomorphism" (core @ lifting) []
  val _ = route "Third_proof_of_Theorem_A" (core @ lifting @ ["third_route_conditional"]) []
  val _ = route "Theorem_C_common_ground" ground_chain ground_avoid
  val _ = route "Theorem_C_for_every_ground_set" ["ground_large","Theorem_C_common_ground"] ground_avoid
  val _ = route "Theorem_C_countable_case" ["Theorem_C_common_ground","generic_filters_exist"] []
  val _ = List.app (fn (id,k) =>
    check (id ^ " has " ^ string_of_int k ^ (if k = 1 then " explicit premise" else " explicit premises"))
      (Thm.nprems_of (the_single (lookup id)) = k))
    [("inside_6_3",4),("internal_6_3",4),("Third_proof_with_isomorphism",1),
     ("Third_proof_in_HOD_X",1),("Third_proof_of_Theorem_A",1),
     ("Theorem_C_common_ground",4),("Theorem_C_for_every_ground_set",3),
     ("Theorem_C_countable_case",6)]
  val _ = check "the internal theorem matches the outstanding premise syntactically"
    (Thm.prop_of (the_single (lookup "inside_6_3")) aconv
     Thm.term_of (Thm.cprem_of (the_single (lookup "third_route_conditional")) 2))
  val _ = say ("Excluded dependencies for all routes  " ^ commas excluded)
  val _ = List.app dump targets
  val _ = say "Definitions used to interpret the statements"
  val _ = List.app dump (space_explode " "
    "inner_model_def WOC_def WOC_in_def SVC_in_def VV_def Seg_def Adjoin_def OD_in_def HOD_in_def ROD_def ROD2_def RFamily_def RReals_def ROrder_def RLeast_def order_witness_in_def baire_unbounded_in_def unbounded_family_def omega1_in_def Fn_def Fn_order_def symmetric_system_in_def generic_over_def Extension_def Symmetric_extension_def")
end
\<close>

end
