theory WOC_Supplement_Check
  imports WOC_Check WOC_Decode WOC_Words WOC_OD WOC_Lift WOC_Filters
begin

text \<open>The checks here apply to all seven supplementary theories.
  An implication with an explicit premise remains conditional. In
  particular, inspect the second premise of third_route_conditional.\<close>

ML \<open>
local
  val ctxt = @{context}
  val thy = Proof_Context.theory_of ctxt
  val zf = @{theory ZF}
  fun say s = writeln ("SUPPLEMENT-CHECK  " ^ s)
  fun check s b = if b then say ("PASS  " ^ s) else error ("FAILED  " ^ s)
  fun n xs = string_of_int (length xs)
  val src = filter (String.isPrefix "WOC_Supplements." o Context.theory_long_name) (Theory.ancestors_of thy)
  val facts = maps (fn th => Global_Theory.dest_thms true (Theory.parents_of th) th) src |> map (Thm.transfer thy o #2)
  val parents = map Context.theory_long_name (Theory.ancestors_of thy)
  val defs = map #2 (Defs.dest_constdefs [] (Theory.defs_of thy))
  val base = map #1 (Theory.all_axioms_of zf)
  val added = subtract (op =) base (map #1 (Theory.all_axioms_of thy))
  val unexplained = subtract (op =) defs added
  val targets = space_explode " " "headline_expanded abstract_uniformity rank_setup.rank_bound_invariance rank_setup.full_rank_sets_invariance cover_construction.paper_rank_comparison decoded_functions model_omega1 Lemma_6_1_decoded Lemma_6_1_ranks_decoded Lemma_6_1_Z Lemma_6_1_X word_equivalence Proposition_6_3_OD SVC_WOC_omega lift_order order_witness_in_iff baire_unbounded_in_iff lift_unbounded_family third_route_conditional value_from_wellordered HOD_value_wellorderable ground_values_imply_choice"
  fun lookup id = Proof_Context.get_thms ctxt id |> map (Thm.transfer thy)
  val results = maps lookup targets
  fun closed th = null (Thm.hyps_of th) andalso null (Thm.tpairs_of th) andalso null (Thm.extra_shyps th)
  fun dump id =
    let val ths = lookup id
    in say (id ^ "  (" ^ n ths ^ ")"); List.app (fn th =>
      writeln ("  " ^ Syntax.string_of_term ctxt (Thm.prop_of th))) ths end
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
  val _ = check ("all 7 supplementary theories in scope (" ^ n src ^ ")") (length src = 7)
  val _ = check "ZF in ancestry, no ZF.AC or ZFC" (member (op =) parents "ZF" andalso
                 not (exists (fn s => s = \<^unchecked_name>\<open>ZF.AC\<close> orelse s = "ZFC") parents))
  val _ = say ("Unexplained axiom names: [" ^ commas unexplained ^ "]")
  val _ = check ("all " ^ n added ^ " axiom-table additions over the ZF theory are registered constant definitions") (null unexplained)
  val _ = check "proof skipping disabled"
    (not (Options.default_bool "skip_proofs") andalso not (Options.default_bool "quick_and_dirty"))
  val _ = check "oracle recording enabled" (Proofterm.oracle_enabled (Proofterm.get_proofs_level ()))
  val _ = check ("no transitive oracles for " ^ n facts ^ " supplementary static fact entries")
    (not (null facts) andalso null (Thm_Deps.all_oracles facts))
  val _ = check ("no residual hypotheses, flex-flex pairs or extra sort hypotheses for " ^
    n results ^ " propositions under " ^ n targets ^ " names") (forall closed results)
  val _ = check "no transitive oracle for any listed proposition" (null (Thm_Deps.all_oracles results))
  val _ = check "full proof recording enabled" (Proofterm.proof_enabled (Proofterm.get_proofs_level ()))
  val _ = check_prims ("all selected supplementary results", results)
  val _ = check_prims ("all supplementary static facts", facts)
  val _ = List.app dump targets
end
\<close>

end
