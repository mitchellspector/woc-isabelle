theory WOC_Check
  imports "WOC.Tests"
begin

text \<open>
  Independent checks of the WOC session. No changes to the WOC files are needed.
  All tests below are outside locales. A premise is part of a theorem's proposition.
  A residual hypothesis is a different matter and fails the test.
\<close>

text \<open>Two independent checks of how the exported theorems read. These lemmas
  belong only to this audit and are not part of the submitted WOC files.\<close>

lemma audit_nb: "(\<not> (\<forall>x\<in>A. P(x))) \<longleftrightarrow> (\<exists>x\<in>A. \<not> P(x))" by blast
lemma audit_ne: "(\<not> (\<exists>x\<in>A. P(x))) \<longleftrightarrow> (\<forall>x\<in>A. \<not> P(x))" by blast

lemma headline_expanded:
  assumes choice: "\<forall>\<eta> A. Ord(\<eta>) \<and> function(A) \<and> domain(A) = \<eta> \<and> (\<forall>i\<in>\<eta>. A`i \<noteq> 0)
                      \<longrightarrow> (\<exists>g. g \<in> (\<Prod>i\<in>\<eta>. A`i))"
  shows "\<exists>c \<in> {x \<in> Pow(nat). \<not> Finite(x)} \<rightarrow> 2.
           \<forall>H \<in> {x \<in> Pow(nat). \<not> Finite(x)}. \<forall>i\<in>2.
             \<exists>a \<in> {x \<in> Pow(H). \<not> Finite(x)}. c`a = i"
proof -
  have w: "WOC" using choice unfolding WOC_def .
  from main_theorem [OF w] obtain c where c: "c \<in> infinite_subsets(nat) \<rightarrow> 2"
    and anti: "\<forall>H \<in> infinite_subsets(nat). \<forall>i\<in>2. \<exists>a \<in> infinite_subsets(H). c`a \<noteq> i"
    unfolding omega_arrow_def audit_nb audit_ne ..
  have both: "\<exists>a \<in> infinite_subsets(H). c`a = i"
    if h: "H \<in> infinite_subsets(nat)" and i: "i \<in> 2" for H i
  proof -
    have mem: "c`a \<in> 2" if "a \<in> infinite_subsets(H)" for a
    proof -
      have "a \<in> infinite_subsets(nat)" using h that unfolding infinite_subsets_def by blast
      then show ?thesis by (rule apply_type [OF c])
    qed
    have bin: "z = 0 \<or> z = 1" if "z \<in> 2" for z using that by auto
    have r: "0 \<in> 2" and b: "1 \<in> 2" by auto
    from bspec [OF bspec [OF anti h] r] obtain u where u: "u \<in> infinite_subsets(H)" "c`u \<noteq> 0" ..
    from bspec [OF bspec [OF anti h] b] obtain v where v: "v \<in> infinite_subsets(H)" "c`v \<noteq> 1" ..
    from bin [OF mem [OF u(1)]] bin [OF mem [OF v(1)]] bin [OF i] u v
    show ?thesis by blast
  qed
  show ?thesis unfolding infinite_subsets_def [symmetric]
    by (intro bexI [OF _ c] ballI both) assumption+
qed

text \<open>One and the same coloring has the two properties in the abstract and the
  first-omega property. The color argument uses a word of length one.\<close>

lemma abstract_uniformity:
  assumes woc: "WOC" and L: "Ord(\<Lambda>)"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
    (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
        (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)) \<and>
    (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>b \<in> infinite_subsets(\<Lambda>).
        first_members(a) = first_members(b) \<longrightarrow> c`a = c`b) \<and>
    (\<forall>\<alpha> H. \<omega> \<le> \<alpha> \<and> H \<subseteq> \<Lambda> \<and> \<alpha> \<le> order_type(H) \<longrightarrow>
        (\<forall>m\<in>\<omega>. \<exists>x \<in> [H]\<^sup>\<alpha>. c`x = m))"
proof -
  interpret ordinal_sets \<Lambda> using L by unfold_locales
  from Theorem_B_coloring [OF woc L] obtain c where c: "c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>"
    and words: "\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
        (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)"
    and first: "\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>b \<in> infinite_subsets(\<Lambda>).
        first_members(a) = first_members(b) \<longrightarrow> c`a = c`b"
    by (elim bexE conjE)
  show ?thesis
  proof (intro bexI [OF _ c] conjI words first allI impI ballI)
    fix \<alpha> H m
    assume h: "\<omega> \<le> \<alpha> \<and> H \<subseteq> \<Lambda> \<and> \<alpha> \<le> order_type(H)" and m: "m \<in> \<omega>"
    then obtain a where aH: "a \<subseteq> H" and ta: "order_type(a) = \<alpha>"
      using initial_segment by blast
    have sub: "a \<subseteq> \<Lambda>" using aH h by blast
    have a: "a \<in> infinite_subsets(\<Lambda>)" using sub h ta infinite_iff_type [OF sub]
      by (simp add: infinite_subsets_def)
    let ?s = "\<lambda>i\<in>1. m"
    have s: "?s \<in> 1 \<rightarrow> \<omega>" using m by (rule lam_type)
    have one: "1 \<in> \<omega>" by simp
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] one] s] nat_0I]
    obtain j where j: "j \<in> \<omega>" and "\<forall>i\<in>1. c`(S^(j #+ i) (a)) = ?s`i" by blast
    then have col: "c`(S^j (a)) = m" by simp
    have subH: "S^j (a) \<subseteq> H" using iter_subset [OF j, of a] aH by blast
    have "S^j (a) \<in> [H]\<^sup>\<alpha>" using subH iter_order_type [OF j a] ta by (simp add: subsets_of_type_def)
    with col show "\<exists>x \<in> [H]\<^sup>\<alpha>. c`x = m" by blast
  qed
qed

ML \<open>
local
  val ctxt = @{context}
  val thy = Proof_Context.theory_of ctxt
  val zf = @{theory ZF}
  fun say s = writeln ("WOC-CHECK  " ^ s)
  fun check s b = if b then say ("PASS  " ^ s) else error ("FAILED  " ^ s)
  fun n xs = string_of_int (length xs)
  val src = filter (String.isPrefix "WOC." o Context.theory_long_name) (Theory.ancestors_of thy)
  val facts = maps (fn th => Global_Theory.dest_thms true (Theory.parents_of th) th) src |> map (Thm.transfer thy o #2)
  val parents = map Context.theory_long_name (Theory.ancestors_of thy)
  val defs = map #2 (Defs.dest_constdefs [] (Theory.defs_of thy))
  val base = map #1 (Theory.all_axioms_of zf)
  val added = subtract (op =) base (map #1 (Theory.all_axioms_of thy))
  val unexplained = subtract (op =) defs added
  val targets = space_explode " " "main_theorem Theorem_A Theorem_A_from_cover First_proof_of_Theorem_A WOC_implies_DC Lemma_3_1 Lemma_3_1_coloring Lemma_3_1_general Theorem_B_coloring every_color Theorem_B Theorem_B_parity arrow_omega Corollary_3_2 Corollary_3_2_omega adjoining_changes_color Sharpness three_colors_on_D three_colors_again Shani_graph Proposition_4_2 Corollary_4_3 rank_setup.less_mod_tail rank_setup.Lemma_5_1 rank_setup.Lemma_5_2 Theorem_5_3 Theorem_5_3_for_X Vopenka Corollary_5_4 Lemma_5_5 Corollary_5_6 Cover_definable Corollary_5_6_full Proposition_6_3 Lemma_6_1 Lemma_6_1_for_X Lemma_6_1_ranks Proposition_6_2_choice Proposition_6_2 Theorem_C Theorem_C_HOD Theorem_C_symmetric Lemma_7_1 Theorem_D Theorem_D_for_elements generic_filters_exist Statement_Lemma_4_1 Lemma_4_1 recursive_in_OD recursive_tree_OD recursive_tree_branch_OD a_recursive_bijection ill_founded_means_branch Statement_Theorem_A Statement_omega_arrow Statement_Theorem_B Statement_Theorem_B_coloring Statement_Theorem_B_two_colors Statement_Lemma_3_1 Statement_Lemma_3_1_for_omega Statement_Corollary_3_2 Statement_Sharpness Statement_three_colors_on_D Statement_three_colors_again Statement_Shani_graph Statement_Proposition_4_2 Statement_Corollary_4_3 Statement_Lemma_5_1 Statement_Lemma_5_2 Statement_Theorem_5_3 Statement_Theorem_5_3_for_X Statement_WOC_implies_DC Statement_first_proof Statement_Corollary_5_4 Statement_HOD_q_is_an_extension Statement_Lemma_5_5 Statement_Corollary_5_6 Statement_Lemma_6_1 Statement_Lemma_6_1_for_X Statement_Lemma_6_1_ranks Statement_Proposition_6_2 Statement_least_inner_model Statement_Theorem_C Statement_HOD_is_an_inner_model Statement_Theorem_C_for_HOD Statement_Theorem_C_symmetric Statement_Proposition_6_3 Statement_HOD_in_V Statement_generic_extension Statement_symmetric_model Statement_Lemma_7_1 Statement_Theorem_D Statement_Theorem_D_for_elements"
  fun lookup id = Proof_Context.get_thms ctxt id |> map (Thm.transfer thy)
  val results = maps lookup targets
  fun closed th = null (Thm.hyps_of th) andalso null (Thm.tpairs_of th) andalso null (Thm.extra_shyps th)
  fun dump id =
    let val ths = lookup id
    in say (id ^ "  (" ^ n ths ^ ")"); List.app (fn th =>
      writeln ("  " ^ Syntax.string_of_term ctxt (Thm.prop_of th))) ths end
  fun names id = Proofterm.fold_body_thms
    (fn {thm_name = (name, _), ...} => if name = "" then I else Symset.insert name)
    (Thm.proof_bodies_of (lookup id)) Symset.empty |> Symset.dest
  fun selected s = member (op =) (targets @ ["Lemma_5_5_explicit", "covering_from_SVC", "some_tree_has_branch","Kf_val","symmetric_model","symmetric_in_N","N_in_symmetric","individual","simultaneous","SVC_in_Adjoin","cover_in_N","Co_eq","HOD_in_Adjoin","family_name_V","CoverX_in_N"]) (Long_Name.base_name s)
  fun deps id = say ("Selected dependencies for " ^ id ^ "  " ^
    commas (filter (fn s => selected s andalso Long_Name.base_name s <> id) (names id)))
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
  val _ = check ("all 40 WOC theories in scope (" ^ n src ^ ")") (length src = 40)
  val _ = check "ZF in ancestry, no ZF.AC or ZFC" (member (op =) parents "ZF" andalso
                 not (exists (fn s => s = \<^unchecked_name>\<open>ZF.AC\<close> orelse s = "ZFC") parents))
  val _ = say ("Unexplained axiom names: [" ^ commas unexplained ^ "]")
  val _ = check ("all " ^ n added ^ " axiom-table additions over the ZF theory are registered constant definitions") (null unexplained)
  val _ = check "proof skipping disabled"
    (not (Options.default_bool "skip_proofs") andalso not (Options.default_bool "quick_and_dirty"))
  val _ = check "oracle recording enabled" (Proofterm.oracle_enabled (Proofterm.get_proofs_level ()))
  val _ = check ("no transitive oracles for " ^ n facts ^ " WOC static fact entries")
    (not (null facts) andalso null (Thm_Deps.all_oracles facts))
  val _ = check ("no residual hypotheses, flex-flex pairs or extra sort hypotheses for " ^
    n results ^ " propositions under " ^ n targets ^ " names") (forall closed results)
  val _ = check "no transitive oracle for any listed proposition" (null (Thm_Deps.all_oracles results))
  val _ = check "full proof recording enabled" (Proofterm.proof_enabled (Proofterm.get_proofs_level ()))
  val _ = check_prims ("main_theorem", lookup "main_theorem")
  val _ = check_prims ("all selected results", results)
  val _ = check_prims ("the two separate audit lemmas", maps lookup ["headline_expanded","abstract_uniformity"])
  val _ = check "no transitive oracle in the two audit lemmas"
    (null (Thm_Deps.all_oracles (maps lookup ["headline_expanded","abstract_uniformity"])))
  val _ = check_prims ("all WOC static facts", facts)
  val _ = check "first route uses Lemma 4.1 via Proposition 4.2 and does not use Theorem_A or Theorem_A_from_cover"
    (let val ds = map Long_Name.base_name (names "First_proof_of_Theorem_A")
     in member (op =) ds "Lemma_4_1" andalso member (op =) ds "Proposition_4_2" andalso
        not (exists (fn s => s = "Theorem_A" orelse s = "Theorem_A_from_cover") ds) end)
  val _ = check "Proposition 6.3 uses the SVC cover and does not invoke Theorem_A"
    (let val ds = map Long_Name.base_name (names "Proposition_6_3")
     in member (op =) ds "covering_from_SVC" andalso member (op =) ds "Theorem_A_from_cover"
        andalso not (member (op =) ds "Theorem_A") end)
  val _ = List.app deps ["Lemma_4_1","Proposition_4_2","main_theorem","Theorem_A","First_proof_of_Theorem_A","Proposition_6_3","Corollary_5_4","Lemma_6_1","Proposition_6_2","Theorem_C","Theorem_C_symmetric","Lemma_7_1","Theorem_D","Theorem_D_for_elements"]
  val _ = List.app dump (targets @ ["headline_expanded","abstract_uniformity"])
end
\<close>

end
