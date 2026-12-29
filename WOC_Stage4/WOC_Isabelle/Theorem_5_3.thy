theory Theorem_5_3
  imports Ordinal_Definability WOC_Main_Theorem
begin

text \<open>
  Theorem 5.3 and Corollary 5.6 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition
  Relations with Well-Ordered Choice" (Hexagon 2612.06433), in full. The covers were constructed in the file
  \<open>Corollary_5_6\<close>. What is added here is their definability: the function \<open>u \<mapsto> (C\<^sub>u, R\<^sub>u)\<close> is definable from \<open>\<gamma>\<close>,
  so the cover given by a code \<open>q\<close> is in \<open>OD\<^sub>q\<close>, and so are its members. Every step is proved, and the
  theories imported do not include the axiom of choice.

  The paper gives each well-ordered set with its non-strict order. Isabelle's \<open>well_ord(C,R)\<close> uses the strict one.
\<close>

section \<open>The cover is definable\<close>

lemma FUN_rk [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. rk(A(e), B(e))]"
  by (rule FUN_comp2 [of rk], unfold rk_def, intro defn)

lemma DEF_unbounded_in [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. unbounded_in(A(e), B(e))]"
  by (rule DEF_comp2 [of unbounded_in], unfold unbounded_in_def, intro defn)

lemma FUN_less_mod [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. less_mod(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of less_mod], unfold less_mod_def, intro defn)

lemma FUN_rank_on [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. D(e)] \<Longrightarrow> FUN[\<lambda>e. rank_on(A(e), B(e), C(e), D(e))]"
  by (rule FUN_comp4 [of rank_on], unfold rank_on_def, intro defn)

lemma FUN_full_rank_sets [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. full_rank_sets(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of full_rank_sets], unfold full_rank_sets_def, intro defn)

text \<open>The definitions made in the locale \<open>cover_construction\<close> of the file \<open>Corollary_5_6\<close>, as equations
  between closed terms with \<open>\<kappa>\<close> and \<open>\<gamma>\<close> as arguments. They do not depend on the assumptions of the locale.\<close>

local_setup \<open>fn lthy =>
  let
    fun definition c =
      Thm.axiom (Proof_Context.theory_of lthy) ("Corollary_5_6.cover_construction." ^ c ^ "_def_raw");
    val names = ["fld", "rel", "proj", "code", "height", "pos", "rnk", "sets", "cov", "bound", "key", "cov_order"];
  in #2 (Local_Theory.note ((\<^binding>\<open>cover_defs\<close>, []), map definition names) lthy) end
\<close>

lemma FUN_cov [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. cover_construction.cov(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of cover_construction.cov], unfold cover_defs, intro defn)

lemma FUN_cov_order [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. cover_construction.cov_order(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of cover_construction.cov_order],
      unfold cover_defs,
      intro defn)

section \<open>Notation of the paper\<close>

text \<open>\<open>csucc(\<omega>)\<close> is \<open>\<omega>\<^sub>1\<close>, the paper's \<open>\<mu>\<close>, and \<open>++\<close> is ordinal addition. \<open>VV(\<gamma>)\<close> is the paper's
  \<open>X = V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>\<mu>\<^sub>+\<^sub>1\<^sub>)\<close>.\<close>

definition VV :: "i \<Rightarrow> i"
  where "VV(\<gamma>) \<equiv> Vset(succ(\<gamma> ++ csucc(\<omega>)))"

text \<open>The set \<open>C\<^sub>u\<close> and its order, for \<open>\<gamma>\<close> and \<open>u\<close>\<close>

definition Cov :: "[i,i] \<Rightarrow> i"
  where "Cov(\<gamma>,u) \<equiv> cover_construction.cov(csucc(\<omega>), \<gamma>, u)"

definition Cov_order :: "[i,i] \<Rightarrow> i"
  where "Cov_order(\<gamma>,u) \<equiv> cover_construction.cov_order(csucc(\<omega>), \<gamma>, u)"

lemma FUN_VV [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. VV(A(e))]"
  by (rule FUN_comp1 [of VV], unfold VV_def, intro defn)

lemma FUN_Cov [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. Cov(A(e), B(e))]"
  by (rule FUN_comp2 [of Cov], unfold Cov_def, intro defn)

lemma FUN_Cov_order [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. Cov_order(A(e), B(e))]"
  by (rule FUN_comp2 [of Cov_order], unfold Cov_order_def, intro defn)

lemma cover_setting: assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" shows "cover_construction(csucc(\<omega>), \<gamma>)"
proof
  show "DC" by (rule dc)
  show "Limit(csucc(\<omega>))" using InfCard_csucc [OF InfCard_nat] by (rule InfCard_is_Limit)
  show "\<exists>k\<in>csucc(\<omega>). \<forall>n\<in>\<omega>. f`n \<le> k" if "f \<in> \<omega> \<rightarrow> csucc(\<omega>)" for f using dc that by (rule bounded_in_omega1)
  show "\<omega> \<in> csucc(\<omega>)" using csucc_basic [OF Ord_nat] by (blast intro: ltD)
  show "csucc(\<omega>) \<le> \<gamma>" by (rule \<gamma>)
qed

lemma Cov_facts:
  assumes "DC" "csucc(\<omega>) \<le> \<gamma>"
  shows "Cov(\<gamma>,u) \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(Cov(\<gamma>,u), Cov_order(\<gamma>,u))"
    "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<Longrightarrow> well_ord(W,r) \<Longrightarrow> \<exists>q\<in>VV(\<gamma>). W \<subseteq> Cov(\<gamma>,q)"
proof -
  interpret cover_construction "csucc(\<omega>)" \<gamma> using assms by (rule cover_setting)
  show "Cov(\<gamma>,u) \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" unfolding Cov_def VV_def by (blast dest: covD(2))
  show "well_ord(Cov(\<gamma>,u), Cov_order(\<gamma>,u))" unfolding Cov_def Cov_order_def by (rule cov_wo)
  show "\<exists>q\<in>VV(\<gamma>). W \<subseteq> Cov(\<gamma>,q)" if "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,r)"
    using covered that unfolding Cov_def VV_def by blast
qed

section \<open>Theorem 5.3\<close>

text \<open>Every well-orderable \<open>W \<subseteq> Z\<close> is contained in a well-ordered set \<open>(C,R)\<close> that is in \<open>OD\<^sub>q\<close> for some \<open>q \<in> X\<close>.
  In particular \<open>W \<subseteq> OD\<^sub>q\<close>.\<close>

theorem Theorem_5_3:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and W: "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,r)"
  shows "\<exists>q\<in>VV(\<gamma>). \<exists>C R. OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> W \<subseteq> C \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> (\<forall>z\<in>W. OD([q],z))"
proof -
  note cov = Cov_facts [OF dc \<gamma>]
  from cov(3) [OF W] obtain q where q: "q \<in> VV(\<gamma>)" and WC: "W \<subseteq> Cov(\<gamma>,q)" ..
  have o: "OD([q],\<gamma>)" using \<gamma> by (intro OD_ordinal) (rule le_Ord2)
  have C: "OD([q], Cov(\<gamma>,q))" by (rule OD_closed2 [OF _ o OD_param], intro defn)
  have R: "OD([q], Cov_order(\<gamma>,q))" by (rule OD_closed2 [OF _ o OD_param], intro defn)
  have "OD([q], \<langle>Cov(\<gamma>,q), Cov_order(\<gamma>,q)\<rangle>)" by (rule OD_closed2 [OF _ C R], intro defn)
  moreover have "\<forall>z\<in>W. OD([q],z)" using OD_members [OF cov(2) C R] WC by blast
  ultimately show ?thesis using q WC cov(1,2) by blast
qed

text \<open>The same with \<open>X\<close> in place of \<open>Z\<close>\<close>

theorem Theorem_5_3_for_X:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and W: "W \<subseteq> VV(\<gamma>)" "well_ord(W,r)"
  shows "\<exists>q\<in>VV(\<gamma>). \<exists>C R. OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> W \<subseteq> C \<and> C \<subseteq> VV(\<gamma>) \<and> (\<forall>x\<in>W. OD([q],x))"
proof -
  note cov = Cov_facts [OF dc \<gamma>]
  let ?o = "\<lambda>n\<in>\<omega>. 0" and ?h = "\<lambda>z\<in>W \<times> {\<lambda>n\<in>\<omega>. 0}. fst(z)"
  have "?o \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
  then have 1: "W \<times> {?o} \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" using W(1) by blast
  have "?h \<in> inj(W \<times> {?o}, W)" unfolding inj_def by (auto intro: lam_type)
  then have 2: "well_ord(W \<times> {?o}, rvimage(W \<times> {?o}, ?h, r))" using W(2) by (rule well_ord_rvimage)
  from cov(3) [OF 1 2] obtain q where q: "q \<in> VV(\<gamma>)" and WC: "W \<times> {?o} \<subseteq> Cov(\<gamma>,q)" ..
  let ?C = "{fst(z). z \<in> Cov(\<gamma>,q)}" and ?R = "first_occ(Cov(\<gamma>,q), Cov_order(\<gamma>,q), \<lambda>z. fst(z))"
  have wo: "well_ord(?C,?R)" using cov(2) by (rule first_occ_wo)
  have o: "OD([q],\<gamma>)" using \<gamma> by (intro OD_ordinal) (rule le_Ord2)
  have C: "OD([q],?C)" by (rule OD_closed2 [of "\<lambda>\<gamma> q. {fst(z). z \<in> Cov(\<gamma>,q)}", OF _ o OD_param], intro defn)
  have R: "OD([q],?R)"
    by (rule OD_closed2 [of "\<lambda>\<gamma> q. first_occ(Cov(\<gamma>,q), Cov_order(\<gamma>,q), \<lambda>z. fst(z))", OF _ o OD_param],
        unfold first_occ_def, intro defn)
  have "OD([q], \<langle>?C,?R\<rangle>)" by (rule OD_closed2 [OF _ C R], intro defn)
  moreover have WC': "W \<subseteq> ?C"
  proof
    fix x assume "x \<in> W"
    then have "\<langle>x,?o\<rangle> \<in> Cov(\<gamma>,q)" using WC by blast
    then have "fst(\<langle>x,?o\<rangle>) \<in> ?C" by (rule RepFunI)
    then show "x \<in> ?C" by simp
  qed
  moreover have "\<forall>x\<in>W. OD([q],x)" using OD_members [OF wo C R] WC' by blast
  moreover have "?C \<subseteq> VV(\<gamma>)" using cov(1) by (blast intro: fst_type)
  ultimately show ?thesis using q wo by blast
qed

section \<open>Corollary 5.6\<close>

text \<open>The function \<open>u \<mapsto> (C\<^sub>u, R\<^sub>u)\<close> on \<open>X\<close>. It is definable from \<open>\<gamma>\<close>, by a formula that does not depend on \<open>\<gamma>\<close>.\<close>

definition Cover :: "i \<Rightarrow> i"
  where "Cover(\<gamma>) \<equiv> \<lambda>u\<in>VV(\<gamma>). \<langle>Cov(\<gamma>,u), Cov_order(\<gamma>,u)\<rangle>"

theorem Cover_definable: "FUN[\<lambda>e. Cover(hd(e))]"
  unfolding Cover_def by (intro defn)

theorem Corollary_5_6_full:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>"
  shows "\<forall>u\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(C,R)"
    and "\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>u\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> W \<subseteq> C)"
proof -
  note cov = Cov_facts [OF dc \<gamma>]
  have e: "Cover(\<gamma>)`u = \<langle>Cov(\<gamma>,u), Cov_order(\<gamma>,u)\<rangle>" if "u \<in> VV(\<gamma>)" for u using that by (simp add: Cover_def)
  show "\<forall>u\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(C,R)"
  proof
    fix u assume u: "u \<in> VV(\<gamma>)"
    show "\<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(C,R)"
      by (intro exI conjI) (rule e [OF u], rule cov(1), rule cov(2))
  qed
  show "\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>u\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> W \<subseteq> C)"
  proof (intro allI impI, elim conjE)
    fix W r assume "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,r)"
    from cov(3) [OF this] obtain u where u: "u \<in> VV(\<gamma>)" and WC: "W \<subseteq> Cov(\<gamma>,u)" ..
    show "\<exists>u\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`u = \<langle>C,R\<rangle> \<and> W \<subseteq> C"
      by (rule bexI [OF _ u], intro exI conjI) (rule e [OF u], rule WC)
  qed
qed

end
