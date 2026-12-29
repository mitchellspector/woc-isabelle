theory WOC_Main_Theorem
  imports WOC_Implies_DC
begin

text \<open>
  Theorem A of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433), and the main case of Theorem B, for the relation
  \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>\<close>:

    ZF + WOC proves that there is a well-orderable unbounded family of functions from \<omega> to \<omega>, and
    that \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>\<close> fails.

  They are derived below from these results, each proved in its own file:

    Lemma 3.1 for \<lambda> = \<omega>, in Lemma_3_1.thy
    Lemma 5.5, in Lemma_5_5.thy
    the rest of the second proof of Theorem A, given a covering function, in
      Theorem_A_from_Cover.thy
    Corollary 5.6, the covering function, in Corollary_5_6.thy
    WOC implies DC (Jensen), in WOC_Implies_DC.thy

  Nothing is left unproved. Theorem B for all ordinals \<open>\<omega> \<le> \<alpha> \<le> \<beta> \<le> \<lambda>\<close> is proved in Theorem_B.thy. The
  five files listed above have to be in the same folder. They define
  \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>\<close>, unbounded families, WOC, covering functions and DC. None of the files loads the axiom
  of choice, which is a separate theory, ZF.AC.
\<close>

text \<open>Theorem A: WOC implies that there is a well-orderable unbounded family of functions from
  \<open>\<omega>\<close> to \<open>\<omega>\<close>. As in the paper, the proof uses Corollary 5.6 with \<open>\<gamma> = \<omega>\<^sub>1\<close>. (\<open>csucc(\<omega>)\<close> is \<open>\<omega>\<^sub>1\<close>.)\<close>

theorem Theorem_A:
  assumes woc: "WOC"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
proof -
  have "csucc(\<omega>) \<le> csucc(\<omega>)" using Card_csucc [OF Ord_nat] by (intro le_refl Card_is_Ord)
  with WOC_implies_DC [OF woc] have "\<exists>C Q. covering_function(Vset(succ(csucc(\<omega>) ++ csucc(\<omega>))), C, Q)"
    by (rule Corollary_5_6)
  then obtain C Q where "covering_function(Vset(succ(csucc(\<omega>) ++ csucc(\<omega>))), C, Q)" by blast
  with woc show ?thesis by (rule Theorem_A_from_cover)
qed

theorem main_theorem:
  assumes woc: "WOC"
  shows "\<not> (\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>)"
proof -
  from Theorem_A [OF woc] obtain F R where "well_ord(F,R)" and "unbounded_family(F)" by blast
  then show ?thesis by (rule Lemma_3_1_coloring)
qed

end
