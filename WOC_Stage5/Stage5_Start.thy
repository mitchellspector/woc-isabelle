theory Stage5_Start
  imports "WOC_Supplements.WOC_Lift" "WOC_Supplements.WOC_OD"
begin

section \<open>Internal choice graphs of bounded length\<close>

text \<open>For a possible combinatorial variant of the third proof of Theorem A.
  The ordinal bound is fixed before selecting an indexed family of sets.
  Neither ambient WOC nor a covering theorem occurs in these lemmas.\<close>

definition internal_relations :: "[i\<Rightarrow>o,i,i] \<Rightarrow> i"
  where "internal_relations(N,d,Z) \<equiv> {r \<in> Pow(d \<times> Z). N(r)}"

lemma internal_catalogue:
  assumes M: "inner_model(N)" and svc: "SVC_in(N,X)" and z: "N(Z)" and d: "Ord(d)"
  shows "\<exists>e F. Ord(e) \<and> N(F) \<and> F \<in> surj(e \<times> X,internal_relations(N,d,Z))"
proof -
  interpret inner N using M by unfold_locales
  have b: "N(internal_relations(N,d,Z))" unfolding internal_relations_def
    by (rule N_by, intro closure FN_const [OF N_Ord [OF d]] FN_const [OF z])
  have h: "0 \<in> internal_relations(N,d,Z)" unfolding internal_relations_def using N_0 by auto
  have ne: "internal_relations(N,d,Z) \<noteq> 0" using h by blast
  show ?thesis using svc b ne unfolding SVC_in_def by blast
qed

lemma internal_choice_graph:
  assumes M: "inner_model(N)" and w: "WOC_in(N)"
    and t: "Ord(t)" and td: "t \<subseteq> d" and a: "N(A)"
    and h: "\<forall>i\<in>t. A`i \<noteq> 0 \<and> A`i \<subseteq> Z"
  shows "\<exists>r\<in>internal_relations(N,d,Z). r \<in> t \<rightarrow> Z \<and> (\<forall>i\<in>t. r`i \<in> A`i)"
proof -
  interpret inner N using M by unfold_locales
  from w t a h obtain g where ng: "N(g)" and g: "\<forall>i\<in>t. g`i \<in> A`i"
    unfolding WOC_in_def by blast
  let ?r = "\<lambda>i\<in>t. g`i"
  have nr: "N(?r)" by (rule N_by, intro closure FN_const [OF N_Ord [OF t]] FN_const [OF ng])
  have f: "?r \<in> t \<rightarrow> Z" using g h by (intro lam_type) blast
  have sub: "?r \<subseteq> d \<times> Z" using fun_is_rel [OF f] td by blast
  have r: "?r \<in> internal_relations(N,d,Z)" unfolding internal_relations_def using nr sub by blast
  show ?thesis by (intro bexI [OF _ r] conjI f ballI) (simp add: g)
qed

theorem internal_row_hits:
  assumes M: "inner_model(N)" and w: "WOC_in(N)"
    and f: "F \<in> surj(e \<times> X,internal_relations(N,d,Z))"
    and t: "Ord(t)" and td: "t \<subseteq> d" and a: "N(A)"
    and h: "\<forall>i\<in>t. A`i \<noteq> 0 \<and> A`i \<subseteq> Z"
  shows "\<exists>u\<in>X. \<exists>j\<in>e. F`\<langle>j,u\<rangle> \<in> t \<rightarrow> Z \<and> (\<forall>i\<in>t. (F`\<langle>j,u\<rangle>)`i \<in> A`i)"
proof -
  from internal_choice_graph [OF M w t td a h] obtain r where
    r: "r \<in> internal_relations(N,d,Z)" "r \<in> t \<rightarrow> Z" "\<forall>i\<in>t. r`i \<in> A`i" by blast
  from f r(1) obtain p where p: "p \<in> e \<times> X" "F`p = r" unfolding surj_def by blast
  from p(1) obtain j u where ju: "p = \<langle>j,u\<rangle>" "j \<in> e" "u \<in> X" by blast
  show ?thesis using r(2,3) p(2) ju(2,3) unfolding ju(1) by blast
qed

thm_oracles internal_catalogue internal_choice_graph internal_row_hits
end
