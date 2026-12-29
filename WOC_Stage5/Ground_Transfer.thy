theory Ground_Transfer
  imports Ground_Cover
begin

section \<open>Proposition 6.2 with a common ground\<close>

text \<open>The final SVC reduction is the argument in Opus's Proposition_6_2,
  factored off from the production of the ordered cover.\<close>

theorem SVC_reduction:
  assumes N: "inner_model(N)" and NX: "N(X)" and svc: "SVC_in(N,X)"
    and choice: "\<And>a A. Ord(a) \<Longrightarrow> N(A) \<Longrightarrow> (\<forall>i\<in>a. A`i \<noteq> 0 \<and> A`i \<subseteq> X) \<Longrightarrow>
       \<exists>h. N(h) \<and> (\<forall>i\<in>a. h`i \<in> A`i)"
  shows "WOC_in(N)"
  unfolding WOC_in_def
proof (intro allI impI, elim conjE)
  fix \<eta> A assume \<eta>: "Ord(\<eta>)" and A: "N(A)" and ne: "\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0"
  interpret inner N using N by unfold_locales
  have N\<eta>: "N(\<eta>)" using \<eta> by (rule N_Ord)
  show "\<exists>g. N(g) \<and> (\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>)"
  proof (cases "\<eta> = 0")
    case True then show ?thesis using N_0 by blast
  next
    case False
    let ?a = "\<Union>\<xi>\<in>\<eta>. A`\<xi>"
    have "N(?a)" by (rule N_by, intro closure FN_const [OF A] FN_const [OF N\<eta>])
    moreover have "?a \<noteq> 0"
    proof -
      have 0: "0 \<in> \<eta>" using \<eta> False by (rule Ord_0_lt [THEN ltD])
      with ne obtain y where "y \<in> A`0" by blast
      with 0 have "y \<in> ?a" by (rule UN_I)
      then show ?thesis by (rule not_emptyI)
    qed
    ultimately obtain \<zeta> F where \<zeta>: "Ord(\<zeta>)" and F: "N(F)" "F \<in> surj(\<zeta> \<times> X, ?a)" using svc unfolding SVC_in_def by blast
    let ?m = "\<lambda>\<xi>. \<mu> \<alpha>. \<alpha> \<in> \<zeta> \<and> (\<exists>x\<in>X. F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>)"
    let ?B = "\<lambda>\<xi>\<in>\<eta>. {x\<in>X. F`\<langle>?m(\<xi>),x\<rangle> \<in> A`\<xi>}"
    note par = FN_const [OF A] FN_const [OF N\<eta>] FN_const [OF F(1)] FN_const [OF N_Ord [OF \<zeta>]] FN_const [OF NX]
    have "N(?B)" by (rule N_by, intro closure par)
    moreover have "\<forall>\<xi>\<in>\<eta>. ?B`\<xi> \<noteq> 0 \<and> ?B`\<xi> \<subseteq> X"
    proof
      fix \<xi> assume \<xi>: "\<xi> \<in> \<eta>"
      then obtain y where y: "y \<in> A`\<xi>" using ne by blast
      then have "y \<in> ?a" using \<xi> by blast
      with F(2) obtain p where p: "p \<in> \<zeta> \<times> X" "F`p = y" unfolding surj_def by blast
      then obtain \<alpha> x where \<alpha>x: "p = \<langle>\<alpha>,x\<rangle>" "\<alpha> \<in> \<zeta>" "x \<in> X" by blast
      have "\<exists>x\<in>X. F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>" using \<alpha>x(3) y p(2) unfolding \<alpha>x(1) by blast
      with \<alpha>x(2) have "\<alpha> \<in> \<zeta> \<and> (\<exists>x\<in>X. F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>)" by blast
      then have "?m(\<xi>) \<in> \<zeta> \<and> (\<exists>x\<in>X. F`\<langle>?m(\<xi>),x\<rangle> \<in> A`\<xi>)" using Ord_in_Ord [OF \<zeta> \<alpha>x(2)] by (rule LeastI)
      then show "?B`\<xi> \<noteq> 0 \<and> ?B`\<xi> \<subseteq> X" using \<xi> by auto
    qed
    ultimately obtain h where h: "N(h)" "\<forall>\<xi>\<in>\<eta>. h`\<xi> \<in> ?B`\<xi>" using choice [OF \<eta>] by blast
    let ?g = "\<lambda>\<xi>\<in>\<eta>. F`\<langle>?m(\<xi>),h`\<xi>\<rangle>"
    have "N(?g)" by (rule N_by, intro closure par FN_const [OF h(1)])
    moreover have "\<forall>\<xi>\<in>\<eta>. ?g`\<xi> \<in> A`\<xi>" using h(2) by simp
    ultimately show ?thesis by blast
  qed
qed

context ground_segment
begin

theorem ground_transfer:
  assumes w: "WOC_in(V)" and m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)"
    and wf: "\<And>U A. V(U) \<Longrightarrow> V(A) \<Longrightarrow> unbounded_in(k,A) \<Longrightarrow> wf(gless(U,k,A))"
    and svc: "SVC_in(N,XG)"
  shows "WOC_in(N)"
proof (rule SVC_reduction [OF m nx svc])
  interpret M: inner N using m by unfold_locales
  fix a A assume a: "Ord(a)" and A: "N(A)" and ne: "\<forall>i\<in>a. A`i \<noteq> 0 \<and> A`i \<subseteq> XG"
  from w a nv [OF A] ne obtain c where c: "V(c)" and hit: "\<forall>i\<in>a. c`i \<in> A`i" unfolding WOC_in_def by blast
  have sub: "c`i\<in>XG" if "i\<in>a" for i using that hit ne by blast
  from ground_ordered_cover [OF m nv nx wf a c sub] obtain C r where
    C: "N(C)" and r: "N(r)" and wo: "well_ord(C,r)" and cov: "\<forall>i\<in>a. c`i \<in> C" by blast
  let ?h = "\<lambda>i\<in>a. least_in(C \<inter> A`i,r)"
  have "N(?h)" by (rule M.N_by, intro closure M.FN_const [OF C] M.FN_const [OF r]
      M.FN_const [OF A] M.FN_const [OF M.N_Ord [OF a]])
  moreover have "\<forall>i\<in>a. ?h`i \<in> A`i"
  proof
    fix i assume i: "i\<in>a"
    have "c`i \<in> C \<inter> A`i" using hit i cov by blast
    then have "least_in(C \<inter> A`i,r) \<in> C \<inter> A`i" by (intro least_in_mem [OF wo]) blast+
    then show "?h`i \<in> A`i" using i by simp
  qed
  ultimately show "\<exists>h. N(h) \<and> (\<forall>i\<in>a. h`i \<in> A`i)" by blast
qed

end
end
