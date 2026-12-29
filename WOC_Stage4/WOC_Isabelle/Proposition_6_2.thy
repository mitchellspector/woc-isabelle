theory Proposition_6_2
  imports Lemma_6_1
begin

text \<open>
  Proposition 6.2 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433), and the part of Lemma 6.1 about subsets of \<open>X\<close>.

  Assume WOC in V, and let \<open>N\<close> be an inner model of ZF that contains \<open>X\<close>. Then \<open>N\<close> satisfies choice for well-ordered
  families of nonempty subsets of \<open>X\<close>. If \<open>N\<close> satisfies SVC with witness \<open>X\<close>, then \<open>N\<close> satisfies WOC.
\<close>

section \<open>Definitions\<close>

text \<open>WOC and SVC in the class \<open>N\<close>. The notions that occur (ordinal, value of a function, surjection) are the
  same in \<open>N\<close> as in V.\<close>

definition WOC_in :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "WOC_in(N) \<equiv> \<forall>\<eta> A. Ord(\<eta>) \<and> N(A) \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0) \<longrightarrow> (\<exists>g. N(g) \<and> (\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>))"

definition SVC_in :: "[i \<Rightarrow> o, i] \<Rightarrow> o"
  where "SVC_in(N,T) \<equiv> \<forall>a. N(a) \<and> a \<noteq> 0 \<longrightarrow> (\<exists>\<eta> f. Ord(\<eta>) \<and> N(f) \<and> f \<in> surj(\<eta> \<times> T, a))"

section \<open>Least elements\<close>

definition least_in :: "[i,i] \<Rightarrow> i"
  where "least_in(B,s) \<equiv> \<Union>{z\<in>B. \<forall>y\<in>B. y \<noteq> z \<longrightarrow> \<langle>z,y\<rangle> \<in> s}"

lemma least_in_eq:
  assumes "well_ord(W,s)" "B \<subseteq> W" "B \<noteq> 0" shows "(THE z. first(z,B,s)) = least_in(B,s)"
proof -
  from assms have ex: "\<exists>!z. first(z,B,s)" by (rule well_ord_imp_ex1_first)
  then have m: "first(THE z. first(z,B,s), B, s)" by (rule theI)
  have "{z\<in>B. \<forall>y\<in>B. y \<noteq> z \<longrightarrow> \<langle>z,y\<rangle> \<in> s} = {THE z. first(z,B,s)}"
  proof (intro equalityI subsetI)
    fix z assume "z \<in> {z\<in>B. \<forall>y\<in>B. y \<noteq> z \<longrightarrow> \<langle>z,y\<rangle> \<in> s}"
    then have "first(z,B,s)" unfolding first_def by blast
    with ex have "(THE z. first(z,B,s)) = z" by (rule the_equality2)
    then show "z \<in> {THE z. first(z,B,s)}" by simp
  next
    fix z assume "z \<in> {THE z. first(z,B,s)}"
    then have "first(z,B,s)" using m by simp
    then show "z \<in> {z\<in>B. \<forall>y\<in>B. y \<noteq> z \<longrightarrow> \<langle>z,y\<rangle> \<in> s}" unfolding first_def by blast
  qed
  then show ?thesis unfolding least_in_def by simp
qed

lemma least_in_mem: assumes "well_ord(W,s)" "B \<subseteq> W" "B \<noteq> 0" shows "least_in(B,s) \<in> B"
  using the_first_in [OF assms] unfolding least_in_eq [OF assms] .

context inner
begin

lemma FN_least_in [closure]: assumes b: "FN(N,B)" and s: "FN(N,R)" shows "FN(N, \<lambda>e. least_in(B(e),R(e)))"
  unfolding least_in_def by (intro closure FN_app1 [OF b] FN_app1 [OF s])

end

section \<open>Covers of subsets of \<open>X\<close>\<close>

definition CovX :: "[i,i] \<Rightarrow> i"
  where "CovX(\<gamma>,q) \<equiv> {fst(z). z \<in> Cov(\<gamma>,q)}"

definition CovX_order :: "[i,i] \<Rightarrow> i"
  where "CovX_order(\<gamma>,q) \<equiv> first_occ(Cov(\<gamma>,q), Cov_order(\<gamma>,q), \<lambda>z. fst(z))"

definition CoverX :: "i \<Rightarrow> i"
  where "CoverX(\<gamma>) \<equiv> \<lambda>q\<in>VV(\<gamma>). \<langle>CovX(\<gamma>,q), CovX_order(\<gamma>,q)\<rangle>"

lemma Cov_OD: assumes \<gamma>: "csucc(\<omega>) \<le> \<gamma>" shows "OD([q], \<langle>Cov(\<gamma>,q), Cov_order(\<gamma>,q)\<rangle>)"
  by (rule OD_closed2 [of "\<lambda>\<gamma> q. \<langle>Cov(\<gamma>,q), Cov_order(\<gamma>,q)\<rangle>", OF _ OD_ordinal [OF le_Ord2 [OF \<gamma>]] OD_param])
    (intro defn)

lemma CovX_facts:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>"
  shows "CovX(\<gamma>,q) \<subseteq> VV(\<gamma>)" "well_ord(CovX(\<gamma>,q), CovX_order(\<gamma>,q))"
    "q \<in> VV(\<gamma>) \<Longrightarrow> OD([q], \<langle>CovX(\<gamma>,q), CovX_order(\<gamma>,q)\<rangle>)"
    "W \<subseteq> VV(\<gamma>) \<Longrightarrow> well_ord(W,r) \<Longrightarrow> \<exists>q\<in>VV(\<gamma>). W \<subseteq> CovX(\<gamma>,q)"
proof -
  note cov = Cov_facts [OF dc \<gamma>]
  show "CovX(\<gamma>,q) \<subseteq> VV(\<gamma>)" unfolding CovX_def using cov(1) by (blast intro: fst_type)
  show "well_ord(CovX(\<gamma>,q), CovX_order(\<gamma>,q))" unfolding CovX_def CovX_order_def using cov(2) by (rule first_occ_wo)
  show "OD([q], \<langle>CovX(\<gamma>,q), CovX_order(\<gamma>,q)\<rangle>)"
    by (rule OD_closed2 [of "\<lambda>\<gamma> q. \<langle>CovX(\<gamma>,q), CovX_order(\<gamma>,q)\<rangle>", OF _ OD_ordinal [OF le_Ord2 [OF \<gamma>]] OD_param],
        unfold CovX_def CovX_order_def first_occ_def, intro defn)
  show "\<exists>q\<in>VV(\<gamma>). W \<subseteq> CovX(\<gamma>,q)" if W: "W \<subseteq> VV(\<gamma>)" "well_ord(W,r)"
  proof -
    let ?o = "\<lambda>n\<in>\<omega>. 0" and ?h = "\<lambda>z\<in>W \<times> {\<lambda>n\<in>\<omega>. 0}. fst(z)"
    have "?o \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
    then have 1: "W \<times> {?o} \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" using W(1) by blast
    have "?h \<in> inj(W \<times> {?o}, W)" unfolding inj_def by (auto intro: lam_type)
    then have 2: "well_ord(W \<times> {?o}, rvimage(W \<times> {?o}, ?h, r))" using W(2) by (rule well_ord_rvimage)
    from cov(3) [OF 1 2] obtain q where q: "q \<in> VV(\<gamma>)" and WC: "W \<times> {?o} \<subseteq> Cov(\<gamma>,q)" ..
    have "W \<subseteq> CovX(\<gamma>,q)" unfolding CovX_def
    proof
      fix x assume "x \<in> W"
      then have "\<langle>x,?o\<rangle> \<in> Cov(\<gamma>,q)" using WC by blast
      then have "fst(\<langle>x,?o\<rangle>) \<in> {fst(z). z \<in> Cov(\<gamma>,q)}" by (rule RepFunI)
      then show "x \<in> {fst(z). z \<in> Cov(\<gamma>,q)}" by simp
    qed
    then show ?thesis using q by (rule bexI)
  qed
qed

text \<open>The last sentence of Lemma 6.1\<close>

theorem Lemma_6_1_for_X:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and N: "inner_model(N)" "N(VV(\<gamma>))"
  shows "N(CoverX(\<gamma>))" and "q \<in> VV(\<gamma>) \<Longrightarrow> N(CovX(\<gamma>,q))" and "q \<in> VV(\<gamma>) \<Longrightarrow> N(CovX_order(\<gamma>,q))"
proof -
  interpret inner N using N(1) by unfold_locales
  let ?C = "\<lambda>q. fst(Cover(\<gamma>)`q)" and ?R = "\<lambda>q. snd(Cover(\<gamma>)`q)"
  let ?h = "\<lambda>q. \<lambda>a\<in>{fst(z). z\<in>?C(q)}. least_in({z\<in>?C(q). fst(z) = a}, ?R(q))"
  have "\<langle>CovX(\<gamma>,q), CovX_order(\<gamma>,q)\<rangle> = \<langle>{fst(z). z\<in>?C(q)}, rvimage({fst(z). z\<in>?C(q)}, ?h(q), ?R(q))\<rangle>"
    if q: "q \<in> VV(\<gamma>)" for q
  proof -
    have C: "?C(q) = Cov(\<gamma>,q)" "?R(q) = Cov_order(\<gamma>,q)" unfolding Cover_def using q by simp_all
    have "(\<lambda>a\<in>CovX(\<gamma>,q). THE z. first(z, {z\<in>Cov(\<gamma>,q). fst(z) = a}, Cov_order(\<gamma>,q))) =
        (\<lambda>a\<in>CovX(\<gamma>,q). least_in({z\<in>Cov(\<gamma>,q). fst(z) = a}, Cov_order(\<gamma>,q)))"
      by (rule lam_cong [OF refl], rule least_in_eq [OF Cov_facts(2) [OF dc \<gamma>]]) (unfold CovX_def, blast+)
    then show ?thesis unfolding C CovX_order_def first_occ_def CovX_def by simp
  qed
  then have eq: "CoverX(\<gamma>) = (\<lambda>q\<in>VV(\<gamma>). \<langle>{fst(z). z\<in>?C(q)}, rvimage({fst(z). z\<in>?C(q)}, ?h(q), ?R(q))\<rangle>)"
    unfolding CoverX_def by (rule lam_cong [OF refl])
  show C: "N(CoverX(\<gamma>))" unfolding eq
    by (rule N_by, intro closure FN_const [OF Lemma_6_1(1) [OF assms]] FN_const [OF N(2)])
  assume q: "q \<in> VV(\<gamma>)"
  then have "CoverX(\<gamma>)`q = \<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>" unfolding CoverX_def by simp
  moreover have "N(CoverX(\<gamma>)`q)" by (rule N_by, intro closure FN_const [OF C] FN_const [OF mem_N [OF q N(2)]])
  ultimately have "N(\<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>)" by simp
  then show "N(CovX(\<gamma>,q))" "N(CovX_order(\<gamma>,q))" by (rule N_pairD)+
qed

section \<open>Proposition 6.2\<close>

text \<open>Choice in \<open>N\<close> for well-ordered families of nonempty subsets of \<open>X\<close>\<close>

theorem Proposition_6_2_choice:
  assumes woc: "WOC" and N: "inner_model(N)" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and NX: "N(VV(\<gamma>))"
    and \<tau>: "Ord(\<tau>)" and A: "N(A)" and ne: "\<forall>i\<in>\<tau>. A`i \<noteq> 0 \<and> A`i \<subseteq> VV(\<gamma>)"
  shows "\<exists>g. N(g) \<and> (\<forall>i\<in>\<tau>. g`i \<in> A`i)"
proof -
  interpret inner N using N by unfold_locales
  have dc: "DC" using woc by (rule WOC_implies_DC)
  from WOC_choice [OF woc \<tau>, of "\<lambda>i. A`i"] ne obtain c where c: "\<forall>i\<in>\<tau>. c`i \<in> A`i" by blast
  let ?W = "{c`i. i\<in>\<tau>}"
  have 1: "?W \<subseteq> VV(\<gamma>)" using c ne by blast
  have 2: "well_ord(?W, first_occ(\<tau>, Memrel(\<tau>), \<lambda>i. c`i))" using well_ord_Memrel [OF \<tau>] by (rule first_occ_wo)
  from CovX_facts(4) [OF dc \<gamma> 1 2] obtain q where q: "q \<in> VV(\<gamma>)" and WC: "?W \<subseteq> CovX(\<gamma>,q)" ..
  let ?C = "CovX(\<gamma>,q)" and ?R = "CovX_order(\<gamma>,q)"
  note C = Lemma_6_1_for_X(2,3) [OF dc \<gamma> N NX q]
  let ?g = "\<lambda>i\<in>\<tau>. least_in(?C \<inter> A`i, ?R)"
  have "N(?g)" by (rule N_by, intro closure FN_const [OF C(1)] FN_const [OF C(2)] FN_const [OF A] FN_const [OF N_Ord [OF \<tau>]])
  moreover have "\<forall>i\<in>\<tau>. ?g`i \<in> A`i"
  proof
    fix i assume i: "i \<in> \<tau>"
    have "c`i \<in> ?C \<inter> A`i" using c i WC by blast
    then have "least_in(?C \<inter> A`i, ?R) \<in> ?C \<inter> A`i" by (intro least_in_mem [OF CovX_facts(2) [OF dc \<gamma>]]) blast+
    then show "?g`i \<in> A`i" using i by simp
  qed
  ultimately show ?thesis by blast
qed

text \<open>If \<open>N\<close> satisfies SVC with witness \<open>X\<close>, then \<open>N\<close> satisfies WOC.\<close>

theorem Proposition_6_2:
  assumes woc: "WOC" and N: "inner_model(N)" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and NX: "N(VV(\<gamma>))"
    and svc: "SVC_in(N, VV(\<gamma>))"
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
    ultimately obtain \<zeta> F where \<zeta>: "Ord(\<zeta>)" and F: "N(F)" "F \<in> surj(\<zeta> \<times> VV(\<gamma>), ?a)" using svc unfolding SVC_in_def by blast
    let ?m = "\<lambda>\<xi>. \<mu> \<alpha>. \<alpha> \<in> \<zeta> \<and> (\<exists>x\<in>VV(\<gamma>). F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>)"
    let ?B = "\<lambda>\<xi>\<in>\<eta>. {x\<in>VV(\<gamma>). F`\<langle>?m(\<xi>),x\<rangle> \<in> A`\<xi>}"
    note par = FN_const [OF A] FN_const [OF N\<eta>] FN_const [OF F(1)] FN_const [OF N_Ord [OF \<zeta>]] FN_const [OF NX]
    have "N(?B)" by (rule N_by, intro closure par)
    moreover have "\<forall>\<xi>\<in>\<eta>. ?B`\<xi> \<noteq> 0 \<and> ?B`\<xi> \<subseteq> VV(\<gamma>)"
    proof
      fix \<xi> assume \<xi>: "\<xi> \<in> \<eta>"
      then obtain y where y: "y \<in> A`\<xi>" using ne by blast
      then have "y \<in> ?a" using \<xi> by blast
      with F(2) obtain p where p: "p \<in> \<zeta> \<times> VV(\<gamma>)" "F`p = y" unfolding surj_def by blast
      then obtain \<alpha> x where \<alpha>x: "p = \<langle>\<alpha>,x\<rangle>" "\<alpha> \<in> \<zeta>" "x \<in> VV(\<gamma>)" by blast
      have "\<exists>x\<in>VV(\<gamma>). F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>" using \<alpha>x(3) y p(2) unfolding \<alpha>x(1) by blast
      with \<alpha>x(2) have "\<alpha> \<in> \<zeta> \<and> (\<exists>x\<in>VV(\<gamma>). F`\<langle>\<alpha>,x\<rangle> \<in> A`\<xi>)" by blast
      then have "?m(\<xi>) \<in> \<zeta> \<and> (\<exists>x\<in>VV(\<gamma>). F`\<langle>?m(\<xi>),x\<rangle> \<in> A`\<xi>)" using Ord_in_Ord [OF \<zeta> \<alpha>x(2)] by (rule LeastI)
      then show "?B`\<xi> \<noteq> 0 \<and> ?B`\<xi> \<subseteq> VV(\<gamma>)" using \<xi> by auto
    qed
    ultimately obtain h where h: "N(h)" "\<forall>\<xi>\<in>\<eta>. h`\<xi> \<in> ?B`\<xi>" using Proposition_6_2_choice [OF woc N \<gamma> NX \<eta>] by blast
    let ?g = "\<lambda>\<xi>\<in>\<eta>. F`\<langle>?m(\<xi>),h`\<xi>\<rangle>"
    have "N(?g)" by (rule N_by, intro closure par FN_const [OF h(1)])
    moreover have "\<forall>\<xi>\<in>\<eta>. ?g`\<xi> \<in> A`\<xi>" using h(2) by simp
    ultimately show ?thesis by blast
  qed
qed

end
