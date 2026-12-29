theory Lemma_6_1
  imports Inner_Model_Recursion Theorem_5_3
begin

text \<open>
  Lemma 6.1 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433).

  Let \<open>N\<close> be an inner model of ZF that contains \<open>X = V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>1\<^sub>)\<close>. For every \<open>u \<in> X\<close>, the ordered cover \<open>(C\<^sub>u,R\<^sub>u)\<close>
  constructed in the file \<open>Corollary_5_6\<close> belongs to \<open>N\<close>, and so does the function on \<open>X\<close> that takes \<open>u\<close> to \<open>(C\<^sub>u,R\<^sub>u)\<close>.
  The point is that every function from \<open>\<omega>\<^sub>1\<close> to the ordinal \<open>\<theta>\<close> of the construction belongs to \<open>N\<close>, because it can be
  recovered from a subset of \<open>V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>\<omega>\<^sub>1\<^sub>)\<close>.
\<close>

section \<open>More rules for inner models\<close>

context inner
begin

lemma FN_rvimage [closure]:
  assumes a: "FN(N,A)" and f: "FN(N,F)" and r: "FN(N,R)" shows "FN(N, \<lambda>e. rvimage(A(e),F(e),R(e)))"
proof -
  have eq: "rvimage(A,f,r) = {z\<in>A \<times> A. \<langle>f`fst(z),f`snd(z)\<rangle> \<in> r}" for A f r unfolding rvimage_def by auto
  show ?thesis unfolding eq by (intro closure FN_app1 [OF a] FN_app1 [OF f] FN_app1 [OF r])
qed

lemma FN_rmult [closure]:
  assumes a: "FN(N,A)" and r: "FN(N,R)" and b: "FN(N,B)" and s: "FN(N,Q)"
  shows "FN(N, \<lambda>e. rmult(A(e),R(e),B(e),Q(e)))"
proof -
  have eq: "rmult(A,r,B,s) = {z\<in>(A \<times> B) \<times> (A \<times> B). \<langle>fst(fst(z)),fst(snd(z))\<rangle> \<in> r \<or>
      (fst(fst(z)) = fst(snd(z)) \<and> \<langle>snd(fst(z)),snd(snd(z))\<rangle> \<in> s)}" for A r B s unfolding rmult_def by auto
  show ?thesis unfolding eq by (intro closure FN_app1 [OF a] FN_app1 [OF r] FN_app1 [OF b] FN_app1 [OF s])
qed

lemma SEP_unbounded_in [closure]:
  assumes a: "FN(N,A)" and b: "FN(N,B)" shows "SEP(N, \<lambda>e. unbounded_in(A(e),B(e)))"
  unfolding unbounded_in_def by (intro closure FN_app1 [OF a] FN_app1 [OF b])

end

section \<open>The setting\<close>

locale cover_in_model = cover_construction \<kappa> \<gamma> + inner N for \<kappa> \<gamma> N +
  assumes NX: "N(Vset(succ(\<gamma> ++ \<kappa>)))"
begin

text \<open>\<open>N\<close> contains every subset of \<open>V\<^sub>\<delta>\<close>.\<close>

lemma N_sub: "a \<subseteq> Vset(\<delta>) \<Longrightarrow> N(a)"
  by (rule mem_N [OF _ NX]) (unfold X_eq, blast)

lemma N_ords: "N(\<kappa>)" "N(\<gamma>)"
  using ords by (simp_all add: N_Ord)

lemma \<kappa>_V: "i \<in> \<kappa> \<Longrightarrow> i \<in> Vset(\<delta>)"
  using ords(1) by (intro V_ord lt_trans [OF ltI \<kappa>\<delta>])

lemma pair_V: "a \<in> Vset(\<delta>) \<Longrightarrow> b \<in> Vset(\<delta>) \<Longrightarrow> \<langle>a,b\<rangle> \<in> Vset(\<delta>)"
  using Limit_\<delta> by (intro Pair_in_VLimit)

lemma N_Pow_\<kappa>: "N(Pow(\<kappa>))"
proof -
  have "N(x)" if "x \<in> Pow(\<kappa>)" for x using that \<kappa>_V by (intro N_sub) blast
  then have "Pow(\<kappa>) = {x\<in>Pow(\<kappa>). N(x)}" by blast
  moreover have "N({x\<in>Pow(\<kappa>). N(x)})" by (rule N_by, intro closure FN_const [OF N_ords(1)])
  ultimately show ?thesis by simp
qed

lemma N_Baire: "N(\<omega> \<rightarrow> \<omega>)"
proof (rule N_by, rule FN_set [of "\<lambda>x e. x \<in> \<omega> \<rightarrow> \<omega>"])
  show "SEP(N, \<lambda>d. fst(d) \<in> \<omega> \<rightarrow> \<omega>)" by (intro closure)
  have \<omega>: "n \<in> Vset(\<delta>)" if "n \<in> \<omega>" for n using \<kappa>_V \<omega>\<kappa> that ords(1) by (blast intro: Ord_trans)
  have "N(x)" if "x \<in> \<omega> \<rightarrow> \<omega>" for x
  proof (rule N_sub)
    have "x \<subseteq> \<omega> \<times> \<omega>" using that by (rule fun_is_rel)
    then show "x \<subseteq> Vset(\<delta>)" using \<omega> pair_V by blast
  qed
  then show "x \<in> \<omega> \<rightarrow> \<omega> \<longleftrightarrow> N(x) \<and> x \<in> \<omega> \<rightarrow> \<omega>" for x by blast
qed

lemma N_Z: "N(Z)"
  by (rule goedel(2) [OF NX N_Baire])

lemma proj_rank: "proj(i,z) = \<langle>{x\<in>fst(z). rank(x) < \<gamma> ++ i}, snd(z)\<rangle>"
proof -
  have "x \<in> Vset(\<gamma> ++ i) \<longleftrightarrow> rank(x) < \<gamma> ++ i" for x
  proof
    show "x \<in> Vset(\<gamma> ++ i) \<Longrightarrow> rank(x) < \<gamma> ++ i" by (rule VsetD) simp_all
    show "rank(x) < \<gamma> ++ i \<Longrightarrow> x \<in> Vset(\<gamma> ++ i)" by (rule VsetI)
  qed
  then have "fst(z) \<inter> Vset(\<gamma> ++ i) = {x\<in>fst(z). rank(x) < \<gamma> ++ i}" by blast
  then show ?thesis unfolding proj_def by simp
qed

lemma FN_proj: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. proj(A(e),B(e)))"
  unfolding proj_rank by (intro closure FN_app1 [OF a] FN_app1 [OF b] FN_const [OF N_ords(2)])

text \<open>The sets \<open>L\<^sub>i\<close> given by an element of \<open>X\<close> are subsets of \<open>V\<^sub>\<delta>\<close>.\<close>

lemma fld_V: assumes uX: "u \<in> X" and v: "v \<in> fld(u,i)" shows "v \<in> Vset(\<delta>)"
proof -
  have t: "y \<in> Vset(\<delta>)" if "y \<in> x" "x \<in> Vset(\<delta>)" for x y
    using Transset_Vset [of \<delta>] that unfolding Transset_def by blast
  have uV: "u \<subseteq> Vset(\<delta>)" using uX unfolding X_eq by blast
  from pair_or_not [of "u`i"] show ?thesis
  proof (elim disjE exE conjE)
    fix a b assume ab: "u`i = \<langle>a,b\<rangle>"
    then have va: "v \<in> a" using v unfolding fld_def by simp
    have "{a,b} \<in> u`i" unfolding ab Pair_def by simp
    then obtain y where y: "\<langle>i,y\<rangle> \<in> u" "{a,b} \<in> y" unfolding apply_def by blast
    have "{i,y} \<in> \<langle>i,y\<rangle>" unfolding Pair_def by simp
    then have "{i,y} \<in> Vset(\<delta>)" using subsetD [OF uV y(1)] by (rule t)
    then have "y \<in> Vset(\<delta>)" by (rule t [rotated]) simp
    with y(2) have "{a,b} \<in> Vset(\<delta>)" by (rule t)
    then have "a \<in> Vset(\<delta>)" by (rule t [rotated]) simp
    with va show ?thesis by (rule t)
  next
    assume "fst(u`i) = 0" with v show ?thesis unfolding fld_def by simp
  qed
qed

end

section \<open>One code\<close>

locale coded_cover = cover_in_model \<kappa> \<gamma> N for \<kappa> \<gamma> N +
  fixes u :: i
  assumes uX: "u \<in> Vset(succ(\<gamma> ++ \<kappa>))" and u: "code(u)"
begin

lemma N_u: "N(u)"
  using uX NX by (rule mem_N)

lemma FN_fld: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. fld(u,A(e)))" "FN(N, \<lambda>e. rel(u,A(e)))"
  unfolding fld_def rel_def by (intro closure a FN_const [OF N_u])+

text \<open>The positions in the well-ordered sets \<open>L\<^sub>i\<close>\<close>

definition posn :: i
  where "posn \<equiv> \<lambda>i\<in>\<kappa>. ordermap(fld(u,i), rel(u,i))"

lemma N_posn: "N(posn)"
proof -
  let ?A = "\<lambda>i. if i \<in> \<kappa> then fld(u,i) else 0" and ?R = "\<lambda>i. if i \<in> \<kappa> then rel(u,i) else 0"
  have 1: "FN(N,?A)" "FN(N,?R)" by (intro closure FN_fld FN_const [OF N_ords(1)])+
  have "well_ord(?A(i),?R(i))" for i using codeD(1) [OF u] by (cases "i \<in> \<kappa>") (simp_all add: well_ord_0)
  then have o: "FN(N, \<lambda>i. ordermap(?A(i),?R(i)))" by (intro FN_ordermap 1)
  have "posn = (\<lambda>i\<in>\<kappa>. ordermap(?A(i),?R(i)))" unfolding posn_def by (rule lam_cong [OF refl]) simp
  moreover have "N(\<lambda>i\<in>\<kappa>. ordermap(?A(i),?R(i)))"
    by (rule N_by, rule FN_Lambda [OF FN_const [OF N_ords(1)] FN_app1 [OF o FN_fst_0]])
  ultimately show ?thesis by simp
qed

abbreviation \<sigma> :: i where "\<sigma> \<equiv> \<Union>i\<in>\<kappa>. ordertype(fld(u,i), rel(u,i))"

lemma posn_type: "i \<in> \<kappa> \<Longrightarrow> posn`i ``fld(u,i) = ordertype(fld(u,i), rel(u,i))"
  unfolding posn_def ordertype_def by simp

lemma N_height: "N(\<sigma>)" "N(height(u))"
proof -
  have "\<sigma> = (\<Union>i\<in>\<kappa>. posn`i ``fld(u,i))" by (rule UN_cong [OF refl]) (simp add: posn_type)
  moreover have "N(\<Union>i\<in>\<kappa>. posn`i ``fld(u,i))"
    by (rule N_by, intro closure FN_fld FN_const [OF N_posn] FN_const [OF N_ords(1)])
  ultimately show s: "N(\<sigma>)" by simp
  show "N(height(u))" unfolding height_def by (rule N_by, intro closure FN_const [OF s])
qed

text \<open>Every function from \<open>\<kappa>\<close> to \<open>\<theta>\<close> is in \<open>N\<close>. The value \<open>f(j)\<close> is either the position of some \<open>v\<close> in one of the \<open>L\<^sub>i\<close>,
  or it is the largest element of \<open>\<theta>\<close>. The set of all triples \<open>\<langle>j,\<langle>i,v\<rangle>\<rangle>\<close> that arise is a subset of \<open>V\<^sub>\<delta>\<close>.\<close>

lemma UN_const: assumes "\<forall>t\<in>T. g(t) = c" "t \<in> T" shows "(\<Union>t\<in>T. g(t)) = c"
  using assms by blast

lemma fun_N: assumes f: "f \<in> \<kappa> \<rightarrow> height(u)" shows "N(f)"
proof -
  let ?S = "{t\<in>Vset(\<delta>). \<exists>j\<in>\<kappa>. \<exists>i\<in>\<kappa>. \<exists>v\<in>fld(u,i). t = \<langle>j,\<langle>i,v\<rangle>\<rangle> \<and> posn`i`v = f`j}"
  let ?g = "\<lambda>j\<in>\<kappa>. if \<exists>t\<in>?S. fst(t) = j then \<Union>t\<in>{t\<in>?S. fst(t) = j}. posn`fst(snd(t))`snd(snd(t)) else \<sigma>"
  have S: "N(?S)" by (rule N_sub) blast
  have "N(?g)" by (rule N_by, intro closure FN_const [OF S] FN_const [OF N_posn] FN_const [OF N_ords(1)] FN_const [OF N_height(1)])
  moreover have "f = ?g"
  proof (rule fun_extension [OF f])
    show "?g \<in> (\<Prod>j\<in>\<kappa>. {?g`j})" by (rule lam_type) simp
    fix j assume j: "j \<in> \<kappa>"
    have val: "posn`fst(snd(t))`snd(snd(t)) = f`j" if "t \<in> ?S" "fst(t) = j" for t using that by auto
    show "f`j = ?g`j"
    proof (cases "\<exists>t\<in>?S. fst(t) = j")
      case True
      then obtain t where t: "t \<in> {t\<in>?S. fst(t) = j}" by blast
      have "\<forall>t\<in>{t\<in>?S. fst(t) = j}. posn`fst(snd(t))`snd(snd(t)) = f`j"
        by (rule ballI, erule CollectE, rule val)
      then have "(\<Union>t\<in>{t\<in>?S. fst(t) = j}. posn`fst(snd(t))`snd(snd(t))) = f`j" using t by (rule UN_const)
      then show ?thesis unfolding beta [OF j] if_P [OF True] by (rule sym)
    next
      case False
      have "f`j \<notin> \<sigma>"
      proof
        assume "f`j \<in> \<sigma>"
        then obtain i where i: "i \<in> \<kappa>" and "f`j \<in> ordertype(fld(u,i), rel(u,i))" by blast
        then have "f`j \<in> ordermap(fld(u,i), rel(u,i))``fld(u,i)" unfolding ordertype_def by simp
        then obtain v where v: "v \<in> fld(u,i)" "f`j = ordermap(fld(u,i), rel(u,i))`v"
          unfolding image_fun [OF ordermap_type subset_refl] by blast
        then have "posn`i`v = f`j" using i by (simp add: posn_def)
        moreover have "\<langle>j,\<langle>i,v\<rangle>\<rangle> \<in> Vset(\<delta>)" using \<kappa>_V [OF j] \<kappa>_V [OF i] fld_V [OF uX v(1)] by (intro pair_V)
        ultimately have "\<langle>j,\<langle>i,v\<rangle>\<rangle> \<in> ?S" using i j v(1) by blast
        then have "\<exists>t\<in>?S. fst(t) = j" by (rule bexI [rotated]) simp
        with False show False ..
      qed
      moreover have "f`j \<in> height(u)" using f j by (rule apply_type)
      ultimately have "f`j = \<sigma>" unfolding height_def by blast
      then show ?thesis unfolding beta [OF j] if_not_P [OF False] .
    qed
  qed
  ultimately show ?thesis by (simp only:)
qed

lemma N_funs: "N(\<kappa> \<rightarrow> height(u))"
proof (rule N_by, rule FN_set [of "\<lambda>x e. x \<in> \<kappa> \<rightarrow> height(u)"])
  show "SEP(N, \<lambda>d. fst(d) \<in> \<kappa> \<rightarrow> height(u))" by (intro closure FN_const [OF N_ords(1)] FN_const [OF N_height(2)])
  show "x \<in> \<kappa> \<rightarrow> height(u) \<longleftrightarrow> N(x) \<and> x \<in> \<kappa> \<rightarrow> height(u)" for x using fun_N by blast
qed

end

section \<open>All codes at once\<close>

text \<open>The steps of the construction are carried out in \<open>N\<close> for all codes in \<open>X\<close> at once. Each of the following sets is
  equal to the corresponding set of the construction if \<open>u\<close> is a code, and it is chosen so that it is defined for
  every \<open>u \<in> N\<close>.\<close>

context cover_in_model
begin

abbreviation good :: "i \<Rightarrow> o" where "good(u) \<equiv> u \<in> X \<and> code(u)"

lemma good_cover: "good(u) \<Longrightarrow> coded_cover(\<kappa>,\<gamma>,N,u)"
  by unfold_locales blast+

lemma wf_on_V:
  assumes A: "A \<subseteq> Vset(\<delta>)"
  shows "wf[A](r) \<longleftrightarrow> (\<forall>Z\<in>X. Z \<subseteq> A \<and> Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r))"
proof
  assume w: "wf[A](r)"
  show "\<forall>Z\<in>X. Z \<subseteq> A \<and> Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r)"
  proof (intro ballI impI, elim conjE)
    fix Z assume Z: "Z \<subseteq> A" "Z \<noteq> 0"
    from w Z(2) obtain x where x: "x \<in> Z" "\<forall>y. \<langle>y,x\<rangle> \<in> r \<inter> A \<times> A \<longrightarrow> y \<notin> Z" unfolding wf_on_def wf_def by blast
    then have "\<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r" using Z(1) by blast
    with x(1) show "\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r" by blast
  qed
next
  assume h: "\<forall>Z\<in>X. Z \<subseteq> A \<and> Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r)"
  show "wf[A](r)" unfolding wf_on_def wf_def
  proof (intro allI)
    fix Z
    show "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> r \<inter> A \<times> A \<longrightarrow> y \<notin> Z)"
    proof (cases "Z \<inter> A = 0")
      case True then show ?thesis by blast
    next
      case False
      have "Z \<inter> A \<in> X" unfolding X_eq using A by blast
      with h False obtain x where "x \<in> Z \<inter> A" "\<forall>y\<in>Z \<inter> A. \<langle>y,x\<rangle> \<notin> r" by blast
      then show ?thesis by blast
    qed
  qed
qed

lemma FN_part: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. fld(A(e),B(e)))" "FN(N, \<lambda>e. rel(A(e),B(e)))"
  unfolding fld_def rel_def by (intro closure a b)+

lemma SEP_good [closure]: assumes a: "FN(N,A)" shows "SEP(N, \<lambda>e. good(A(e)))"
proof -
  let ?w = "\<lambda>A r. (\<forall>x\<in>A. \<langle>x,x\<rangle> \<notin> r) \<and> (\<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. \<langle>x,y\<rangle> \<in> r \<longrightarrow> \<langle>y,z\<rangle> \<in> r \<longrightarrow> \<langle>x,z\<rangle> \<in> r) \<and>
      (\<forall>x\<in>A. \<forall>y\<in>A. \<langle>x,y\<rangle> \<in> r \<or> x = y \<or> \<langle>y,x\<rangle> \<in> r) \<and> (\<forall>Z\<in>X. Z \<subseteq> A \<and> Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> r))"
  have eq: "good(u) \<longleftrightarrow> u \<in> X \<and> (\<forall>i\<in>succ(\<kappa>). ?w(fld(u,i), rel(u,i)))" for u
  proof (rule conj_cong [OF iff_refl])
    assume u: "u \<in> X"
    show "code(u) \<longleftrightarrow> (\<forall>i\<in>succ(\<kappa>). ?w(fld(u,i), rel(u,i)))" unfolding code_def
    proof (rule ball_cong [OF refl])
      fix i
      have "fld(u,i) \<subseteq> Vset(\<delta>)" using fld_V [OF u] by blast
      then have w: "wf[fld(u,i)](rel(u,i)) \<longleftrightarrow> (\<forall>Z\<in>X. Z \<subseteq> fld(u,i) \<and> Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> rel(u,i)))"
        by (rule wf_on_V)
      show "well_ord(fld(u,i), rel(u,i)) \<longleftrightarrow> ?w(fld(u,i), rel(u,i))"
        unfolding well_ord_def tot_ord_def part_ord_def irrefl_def trans_on_def linear_def w by (simp only: conj_simps)
    qed
  qed
  show ?thesis unfolding eq
    by (intro closure FN_part FN_app1 [OF a] a FN_const [OF NX] FN_const [OF N_ords(1)])
qed

text \<open>The well-ordered sets \<open>L\<^sub>i\<close>, the positions in them, and \<open>\<theta>\<close>\<close>

definition Fl :: "[i,i] \<Rightarrow> i" where "Fl(u,i) \<equiv> if good(u) \<and> i \<in> \<kappa> then fld(u,i) else 0"
definition Rl :: "[i,i] \<Rightarrow> i" where "Rl(u,i) \<equiv> if good(u) \<and> i \<in> \<kappa> then rel(u,i) else 0"
definition Po :: "i \<Rightarrow> i" where "Po(u) \<equiv> \<lambda>i\<in>\<kappa>. ordermap(Fl(u,i), Rl(u,i))"
definition He :: "i \<Rightarrow> i" where "He(u) \<equiv> if good(u) then succ(\<Union>i\<in>\<kappa>. Po(u)`i``Fl(u,i)) else 0"

lemma FN_Fl: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. Fl(A(e),B(e)))" "FN(N, \<lambda>e. Rl(A(e),B(e)))"
  unfolding Fl_def Rl_def by (intro closure FN_part a b FN_const [OF N_ords(1)])+

lemma FN_Po: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. Po(A(e)))"
proof (rule FN_app1 [OF _ a])
  have w: "well_ord(Fl(snd(d),fst(d)), Rl(snd(d),fst(d)))" for d
    using codeD(1) [of "snd(d)" "fst(d)"] unfolding Fl_def Rl_def by (simp add: well_ord_0)
  have "FN(N, \<lambda>d. ordermap(Fl(snd(d),fst(d)), Rl(snd(d),fst(d))))" by (rule FN_ordermap [OF _ _ w]) (intro closure FN_Fl)+
  then show "FN(N,Po)" unfolding Po_def by (rule FN_Lambda [OF FN_const [OF N_ords(1)]])
qed

lemma FN_He: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. He(A(e)))"
  by (rule FN_app1 [OF _ a], unfold He_def, intro closure FN_Po FN_Fl FN_const [OF N_ords(1)])

lemma Po_eq: assumes u: "good(u)" and i: "i \<in> \<kappa>" shows "Po(u)`i = ordermap(fld(u,i), rel(u,i))"
  using assms unfolding Po_def Fl_def Rl_def by simp

lemma He_eq: assumes u: "good(u)" shows "He(u) = height(u)"
proof -
  have "Po(u)`i``Fl(u,i) = ordertype(fld(u,i), rel(u,i))" if "i \<in> \<kappa>" for i
    unfolding Po_eq [OF u that] ordertype_def Fl_def using u that by simp
  then have "(\<Union>i\<in>\<kappa>. Po(u)`i``Fl(u,i)) = (\<Union>i\<in>\<kappa>. ordertype(fld(u,i), rel(u,i)))" by (rule UN_cong [OF refl])
  then show ?thesis unfolding He_def height_def using u by simp
qed

text \<open>The set of functions from \<open>\<kappa>\<close> to \<open>\<theta>\<close>, and the ranks. The ranks computed in \<open>N\<close> are the ranks computed in V.\<close>

definition Fu :: "i \<Rightarrow> i" where "Fu(u) \<equiv> if good(u) then \<kappa> \<rightarrow> He(u) else 0"
definition Le :: "[i,i] \<Rightarrow> i" where "Le(u,A) \<equiv> if good(u) \<and> unbounded_in(\<kappa>,A)
    then {p \<in> Fu(u) \<times> Fu(u). \<exists>j\<in>\<kappa>. \<forall>i\<in>A. j \<le> i \<longrightarrow> fst(p)`i < snd(p)`i} else 0"
definition Ra :: "[i,i,i] \<Rightarrow> i" where "Ra(u,A,f) \<equiv> if good(u) \<and> unbounded_in(\<kappa>,A) then rank_on(\<kappa>, height(u), A, f) else 0"

lemma FN_Fu: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. Fu(A(e)))"
proof (rule FN_app1 [OF _ a], rule FN_set [of "\<lambda>x u. good(u) \<and> x \<in> \<kappa> \<rightarrow> He(u)"])
  show "SEP(N, \<lambda>d. good(snd(d)) \<and> fst(d) \<in> \<kappa> \<rightarrow> He(snd(d)))" by (intro closure FN_He FN_const [OF N_ords(1)])
  fix x u
  have "N(x)" if u: "good(u)" and x: "x \<in> \<kappa> \<rightarrow> He(u)"
    using coded_cover.fun_N [OF good_cover [OF u]] x unfolding He_eq [OF u] .
  then show "x \<in> Fu(u) \<longleftrightarrow> N(x) \<and> good(u) \<and> x \<in> \<kappa> \<rightarrow> He(u)" unfolding Fu_def by auto
qed

lemma FN_Le: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. Le(A(e),B(e)))"
  by (rule FN_app2 [OF _ a b], unfold Le_def, intro closure FN_Fu FN_const [OF N_ords(1)])

lemma Le_eq: assumes "good(u)" "unbounded_in(\<kappa>,A)" shows "Le(u,A) = less_mod(\<kappa>, height(u), A)"
  using assms He_eq [OF assms(1)] unfolding Le_def Fu_def less_mod_def by simp

lemma FN_Ra: assumes a: "FN(N,A)" and b: "FN(N,B)" and c: "FN(N,C)" shows "FN(N, \<lambda>e. Ra(A(e),B(e),C(e)))"
proof -
  let ?R = "\<lambda>e. Le(fst(e),snd(e))" and ?G = "\<lambda>f e. Ra(fst(e),snd(e),f)"
  have g: "FN(N, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule wf_recursion [of ?R "\<lambda>x f e. \<Union>y\<in>domain(f). succ(f`y)" ?G])
    show "FN(N,?R)" by (intro closure FN_Le)
    show wf: "wf(?R(e))" for e
    proof (cases "good(fst(e)) \<and> unbounded_in(\<kappa>,snd(e))")
      case True
      interpret r: rank_setup \<kappa> "height(fst(e))" using True by (intro ranks) blast
      show ?thesis using True r.wf_less_mod [of "snd(e)"] by (simp add: Le_eq)
    next
      case False
      have "wf(0)" unfolding wf_def by blast
      then show ?thesis unfolding Le_def if_not_P [OF False] .
    qed
    show "FN(N, \<lambda>d. \<Union>y\<in>domain(fst(snd(d))). succ(fst(snd(d))`y))" by (intro closure)
    fix f e
    show "?G(f,e) = (\<Union>y\<in>domain(\<lambda>g\<in>?R(e)-``{f}. ?G(g,e)). succ((\<lambda>g\<in>?R(e)-``{f}. ?G(g,e))`y))"
    proof (cases "good(fst(e)) \<and> unbounded_in(\<kappa>,snd(e))")
      case True
      then have t: "good(fst(e))" "unbounded_in(\<kappa>,snd(e))" by blast+
      have "rank_on(\<kappa>, height(fst(e)), snd(e), f) =
          (\<Union>g\<in>Le(fst(e),snd(e))-``{f}. succ(rank_on(\<kappa>, height(fst(e)), snd(e), g)))"
        using rk_eq [OF wf [of e, unfolded Le_eq [OF t]]] unfolding rank_on_def Le_eq [OF t] .
      then show ?thesis unfolding Ra_def domain_lam if_P [OF True] by simp
    next
      case False
      then have "?R(e) = 0" "?G(f,e) = 0" unfolding Le_def Ra_def by (simp_all only: if_not_P if_false)
      then show ?thesis by simp
    qed
  qed
  from FN_app2 [OF g c FN_Pair [OF a b]] show ?thesis by simp
qed

text \<open>The function \<open>f\<^sub>z\<close>, the rank \<open>\<rho>\<^sub>z\<close>, the set \<open>E\<^sub>z\<close>, and the cover with its order\<close>

definition Ps :: "[i,i] \<Rightarrow> i" where "Ps(u,z) \<equiv> \<lambda>i\<in>\<kappa>. Po(u)`i`proj(i,z)"
definition Se :: "[i,i] \<Rightarrow> i" where "Se(u,z) \<equiv> {A\<in>Pow(\<kappa>). unbounded_in(\<kappa>,A) \<and> Ra(u,A,Ps(u,z)) = Ra(u,\<kappa>,Ps(u,z))}"
definition Co :: "i \<Rightarrow> i" where "Co(u) \<equiv> if good(u) then {z\<in>Z. (\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)) \<and> Se(u,z) \<in> fld(u,\<kappa>)} else 0"
definition Bo :: "i \<Rightarrow> i" where "Bo(u) \<equiv> \<Union>z\<in>Co(u). succ(Ra(u,\<kappa>,Ps(u,z)))"
definition Or :: "i \<Rightarrow> i" where "Or(u) \<equiv> rvimage(Co(u), \<lambda>z\<in>Co(u). \<langle>Ra(u,\<kappa>,Ps(u,z)), Se(u,z)\<rangle>,
    rmult(Bo(u), Memrel(Bo(u)), fld(u,\<kappa>), rel(u,\<kappa>)))"

lemma FN_Ps: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. Ps(A(e),B(e)))"
  by (rule FN_app2 [OF _ a b], unfold Ps_def, intro closure FN_Po FN_proj FN_const [OF N_ords(1)])

lemma FN_Se: assumes a: "FN(N,A)" and b: "FN(N,B)" shows "FN(N, \<lambda>e. Se(A(e),B(e)))"
  by (rule FN_app2 [OF _ a b], unfold Se_def, intro closure FN_Ra FN_Ps FN_const [OF N_ords(1)] FN_const [OF N_Pow_\<kappa>])

lemma FN_Co: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. Co(A(e)))"
  by (rule FN_app1 [OF _ a], unfold Co_def, intro closure FN_const [OF N_Z] FN_proj FN_part FN_Se FN_const [OF N_ords(1)])

lemma FN_Bo: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. Bo(A(e)))"
  by (rule FN_app1 [OF _ a], unfold Bo_def, intro closure FN_Co FN_Ra FN_Ps FN_const [OF N_ords(1)])

lemma FN_Or: assumes a: "FN(N,A)" shows "FN(N, \<lambda>e. Or(A(e)))"
  by (rule FN_app1 [OF _ a], unfold Or_def, intro closure FN_Co FN_Bo FN_Ra FN_Ps FN_Se FN_part FN_const [OF N_ords(1)])

lemma Co_eq: assumes uX: "u \<in> X" shows "Co(u) = cov(u)" "Or(u) = cov_order(u)"
proof -
  have "Co(u) = cov(u) \<and> Or(u) = cov_order(u)"
  proof (cases "code(u)")
    case True
    with uX have u: "good(u)" by blast
    have all: "unbounded_in(\<kappa>,\<kappa>)" by (rule rank_setup.unbounded_all [OF ranks [OF True]])
    have p: "Ps(u,z) = pos(u,z)" for z unfolding Ps_def pos_def by (rule lam_cong [OF refl]) (simp add: Po_eq [OF u])
    have r: "Ra(u,\<kappa>,Ps(u,z)) = rnk(u,z)" for z unfolding p Ra_def rnk_def using u all by simp
    have e: "Se(u,z) = sets(u,z)" for z
      unfolding Se_def r unfolding p sets_def full_rank_sets_def rnk_def Ra_def
      by (rule Collect_cong [OF refl]) (use u in simp)
    have c: "Co(u) = cov(u)" unfolding Co_def cov_def e using u by simp
    have "Bo(u) = bound(u)" unfolding Bo_def bound_def c r ..
    then have "Or(u) = cov_order(u)" unfolding Or_def cov_order_def key_def c r e by simp
    with c show ?thesis ..
  next
    case False
    then have "Co(u) = 0" "cov(u) = 0" unfolding Co_def cov_def by simp_all
    then show ?thesis unfolding Or_def cov_order_def rvimage_def by simp
  qed
  then show "Co(u) = cov(u)" "Or(u) = cov_order(u)" by blast+
qed

end

section \<open>Lemma 6.1\<close>

lemma (in cover_in_model) cover_in_N: "N(\<lambda>u\<in>X. \<langle>cov(u), cov_order(u)\<rangle>)"
proof -
  have "N(\<lambda>u\<in>X. \<langle>Co(u), Or(u)\<rangle>)" by (rule N_by, intro closure FN_Co FN_Or FN_const [OF NX])
  moreover have "(\<lambda>u\<in>X. \<langle>Co(u), Or(u)\<rangle>) = (\<lambda>u\<in>X. \<langle>cov(u), cov_order(u)\<rangle>)"
    by (rule lam_cong [OF refl]) (simp only: Co_eq)
  ultimately show ?thesis by simp
qed

lemma model_setting:
  assumes "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))" shows "cover_in_model(csucc(\<omega>), \<gamma>, N)"
proof -
  interpret cover_construction "csucc(\<omega>)" \<gamma> using assms(1,2) by (rule cover_setting)
  show ?thesis using assms(3,4) unfolding VV_def by unfold_locales
qed

text \<open>The function that takes \<open>q \<in> X\<close> to its ordered cover is in \<open>N\<close>, and so is each ordered cover.\<close>

theorem Lemma_6_1:
  assumes "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
  shows "N(Cover(\<gamma>))" and "q \<in> VV(\<gamma>) \<Longrightarrow> N(Cov(\<gamma>,q))" and "q \<in> VV(\<gamma>) \<Longrightarrow> N(Cov_order(\<gamma>,q))"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using assms by (rule model_setting)
  show C: "N(Cover(\<gamma>))" using cover_in_N unfolding Cover_def Cov_def Cov_order_def VV_def .
  assume q: "q \<in> VV(\<gamma>)"
  then have "Cover(\<gamma>)`q = \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>" unfolding Cover_def by simp
  moreover have "N(Cover(\<gamma>)`q)" by (rule N_by, intro closure FN_const [OF C] FN_const [OF mem_N [OF q assms(4)]])
  ultimately have "N(\<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>)" by simp
  then show "N(Cov(\<gamma>,q))" "N(Cov_order(\<gamma>,q))" by (rule N_pairD)+
qed

text \<open>The ranks in the set of functions from \<open>\<kappa>\<close> to \<open>\<theta>\<close>, for any ordinal \<open>\<theta>\<close> such that \<open>N\<close> contains all these functions\<close>

lemma (in cover_in_model) ranks_in_N:
  assumes \<theta>: "Ord(\<theta>)" "0 \<in> \<theta>" and F: "N(\<kappa> \<rightarrow> \<theta>)" and A: "unbounded_in(\<kappa>,A)"
  shows "N(\<lambda>f\<in>\<kappa> \<rightarrow> \<theta>. rank_on(\<kappa>,\<theta>,A,f))"
proof -
  interpret r: rank_setup \<kappa> \<theta> using dc lim bnd \<theta> by unfold_locales
  have "A \<in> Pow(\<kappa>)" using A unfolding unbounded_in_def by blast
  then have NA: "N(A)" using N_Pow_\<kappa> by (rule mem_N)
  let ?r = "less_mod(\<kappa>,\<theta>,A)"
  have R: "N(?r)" unfolding less_mod_def by (rule N_by, intro closure FN_const [OF F] FN_const [OF NA] FN_const [OF N_ords(1)])
  have "FN(N, \<lambda>d. (\<lambda>x e. rk(?r,x))(fst(d),snd(d)))"
  proof (rule wf_recursion [of "\<lambda>e. ?r" "\<lambda>x f e. \<Union>y\<in>domain(f). succ(f`y)" "\<lambda>x e. rk(?r,x)"])
    show "FN(N, \<lambda>e. ?r)" by (rule FN_const [OF R])
    show w: "wf(?r)" using A by (rule r.wf_less_mod)
    show "FN(N, \<lambda>d. \<Union>y\<in>domain(fst(snd(d))). succ(fst(snd(d))`y))" by (intro closure)
    show "rk(?r,x) = (\<Union>y\<in>domain(\<lambda>y\<in>?r-``{x}. rk(?r,y)). succ((\<lambda>y\<in>?r-``{x}. rk(?r,y))`y))" for x
      using rk_eq [OF w, of x] unfolding domain_lam by simp
  qed
  from FN_app2 [OF this FN_fst_0 FN_snd_0] have "FN(N, \<lambda>d. rk(?r,fst(d)))" by simp
  then show ?thesis unfolding rank_on_def by (intro N_by [OF FN_Lambda] FN_const [OF F])
qed

text \<open>Let \<open>q \<in> X\<close> be a code for a family \<open>\<langle>(L\<^sub>i,<\<^sub>i) : i \<le> \<omega>\<^sub>1\<rangle>\<close> of well-ordered sets, and let \<open>\<theta>\<close> be the supremum of the
  ordinals \<open>l\<^sub>i + 1\<close> for \<open>i < \<omega>\<^sub>1\<close>, where \<open>l\<^sub>i\<close> is the order type of \<open>L\<^sub>i\<close>. Then the set of all functions from \<open>\<omega>\<^sub>1\<close> to \<open>\<theta>\<close>
  is in \<open>N\<close>, and so is each of the functions that give the ranks \<open>r\<^sub>A\<close>.\<close>

theorem Lemma_6_1_ranks:
  assumes "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))" and q: "q \<in> VV(\<gamma>)"
    and code: "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i), snd(q`i))"
    and \<theta>: "\<theta> = (\<Union>i\<in>csucc(\<omega>). succ(ordertype(fst(q`i), snd(q`i))))"
  shows "N(csucc(\<omega>) \<rightarrow> \<theta>)"
    and "unbounded_in(csucc(\<omega>),A) \<Longrightarrow> N(\<lambda>f\<in>csucc(\<omega>) \<rightarrow> \<theta>. rank_on(csucc(\<omega>),\<theta>,A,f))"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using assms(1-4) by (rule model_setting)
  have g: "good(q)" using q code unfolding VV_def code_def fld_def rel_def by blast
  interpret coded_cover "csucc(\<omega>)" \<gamma> N q using g by (rule good_cover)
  let ?l = "\<lambda>i. ordertype(fst(q`i), snd(q`i))"
  have l: "Ord(?l(i))" if "i \<in> csucc(\<omega>)" for i using code that by (intro Ord_ordertype) blast
  have o\<theta>: "Ord(\<theta>)" unfolding \<theta> using l by (intro Ord_UN Ord_succ)
  have h: "height(q) = succ(\<Union>i\<in>csucc(\<omega>). ?l(i))" unfolding height_def fld_def rel_def ..
  have "\<theta> \<subseteq> height(q)"
  proof
    fix \<alpha> assume "\<alpha> \<in> \<theta>"
    then obtain i where i: "i \<in> csucc(\<omega>)" and \<alpha>: "\<alpha> \<in> succ(?l(i))" unfolding \<theta> by blast
    have "\<alpha> \<le> ?l(i)" using \<alpha> l [OF i] by (intro ltI) simp_all
    also have "?l(i) \<le> (\<Union>i\<in>csucc(\<omega>). ?l(i))" using i l by (intro UN_upper_le Ord_UN) (assumption | rule le_refl)+
    finally show "\<alpha> \<in> height(q)" unfolding h by (rule ltD)
  qed
  then have e: "csucc(\<omega>) \<rightarrow> \<theta> = {f \<in> csucc(\<omega>) \<rightarrow> height(q). f \<in> csucc(\<omega>) \<rightarrow> \<theta>}" using fun_weaken_type by blast
  have "N({f \<in> csucc(\<omega>) \<rightarrow> height(q). f \<in> csucc(\<omega>) \<rightarrow> \<theta>})"
    by (rule N_by, intro closure FN_const [OF N_funs] FN_const [OF N_ords(1)] FN_const [OF N_Ord [OF o\<theta>]])
  then show F: "N(csucc(\<omega>) \<rightarrow> \<theta>)" using e by simp
  have 0: "0 \<in> csucc(\<omega>)" using Limit_has_0 [OF lim] by (rule ltD)
  from l [OF 0] have "0 \<le> ?l(0)" by (rule Ord_0_le)
  then have "0 \<in> succ(?l(0))" by (rule ltD)
  with 0 have "0 \<in> \<theta>" unfolding \<theta> by (rule UN_I)
  from ranks_in_N [OF o\<theta> this F]
  show "unbounded_in(csucc(\<omega>),A) \<Longrightarrow> N(\<lambda>f\<in>csucc(\<omega>) \<rightarrow> \<theta>. rank_on(csucc(\<omega>),\<theta>,A,f))" .
qed

end
