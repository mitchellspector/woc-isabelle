theory Inner_Model_Operations
  imports Inner_Models
begin

text \<open>
  Rules for the operations of set theory that are the same in every inner model as in V.

  The method \<open>intro closure\<close> applies all the rules proved so far. The variables of a relation or function are
  the components of \<open>e\<close>: under a quantifier, \<open>x\<close> becomes \<open>fst(d)\<close> and \<open>e\<close> becomes \<open>snd(d)\<close>.
\<close>

named_theorems closure "rules for sets and relations in inner models"

context amenable
begin

section \<open>Logic\<close>

lemmas SEP_app1 = SEP_comp
lemmas FN_app1 = FN_comp

lemma SEP_app2:
  assumes p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))" and x: "FNK(N,K,X)" "FNK(N,K,Y)"
  shows "SEP(K, \<lambda>e. P(X(e), Y(e)))"
  using SEP_comp [OF p FN_Pair [OF x]] by simp

lemma SEP_app3:
  assumes p: "SEP(K, \<lambda>d. P(fst(d), fst(snd(d)), snd(snd(d))))" and x: "FNK(N,K,X)" "FNK(N,K,Y)" "FNK(N,K,Z)"
  shows "SEP(K, \<lambda>e. P(X(e), Y(e), Z(e)))"
  using SEP_comp [OF p FN_Pair [OF x(1) FN_Pair [OF x(2,3)]]] by simp

lemma FN_app2:
  assumes f: "FNK(N,K, \<lambda>d. F(fst(d), snd(d)))" and x: "FNK(N,K,X)" "FNK(N,K,Y)"
  shows "FNK(N,K, \<lambda>e. F(X(e), Y(e)))"
  using FN_comp [OF f FN_Pair [OF x]] by simp

lemma FN_app3:
  assumes f: "FNK(N,K, \<lambda>d. F(fst(d), fst(snd(d)), snd(snd(d))))" and x: "FNK(N,K,X)" "FNK(N,K,Y)" "FNK(N,K,Z)"
  shows "FNK(N,K, \<lambda>e. F(X(e), Y(e), Z(e)))"
  using FN_comp [OF f FN_Pair [OF x(1) FN_Pair [OF x(2,3)]]] by simp

lemma FN_fst: "FNK(N,K,F) \<Longrightarrow> FNK(N,K, \<lambda>e. fst(F(e)))"
  by (rule FN_comp [OF FN_fst_0])

lemma FN_snd: "FNK(N,K,F) \<Longrightarrow> FNK(N,K, \<lambda>e. snd(F(e)))"
  by (rule FN_comp [OF FN_snd_0])

lemma SEP_mem: "FNK(N,K,F) \<Longrightarrow> FNK(N,K,G) \<Longrightarrow> SEP(K, \<lambda>e. F(e) \<in> G(e))"
  by (rule SEP_app2 [of "\<lambda>x y. x \<in> y", OF SEP_mem_0])

lemma SEP_eq: "FNK(N,K,F) \<Longrightarrow> FNK(N,K,G) \<Longrightarrow> SEP(K, \<lambda>e. F(e) = G(e))"
  by (rule SEP_app2 [of "\<lambda>x y. x = y", OF FN_SEP [OF FN_id]])

declare SEP_const [closure] SEP_not [closure] SEP_conj [closure] SEP_disj [closure] SEP_imp [closure]
  SEP_iff [closure] SEP_ex [closure] SEP_all [closure] SEP_mem [closure] SEP_eq [closure]
  FN_id [closure] FN_fst [closure] FN_snd [closure] FN_Pair [closure]

lemma SEP_Bex [closure]:
  assumes a: "FNK(N,K,A)" and p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))"
  shows "SEP(K, \<lambda>e. \<exists>x\<in>A(e). P(x,e))"
proof (rule SEP_cong)
  show "SEP(K, \<lambda>e. \<exists>x. N(x) \<and> (x \<in> A(e) \<and> P(x,e)))" by (intro closure FN_app1 [OF a] SEP_app2 [OF p])
  show "(\<exists>x. N(x) \<and> (x \<in> A(e) \<and> P(x,e))) \<longleftrightarrow> (\<exists>x\<in>A(e). P(x,e))" if "N(e)" for e
    using mem_N [OF _ FN_N [OF a that]] by blast
qed

lemma SEP_Ball [closure]:
  assumes a: "FNK(N,K,A)" and p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))"
  shows "SEP(K, \<lambda>e. \<forall>x\<in>A(e). P(x,e))"
  by (rule SEP_cong [OF SEP_not [OF SEP_Bex [of A "\<lambda>x e. \<not> P(x,e)", OF a SEP_not [OF p]]]]) blast

lemma SEP_subset [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> SEP(K, \<lambda>e. A(e) \<subseteq> B(e))"
  by (rule SEP_app2 [of "\<lambda>x y. x \<subseteq> y"], unfold ZF_Base.subset_def, intro closure)

section \<open>Sets\<close>

text \<open>A function is in the class of functions considered here if membership in its values is.\<close>

lemma FN_set:
  assumes q: "SEP(K, \<lambda>d. Q(fst(d), snd(d)))" and iff: "\<And>x e. N(e) \<Longrightarrow> x \<in> F(e) \<longleftrightarrow> N(x) \<and> Q(x,e)"
  shows "FNK(N,K,F)"
proof (rule FN_I)
  fix e assume e: "N(e)"
  have "N(x)" if "x \<in> F(e)" for x using iff [OF e] that by blast
  from cover_N [OF this] obtain Y where Y: "N(Y)" "F(e) \<subseteq> Y" by blast
  have "F(e) = {x\<in>Y. Q(x,e)}" using iff [OF e] Y mem_N by blast
  moreover have "N({x\<in>Y. Q(x,e)})" using q Y(1) e by (rule SEP_slice)
  ultimately show "N(F(e))" by simp
next
  show "SEP(K, \<lambda>d. fst(d) = F(snd(d)))"
  proof (rule SEP_cong)
    show "SEP(K, \<lambda>d. (\<forall>x\<in>fst(d). Q(x,snd(d))) \<and> (\<forall>x. N(x) \<longrightarrow> (Q(x,snd(d)) \<longrightarrow> x \<in> fst(d))))"
      by (intro closure SEP_app2 [OF q])
    fix d assume "N(d)"
    then have d: "N(fst(d))" "N(snd(d))" by (rule N_fst)+
    show "(\<forall>x\<in>fst(d). Q(x,snd(d))) \<and> (\<forall>x. N(x) \<longrightarrow> (Q(x,snd(d)) \<longrightarrow> x \<in> fst(d))) \<longleftrightarrow> fst(d) = F(snd(d))"
    proof
      assume h: "(\<forall>x\<in>fst(d). Q(x,snd(d))) \<and> (\<forall>x. N(x) \<longrightarrow> (Q(x,snd(d)) \<longrightarrow> x \<in> fst(d)))"
      show "fst(d) = F(snd(d))"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> fst(d)" then show "x \<in> F(snd(d))" using h iff [OF d(2)] mem_N [OF _ d(1)] by blast
      next
        fix x assume "x \<in> F(snd(d))" then show "x \<in> fst(d)" using h iff [OF d(2)] by blast
      qed
    next
      assume "fst(d) = F(snd(d))"
      then have "x \<in> fst(d) \<longleftrightarrow> N(x) \<and> Q(x,snd(d))" for x using iff [OF d(2)] by simp
      then show "(\<forall>x\<in>fst(d). Q(x,snd(d))) \<and> (\<forall>x. N(x) \<longrightarrow> (Q(x,snd(d)) \<longrightarrow> x \<in> fst(d)))" by blast
    qed
  qed
qed

text \<open>To show that a set constructed from given elements of \<open>K\<close> is in \<open>K\<close>, treat it as a constant function.\<close>

lemma N_by: assumes t: "FNK(N,K, \<lambda>e. t)" shows "K(t)"
proof -
  have "N(t)" using FN_N [OF t N_0] .
  then have "\<And>x. x \<in> {t} \<Longrightarrow> N(x)" by blast
  from K_cover [OF this] obtain Y where Y: "K(Y)" "t \<in> Y" by blast
  have "{x\<in>Y. x = t} = {t}" using Y(2) by blast
  moreover have "K({x\<in>Y. x = t})" by (rule SEP_D [OF _ Y(1)], intro closure t)
  ultimately have "K({t})" by simp
  then have "K(\<Union>({t}))" using K_0 by (rule goedel_K(6))
  then show ?thesis by simp
qed

lemmas FN_0 [closure] = FN_const [OF K_0]

lemma FN_cons [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. cons(A(e),B(e)))"
proof (rule FN_set [of "\<lambda>x e. x = A(e) \<or> x \<in> B(e)"], intro closure FN_app1 [OF a] FN_app1 [OF b])
  fix x e assume e: "N(e)"
  show "x \<in> cons(A(e),B(e)) \<longleftrightarrow> N(x) \<and> (x = A(e) \<or> x \<in> B(e))"
    using FN_N [OF a e] mem_N [OF _ FN_N [OF b e]] by auto
qed

lemma FN_Un [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. A(e) \<union> B(e))"
proof (rule FN_set [of "\<lambda>x e. x \<in> A(e) \<or> x \<in> B(e)"], intro closure FN_app1 [OF a] FN_app1 [OF b])
  fix x e assume e: "N(e)"
  show "x \<in> A(e) \<union> B(e) \<longleftrightarrow> N(x) \<and> (x \<in> A(e) \<or> x \<in> B(e))"
    using mem_N [OF _ FN_N [OF a e]] mem_N [OF _ FN_N [OF b e]] by blast
qed

lemma FN_Collect [closure]:
  assumes a: "FNK(N,K,A)" and p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. {x\<in>A(e). P(x,e)})"
proof (rule FN_set [of "\<lambda>x e. x \<in> A(e) \<and> P(x,e)"], intro closure FN_app1 [OF a] SEP_app2 [OF p])
  fix x e assume e: "N(e)"
  show "x \<in> {x\<in>A(e). P(x,e)} \<longleftrightarrow> N(x) \<and> (x \<in> A(e) \<and> P(x,e))" using mem_N [OF _ FN_N [OF a e]] by blast
qed

lemma FN_Int [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. A(e) \<inter> B(e))"
proof -
  have "A(e) \<inter> B(e) = {x\<in>A(e). x \<in> B(e)}" for e by blast
  then show ?thesis by simp (intro closure FN_app1 [OF a] FN_app1 [OF b])
qed

lemma FN_Diff [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. A(e) - B(e))"
  unfolding Diff_def by (intro closure FN_app1 [OF a] FN_app1 [OF b])

lemma FN_Union [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. \<Union>(A(e)))"
proof (rule FN_set [of "\<lambda>x e. \<exists>y\<in>A(e). x \<in> y"], intro closure FN_app1 [OF a])
  fix x e assume e: "N(e)"
  show "x \<in> \<Union>(A(e)) \<longleftrightarrow> N(x) \<and> (\<exists>y\<in>A(e). x \<in> y)" using mem_N [OF _ mem_N [OF _ FN_N [OF a e]]] by blast
qed

lemma FN_RepFun [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K, \<lambda>d. B(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. {B(x,e). x\<in>A(e)})"
proof (rule FN_set [of "\<lambda>y e. \<exists>x\<in>A(e). y = B(x,e)"], intro closure FN_app1 [OF a] FN_app2 [OF b])
  fix y e assume e: "N(e)"
  have "N(B(x,e))" if "x \<in> A(e)" for x using FN_N [OF b N_pair [OF mem_N [OF that FN_N [OF a e]] e]] by simp
  then show "y \<in> {B(x,e). x\<in>A(e)} \<longleftrightarrow> N(y) \<and> (\<exists>x\<in>A(e). y = B(x,e))" by blast
qed

text \<open>The part of the power set that belongs to \<open>N\<close>\<close>

lemma FN_Pow_N [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. {x\<in>Pow(A(e)). N(x)})"
  by (rule FN_set [of "\<lambda>x e. x \<subseteq> A(e)"], intro closure FN_app1 [OF a]) blast

lemma FN_succ [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. succ(A(e)))"
  unfolding succ_def by (intro closure)

lemma FN_if [closure]:
  assumes p: "SEP(K,P)" and a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. if P(e) then A(e) else B(e))"
proof (rule FN_set [of "\<lambda>x e. P(e) \<and> x \<in> A(e) \<or> \<not> P(e) \<and> x \<in> B(e)"],
    intro closure SEP_app1 [OF p] FN_app1 [OF a] FN_app1 [OF b])
  fix x e assume e: "N(e)"
  show "x \<in> (if P(e) then A(e) else B(e)) \<longleftrightarrow> N(x) \<and> (P(e) \<and> x \<in> A(e) \<or> \<not> P(e) \<and> x \<in> B(e))"
    using mem_N [OF _ FN_N [OF a e]] mem_N [OF _ FN_N [OF b e]] by auto
qed

section \<open>Relations and functions\<close>

lemma is_pair: "p = \<langle>fst(p),snd(p)\<rangle> \<longleftrightarrow> (\<exists>x y. p = \<langle>x,y\<rangle>)"
  by auto

lemma FN_Sigma [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K, \<lambda>d. B(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. Sigma(A(e), \<lambda>x. B(x,e)))"
proof (rule FN_set [of "\<lambda>p e. p = \<langle>fst(p),snd(p)\<rangle> \<and> fst(p) \<in> A(e) \<and> snd(p) \<in> B(fst(p),e)"],
    intro closure FN_app1 [OF a] FN_app2 [OF b])
  fix p e assume e: "N(e)"
  have "N(\<langle>x,y\<rangle>)" if x: "x \<in> A(e)" and y: "y \<in> B(x,e)" for x y
  proof (rule N_pair)
    show x': "N(x)" using x FN_N [OF a e] by (rule mem_N)
    show "N(y)" using mem_N [OF y] FN_N [OF b N_pair [OF x' e]] by simp
  qed
  then show "p \<in> Sigma(A(e), \<lambda>x. B(x,e)) \<longleftrightarrow> N(p) \<and> (p = \<langle>fst(p),snd(p)\<rangle> \<and> fst(p) \<in> A(e) \<and> snd(p) \<in> B(fst(p),e))"
    unfolding is_pair by auto
qed

lemma FN_converse [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. converse(A(e)))"
proof (rule FN_set [of "\<lambda>p e. p = \<langle>fst(p),snd(p)\<rangle> \<and> \<langle>snd(p),fst(p)\<rangle> \<in> A(e)"], intro closure FN_app1 [OF a])
  fix p e assume e: "N(e)"
  have "N(\<langle>y,x\<rangle>)" if "\<langle>x,y\<rangle> \<in> A(e)" for x y
    using N_pairD [OF mem_N [OF that FN_N [OF a e]]] by (intro N_pair)
  then show "p \<in> converse(A(e)) \<longleftrightarrow> N(p) \<and> (p = \<langle>fst(p),snd(p)\<rangle> \<and> \<langle>snd(p),fst(p)\<rangle> \<in> A(e))"
    unfolding is_pair by auto
qed

lemma FN_domain [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. domain(A(e)))"
proof (rule FN_set [of "\<lambda>x e. \<exists>p\<in>A(e). p = \<langle>x,snd(p)\<rangle>"], intro closure FN_app1 [OF a])
  fix x e assume e: "N(e)"
  have "N(x)" if "\<langle>x,y\<rangle> \<in> A(e)" for y by (rule N_pairD(1) [OF mem_N [OF that FN_N [OF a e]]])
  moreover have "(\<exists>p\<in>A(e). p = \<langle>x,snd(p)\<rangle>) \<longleftrightarrow> (\<exists>y. \<langle>x,y\<rangle> \<in> A(e))"
  proof
    assume "\<exists>p\<in>A(e). p = \<langle>x,snd(p)\<rangle>"
    then obtain p where p: "p \<in> A(e)" "p = \<langle>x,snd(p)\<rangle>" ..
    from p(1) have "\<langle>x,snd(p)\<rangle> \<in> A(e)" by (subst (asm) p(2))
    then show "\<exists>y. \<langle>x,y\<rangle> \<in> A(e)" ..
  next
    assume "\<exists>y. \<langle>x,y\<rangle> \<in> A(e)"
    then obtain y where "\<langle>x,y\<rangle> \<in> A(e)" ..
    then show "\<exists>p\<in>A(e). p = \<langle>x,snd(p)\<rangle>" by (rule bexI [rotated]) simp
  qed
  ultimately show "x \<in> domain(A(e)) \<longleftrightarrow> N(x) \<and> (\<exists>p\<in>A(e). p = \<langle>x,snd(p)\<rangle>)" unfolding domain_iff by blast
qed

lemma FN_range [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. range(A(e)))"
  unfolding range_def by (intro closure)

lemma FN_field [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. field(A(e)))"
  unfolding field_def by (intro closure)

lemma FN_image [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. A(e) `` B(e))"
  unfolding ZF_Base.image_def by (intro closure FN_app1 [OF a] FN_app1 [OF b])

lemma FN_vimage [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> FNK(N,K, \<lambda>e. A(e) -`` B(e))"
  unfolding vimage_def by (intro closure)

lemma FN_apply [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> FNK(N,K, \<lambda>e. A(e) ` B(e))"
  unfolding apply_def by (intro closure)

lemma FN_Lambda [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K, \<lambda>d. B(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. \<lambda>x\<in>A(e). B(x,e))"
  unfolding lam_def by (intro closure FN_app1 [OF a] FN_app2 [OF b])

lemma FN_UN [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K, \<lambda>d. B(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. \<Union>x\<in>A(e). B(x,e))"
  by (intro closure a b)

lemma FN_restrict [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. restrict(A(e),B(e)))"
proof -
  have "(\<exists>x\<in>C. \<exists>y. z = \<langle>x,y\<rangle>) \<longleftrightarrow> z = \<langle>fst(z),snd(z)\<rangle> \<and> fst(z) \<in> C" for z C unfolding is_pair by auto
  then show ?thesis unfolding restrict_def by (simp only:) (intro closure FN_app1 [OF a] FN_app1 [OF b])
qed

lemma SEP_function [closure]: assumes a: "FNK(N,K,A)" shows "SEP(K, \<lambda>e. function(A(e)))"
proof -
  have "function(r) \<longleftrightarrow> (\<forall>p\<in>r. \<forall>q\<in>r. p = \<langle>fst(p),snd(p)\<rangle> \<and> q = \<langle>fst(p),snd(q)\<rangle> \<longrightarrow> snd(p) = snd(q))" for r
  proof
    assume r: "function(r)"
    show "\<forall>p\<in>r. \<forall>q\<in>r. p = \<langle>fst(p),snd(p)\<rangle> \<and> q = \<langle>fst(p),snd(q)\<rangle> \<longrightarrow> snd(p) = snd(q)"
    proof (intro ballI impI, elim conjE)
      fix p q assume h: "p \<in> r" "q \<in> r" "p = \<langle>fst(p),snd(p)\<rangle>" "q = \<langle>fst(p),snd(q)\<rangle>"
      have "\<langle>fst(p),snd(p)\<rangle> \<in> r" "\<langle>fst(p),snd(q)\<rangle> \<in> r" using h(1,2) by (simp_all only: h(3,4) [symmetric])
      with r show "snd(p) = snd(q)" unfolding function_def by blast
    qed
  next
    assume h: "\<forall>p\<in>r. \<forall>q\<in>r. p = \<langle>fst(p),snd(p)\<rangle> \<and> q = \<langle>fst(p),snd(q)\<rangle> \<longrightarrow> snd(p) = snd(q)"
    show "function(r)" unfolding function_def
    proof (intro allI impI)
      fix x y z assume xy: "\<langle>x,y\<rangle> \<in> r" and xz: "\<langle>x,z\<rangle> \<in> r"
      from h [THEN bspec, OF xy, THEN bspec, OF xz] show "y = z" by simp
    qed
  qed
  then show ?thesis by simp (intro closure FN_app1 [OF a])
qed

text \<open>The functions from \<open>A\<close> to \<open>B\<close> that belong to \<open>N\<close>\<close>

lemma SEP_fun [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" and f: "FNK(N,K,F)" shows "SEP(K, \<lambda>e. F(e) \<in> A(e) \<rightarrow> B(e))"
  unfolding Pi_iff by (intro closure FN_app1 [OF a] FN_app1 [OF b] FN_app1 [OF f])

section \<open>Ordinals\<close>

lemma SEP_Transset [closure]: "FNK(N,K,A) \<Longrightarrow> SEP(K, \<lambda>e. Transset(A(e)))"
  by (rule SEP_app1 [of Transset], unfold Transset_def, intro closure)

lemma SEP_Ord [closure]: "FNK(N,K,A) \<Longrightarrow> SEP(K, \<lambda>e. Ord(A(e)))"
  by (rule SEP_app1 [of Ord], unfold Ord_def, intro closure)

lemma SEP_lt [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "SEP(K, \<lambda>e. A(e) < B(e))"
  unfolding lt_def by (intro closure FN_app1 [OF a] FN_app1 [OF b])

text \<open>Every ordinal belongs to \<open>N\<close>. The rules are applied with \<open>N\<close> in place of \<open>K\<close> here.\<close>

lemma amenable_N: "amenable(N,N)"
proof
  show "inner_model(N)" by (rule N_inner)
  show "\<And>x. N(x) \<Longrightarrow> N(x)" .
  show "Goedel_closed(N)" using N_inner unfolding inner_model_def by blast
  show "\<exists>Y. N(Y) \<and> A \<subseteq> Y" if "\<And>x. x \<in> A \<Longrightarrow> N(x)" for A using that by (rule cover_N)
qed

lemma N_Ord: assumes "Ord(\<alpha>)" shows "N(\<alpha>)"
proof -
  interpret M: amenable N N by (rule amenable_N)
  show "N(\<alpha>)"
    using assms
  proof (induct rule: trans_induct)
    case (step \<alpha>)
    from cover_N [of \<alpha>] step(2) obtain Y where Y: "N(Y)" "\<alpha> \<subseteq> Y" by blast
    let ?\<sigma> = "\<Union>({x\<in>Y. Ord(x)})"
    have "N(?\<sigma>)" by (rule M.N_by, intro closure M.FN_const [OF Y(1)])
    have o: "Ord(?\<sigma>)" by (rule Ord_Union) blast
    have "\<alpha> \<subseteq> succ(?\<sigma>)"
    proof
      fix \<beta> assume \<beta>: "\<beta> \<in> \<alpha>"
      then have "Ord(\<beta>)" using step(1) by (blast intro: Ord_in_Ord)
      moreover have "\<beta> \<subseteq> ?\<sigma>" using \<beta> Y(2) calculation by blast
      ultimately have "\<beta> \<le> ?\<sigma>" using o by (intro subset_imp_le)
      then show "\<beta> \<in> succ(?\<sigma>)" by (rule ltD)
    qed
    then have "\<alpha> \<le> succ(?\<sigma>)" using step(1) o by (intro subset_imp_le Ord_succ)
    then have "\<alpha> \<in> succ(succ(?\<sigma>))" by (rule ltD)
    moreover have "N(succ(succ(?\<sigma>)))" by (rule M.N_by, intro closure M.FN_const [OF Y(1)])
    ultimately show "N(\<alpha>)" by (rule mem_N)
  qed
qed

lemma nat_iff: "x \<in> nat \<longleftrightarrow> Ord(x) \<and> (\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z)))"
proof
  assume x: "x \<in> nat"
  have "y = 0 \<or> (\<exists>z\<in>y. y = succ(z))" if "y \<in> succ(x)" for y
  proof -
    have "y \<in> nat" using that x nat_into_Ord by (blast intro: Ord_trans [OF _ _ Ord_nat])
    then show ?thesis by (cases rule: natE) blast+
  qed
  then show "Ord(x) \<and> (\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z)))" using x nat_into_Ord by blast
next
  assume h: "Ord(x) \<and> (\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z)))"
  then have "Ord(x)" ..
  then have "(\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z))) \<longrightarrow> x \<in> nat"
  proof (induct rule: trans_induct)
    case (step x)
    show ?case
    proof
      assume a: "\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z))"
      then have "x = 0 \<or> (\<exists>z\<in>x. x = succ(z))" by blast
      then show "x \<in> nat"
      proof (elim disjE bexE)
        fix z assume z: "z \<in> x" "x = succ(z)"
        have "\<forall>y\<in>succ(z). y = 0 \<or> (\<exists>z\<in>y. y = succ(z))" using a z(2) by blast
        with step(2) [OF z(1)] have "z \<in> nat" by blast
        then show ?thesis unfolding z(2) by (rule nat_succI)
      qed simp
    qed
  qed
  with h show "x \<in> nat" by blast
qed

lemma FN_nat [closure]: "FNK(N,K, \<lambda>e. nat)"
proof (rule FN_set [of "\<lambda>x e. Ord(x) \<and> (\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z)))"])
  show "SEP(K, \<lambda>d. Ord(fst(d)) \<and> (\<forall>y\<in>succ(fst(d)). y = 0 \<or> (\<exists>z\<in>y. y = succ(z))))" by (intro closure)
  show "x \<in> nat \<longleftrightarrow> N(x) \<and> (Ord(x) \<and> (\<forall>y\<in>succ(x). y = 0 \<or> (\<exists>z\<in>y. y = succ(z))))" for x
    using nat_iff [of x] N_Ord by blast
qed

lemma nat_K: assumes "n \<in> nat" shows "K(n)"
  using assms
proof (induct n)
  case 0 show ?case by (rule K_0)
next
  case (succ n) show ?case unfolding succ_def using succ(2) succ(2) by (rule K_cons)
qed

lemma FN_Least [closure]: assumes p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))" shows "FNK(N,K, \<lambda>e. \<mu> x. P(x,e))"
proof (rule FN_I)
  show "N(\<mu> x. P(x,e))" for e by (rule N_Ord) (rule Ord_Least)
  show "SEP(K, \<lambda>d. fst(d) = (\<mu> x. P(x,snd(d))))"
  proof (rule SEP_cong)
    show "SEP(K, \<lambda>d. (Ord(fst(d)) \<and> P(fst(d),snd(d)) \<and> (\<forall>y\<in>fst(d). \<not> P(y,snd(d)))) \<or>
        (fst(d) = 0 \<and> (\<forall>y. N(y) \<longrightarrow> \<not> (Ord(y) \<and> P(y,snd(d))))))"
      by (intro closure SEP_app2 [OF p])
    fix d
    show "(Ord(fst(d)) \<and> P(fst(d),snd(d)) \<and> (\<forall>y\<in>fst(d). \<not> P(y,snd(d)))) \<or>
        (fst(d) = 0 \<and> (\<forall>y. N(y) \<longrightarrow> \<not> (Ord(y) \<and> P(y,snd(d))))) \<longleftrightarrow> fst(d) = (\<mu> x. P(x,snd(d)))" (is "?L \<longleftrightarrow> _")
    proof
      assume ?L
      then show "fst(d) = (\<mu> x. P(x,snd(d)))"
      proof (elim disjE conjE)
        assume h: "Ord(fst(d))" "P(fst(d),snd(d))" "\<forall>y\<in>fst(d). \<not> P(y,snd(d))"
        show ?thesis using h(2,1) by (rule Least_equality [symmetric]) (use h(3) ltD in blast)
      next
        assume h: "fst(d) = 0" "\<forall>y. N(y) \<longrightarrow> \<not> (Ord(y) \<and> P(y,snd(d)))"
        have "(\<mu> x. P(x,snd(d))) = 0" by (rule Least_0) (use h(2) N_Ord in blast)
        with h(1) show ?thesis by simp
      qed
    next
      assume e: "fst(d) = (\<mu> x. P(x,snd(d)))"
      show ?L
      proof (cases "\<exists>y. Ord(y) \<and> P(y,snd(d))")
        case True
        then obtain y where y: "P(y,snd(d))" "Ord(y)" by blast
        have "P(\<mu> x. P(x,snd(d)),snd(d))" using y by (rule LeastI)
        moreover have "\<not> P(z,snd(d))" if z: "z \<in> (\<mu> x. P(x,snd(d)))" for z
        proof
          assume "P(z,snd(d))"
          then show False using ltI [OF z Ord_Least] by (rule less_LeastE)
        qed
        ultimately show ?thesis unfolding e by simp
      next
        case False
        then have "(\<mu> x. P(x,snd(d))) = 0" by (intro Least_0) blast
        with False show ?thesis unfolding e by simp
      qed
    qed
  qed
qed

lemma FN_Memrel [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. Memrel(A(e)))"
proof -
  have "Memrel(A) = {z\<in>A \<times> A. fst(z) \<in> snd(z)}" for A unfolding Memrel_def by auto
  then show ?thesis by simp (intro closure FN_app1 [OF a])
qed

end

end
