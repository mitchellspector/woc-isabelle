theory Inner_Models
  imports "ZF-Constructible.L_axioms"
begin

text \<open>
  Inner models of ZF.

  A class is given by a predicate \<open>N\<close>. It is an inner model of ZF if it is transitive, almost universal and closed
  under the Goedel operations. By a theorem of set theory (Jech, Set Theory, Theorem 13.9) these three
  conditions say exactly that \<open>N\<close> is a transitive class that contains all ordinals and satisfies the axioms of ZF.

  The rules derived below show that a set belongs to every inner model that contains the sets from which it is
  constructed. \<open>SEP(N,P)\<close> says that \<open>{x \<in> A. P(x)}\<close> is in \<open>N\<close> for every \<open>A\<close> in \<open>N\<close>. \<open>FN(N,F)\<close> says that \<open>F(e)\<close> is in
  \<open>N\<close> for every \<open>e\<close> in \<open>N\<close>, and that the relation \<open>y = F(e)\<close> has the property \<open>SEP\<close>. The rules take apart one
  logical symbol or one operation on sets.

  The same rules show that sets constructed inside an inner model \<open>N\<close> are ordinal definable in \<open>N\<close>. To cover both
  uses, they are proved for \<open>N\<close> together with a class \<open>K\<close> of members of \<open>N\<close>. In the first use \<open>K\<close> is \<open>N\<close> itself, and in
  the second \<open>K\<close> is the class of all sets that are ordinal definable in \<open>N\<close>. Such a class \<open>K\<close> need not be
  transitive.
\<close>

section \<open>Definition\<close>

definition transitive_class :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "transitive_class(N) \<equiv> \<forall>x. N(x) \<longrightarrow> (\<forall>y\<in>x. N(y))"

definition almost_universal :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "almost_universal(N) \<equiv> \<forall>S. (\<forall>x\<in>S. N(x)) \<longrightarrow> (\<exists>Y. N(Y) \<and> S \<subseteq> Y)"

text \<open>The Goedel operations, in the order of Jech's list. A triple \<open>(u,v,w)\<close> is \<open>\<langle>\<langle>u,v\<rangle>,w\<rangle>\<close>.\<close>

definition eps_on :: "[i,i] \<Rightarrow> i"
  where "eps_on(A,B) \<equiv> {z \<in> A \<times> B. \<exists>u v. z = \<langle>u,v\<rangle> \<and> u \<in> v}"

definition swap_last :: "i \<Rightarrow> i"
  where "swap_last(A) \<equiv> {t. s \<in> A, \<exists>u v w. s = \<langle>\<langle>u,w\<rangle>,v\<rangle> \<and> t = \<langle>\<langle>u,v\<rangle>,w\<rangle>}"

definition rotate :: "i \<Rightarrow> i"
  where "rotate(A) \<equiv> {t. s \<in> A, \<exists>u v w. s = \<langle>\<langle>v,w\<rangle>,u\<rangle> \<and> t = \<langle>\<langle>u,v\<rangle>,w\<rangle>}"

definition Goedel_closed :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "Goedel_closed(N) \<equiv> \<forall>x y. N(x) \<and> N(y) \<longrightarrow>
    N({x,y}) \<and> N(x \<times> y) \<and> N(eps_on(x,y)) \<and> N(x - y) \<and> N(x \<inter> y) \<and>
    N(\<Union>(x)) \<and> N(domain(x)) \<and> N(converse(x)) \<and> N(swap_last(x)) \<and> N(rotate(x))"

definition inner_model :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "inner_model(N) \<equiv> transitive_class(N) \<and> almost_universal(N) \<and> Goedel_closed(N)"

lemma pair_or_not: "(\<exists>a b. d = \<langle>a,b\<rangle>) \<or> (fst(d) = 0 \<and> snd(d) = 0 \<and> (\<forall>a b. d \<noteq> \<langle>a,b\<rangle>))"
proof (cases "\<exists>a b. d = \<langle>a,b\<rangle>")
  case False
  then show ?thesis unfolding fst_def snd_def by (simp add: the_0)
qed simp

section \<open>Separation\<close>

definition SEP :: "[i \<Rightarrow> o, i \<Rightarrow> o] \<Rightarrow> o"
  where "SEP(K,P) \<equiv> \<forall>A. K(A) \<longrightarrow> K({x\<in>A. P(x)})"

definition FNK :: "[i \<Rightarrow> o, i \<Rightarrow> o, i \<Rightarrow> i] \<Rightarrow> o"
  where "FNK(N,K,F) \<equiv> (\<forall>e. N(e) \<longrightarrow> N(F(e))) \<and> SEP(K, \<lambda>d. fst(d) = F(snd(d)))"

abbreviation FN :: "[i \<Rightarrow> o, i \<Rightarrow> i] \<Rightarrow> o"
  where "FN(N,F) \<equiv> FNK(N,N,F)"

locale amenable =
  fixes N K :: "i \<Rightarrow> o"
  assumes N_inner: "inner_model(N)"
    and K_N: "K(x) \<Longrightarrow> N(x)"
    and K_closed: "Goedel_closed(K)"
    and K_cover: "(\<And>x. x \<in> A \<Longrightarrow> N(x)) \<Longrightarrow> \<exists>Y. K(Y) \<and> A \<subseteq> Y"
begin

subsection \<open>The inner model \<open>N\<close>\<close>

lemma mem_N: "y \<in> x \<Longrightarrow> N(x) \<Longrightarrow> N(y)"
  using N_inner unfolding inner_model_def transitive_class_def by blast

lemma cover_N: assumes "\<And>x. x \<in> S \<Longrightarrow> N(x)" shows "\<exists>Y. N(Y) \<and> S \<subseteq> Y"
  using N_inner assms unfolding inner_model_def almost_universal_def by blast

lemma goedel:
  assumes "N(x)" "N(y)"
  shows "N({x,y})" "N(x \<times> y)" "N(eps_on(x,y))" "N(x - y)" "N(x \<inter> y)" "N(\<Union>(x))" "N(domain(x))"
    "N(converse(x))" "N(swap_last(x))" "N(rotate(x))"
  using N_inner assms unfolding inner_model_def Goedel_closed_def by blast+

lemma N_0: "N(0)"
proof -
  obtain Y where Y: "N(Y)" using cover_N [of 0] by blast
  from goedel(4) [OF Y Y] show ?thesis by (simp only: Diff_cancel)
qed

lemma N_pair: "N(a) \<Longrightarrow> N(b) \<Longrightarrow> N(\<langle>a,b\<rangle>)"
  unfolding Pair_def by (intro goedel)

lemma N_pairD: assumes "N(\<langle>a,b\<rangle>)" shows "N(a)" "N(b)"
proof -
  have "{a,b} \<in> \<langle>a,b\<rangle>" unfolding Pair_def by simp
  from mem_N [OF this assms] have ab: "N({a,b})" .
  show "N(a)" by (rule mem_N [OF _ ab]) simp
  show "N(b)" by (rule mem_N [OF _ ab]) simp
qed

lemma N_Un: assumes "N(a)" "N(b)" shows "N(a \<union> b)"
proof -
  have "a \<union> b = \<Union>({a,b})" by blast
  then show ?thesis using goedel(6) [OF goedel(1) [OF assms] N_0] by simp
qed

lemma N_cons: assumes "N(a)" "N(b)" shows "N(cons(a,b))"
proof -
  have "cons(a,b) = {a,a} \<union> b" by blast
  then show ?thesis using N_Un [OF goedel(1) [OF assms(1,1)] assms(2)] by simp
qed

lemma N_range: "N(a) \<Longrightarrow> N(range(a))"
  unfolding range_def by (rule goedel(7) [OF goedel(8) N_0]) (assumption, rule N_0)

subsection \<open>The class \<open>K\<close>\<close>

lemma K_mem: "y \<in> x \<Longrightarrow> K(x) \<Longrightarrow> N(y)"
  by (rule mem_N [OF _ K_N])

lemma goedel_K:
  assumes "K(x)" "K(y)"
  shows "K({x,y})" "K(x \<times> y)" "K(eps_on(x,y))" "K(x - y)" "K(x \<inter> y)" "K(\<Union>(x))" "K(domain(x))"
    "K(converse(x))" "K(swap_last(x))" "K(rotate(x))"
  using K_closed assms unfolding Goedel_closed_def by blast+

lemma K_0: "K(0)"
proof -
  obtain Y where Y: "K(Y)" using K_cover [of 0] by blast
  from goedel_K(4) [OF Y Y] show ?thesis by (simp only: Diff_cancel)
qed

lemma K_Un: assumes "K(a)" "K(b)" shows "K(a \<union> b)"
proof -
  have "a \<union> b = \<Union>({a,b})" by blast
  then show ?thesis using goedel_K(6) [OF goedel_K(1) [OF assms] K_0] by simp
qed

lemma K_cons: assumes "K(a)" "K(b)" shows "K(cons(a,b))"
proof -
  have "cons(a,b) = {a,a} \<union> b" by blast
  then show ?thesis using K_Un [OF goedel_K(1) [OF assms(1,1)] assms(2)] by simp
qed

lemma K_range: "K(a) \<Longrightarrow> K(range(a))"
  unfolding range_def by (rule goedel_K(7) [OF goedel_K(8) K_0]) (assumption, rule K_0)

subsection \<open>Separation for one variable\<close>

lemma SEP_I: "(\<And>A. K(A) \<Longrightarrow> K({x\<in>A. P(x)})) \<Longrightarrow> SEP(K,P)"
  unfolding SEP_def by blast

lemma SEP_D: "SEP(K,P) \<Longrightarrow> K(A) \<Longrightarrow> K({x\<in>A. P(x)})"
  unfolding SEP_def by blast

lemma SEP_cong: assumes p: "SEP(K,P)" and pq: "\<And>x. N(x) \<Longrightarrow> P(x) \<longleftrightarrow> Q(x)" shows "SEP(K,Q)"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  have "{x\<in>A. Q(x)} = {x\<in>A. P(x)}" using pq K_mem [OF _ A] by blast
  then show "K({x\<in>A. Q(x)})" using SEP_D [OF p A] by simp
qed

lemma SEP_not: assumes p: "SEP(K,P)" shows "SEP(K, \<lambda>x. \<not> P(x))"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  have "{x\<in>A. \<not> P(x)} = A - {x\<in>A. P(x)}" by blast
  then show "K({x\<in>A. \<not> P(x)})" using goedel_K(4) [OF A SEP_D [OF p A]] by simp
qed

lemma SEP_conj: assumes p: "SEP(K,P)" and q: "SEP(K,Q)" shows "SEP(K, \<lambda>x. P(x) \<and> Q(x))"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  have "{x\<in>A. P(x) \<and> Q(x)} = {x\<in>{x\<in>A. P(x)}. Q(x)}" by blast
  then show "K({x\<in>A. P(x) \<and> Q(x)})" using SEP_D [OF q SEP_D [OF p A]] by simp
qed

lemma SEP_disj: "SEP(K,P) \<Longrightarrow> SEP(K,Q) \<Longrightarrow> SEP(K, \<lambda>x. P(x) \<or> Q(x))"
  by (rule SEP_cong [OF SEP_not [OF SEP_conj [OF SEP_not SEP_not]]]) blast+

lemma SEP_imp: "SEP(K,P) \<Longrightarrow> SEP(K,Q) \<Longrightarrow> SEP(K, \<lambda>x. P(x) \<longrightarrow> Q(x))"
  by (rule SEP_cong [OF SEP_disj [OF SEP_not]]) blast+

lemma SEP_iff: "SEP(K,P) \<Longrightarrow> SEP(K,Q) \<Longrightarrow> SEP(K, \<lambda>x. P(x) \<longleftrightarrow> Q(x))"
  by (rule SEP_cong [OF SEP_conj [OF SEP_imp SEP_imp]]) blast+

lemma SEP_const: "SEP(K, \<lambda>x. P)"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  show "K({x\<in>A. P})" using A K_0 by (cases P) simp_all
qed

section \<open>Predicates of pairs\<close>

text \<open>\<open>fst(d)\<close> and \<open>snd(d)\<close> are 0 if \<open>d\<close> is not a pair.\<close>

lemma not_pair: assumes "d \<in> A - domain(A) \<times> range(A)" shows "fst(d) = 0" "snd(d) = 0"
proof -
  have "d \<noteq> \<langle>a,b\<rangle>" for a b using assms by blast
  then show "fst(d) = 0" "snd(d) = 0" unfolding fst_def snd_def by (simp_all add: the_0)
qed

lemma SEP_pairs:
  assumes "\<And>U V. K(U) \<Longrightarrow> K(V) \<Longrightarrow> K({d\<in>U \<times> V. Q(fst(d), snd(d))})"
  shows "SEP(K, \<lambda>d. Q(fst(d), snd(d)))"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  let ?R = "domain(A) \<times> range(A)"
  have R: "K(domain(A))" "K(range(A))" using goedel_K(7) [OF A K_0] K_range [OF A] by blast+
  have 1: "K(A \<inter> {d\<in>?R. Q(fst(d), snd(d))})" using A assms [OF R] by (rule goedel_K(5))
  have 2: "K({d\<in>A - ?R. Q(0,0)})" using SEP_const by (rule SEP_D) (rule goedel_K(4) [OF A goedel_K(2) [OF R]])
  have "{d\<in>A - ?R. Q(fst(d), snd(d))} = {d\<in>A - ?R. Q(0,0)}"
    by (rule Collect_cong [OF refl]) (simp only: not_pair)
  moreover have "{d\<in>A. Q(fst(d), snd(d))} = (A \<inter> {d\<in>?R. Q(fst(d), snd(d))}) \<union> {d\<in>A - ?R. Q(fst(d), snd(d))}"
    by blast
  ultimately show "K({d\<in>A. Q(fst(d), snd(d))})" using K_Un [OF 1 2] by simp
qed

lemma SEP_fst: assumes p: "SEP(K,P)" shows "SEP(K, \<lambda>d. P(fst(d)))"
proof (rule SEP_pairs [of "\<lambda>x y. P(x)"])
  fix U V assume "K(U)" "K(V)"
  then have "K({x\<in>U. P(x)} \<times> V)" using SEP_D [OF p] by (intro goedel_K)
  moreover have "{d\<in>U \<times> V. P(fst(d))} = {x\<in>U. P(x)} \<times> V" by auto
  ultimately show "K({d\<in>U \<times> V. P(fst(d))})" by simp
qed

lemma SEP_snd: assumes p: "SEP(K,P)" shows "SEP(K, \<lambda>d. P(snd(d)))"
proof (rule SEP_pairs [of "\<lambda>x y. P(y)"])
  fix U V assume "K(U)" "K(V)"
  then have "K(U \<times> {x\<in>V. P(x)})" using SEP_D [OF p] by (intro goedel_K)
  moreover have "{d\<in>U \<times> V. P(snd(d))} = U \<times> {x\<in>V. P(x)}" by auto
  ultimately show "K({d\<in>U \<times> V. P(snd(d))})" by simp
qed

lemma SEP_mem_0: "SEP(K, \<lambda>d. fst(d) \<in> snd(d))"
proof (rule SEP_pairs [of "\<lambda>x y. x \<in> y"])
  fix U V assume "K(U)" "K(V)"
  then have "K(eps_on(U,V))" by (rule goedel_K)
  moreover have "{d\<in>U \<times> V. fst(d) \<in> snd(d)} = eps_on(U,V)" unfolding eps_on_def by auto
  ultimately show "K({d\<in>U \<times> V. fst(d) \<in> snd(d)})" by simp
qed

text \<open>The quantifier step uses that \<open>N\<close> is almost universal.\<close>

lemma collection:
  assumes "\<And>x. x \<in> A \<Longrightarrow> \<exists>y. P(x,y)"
  shows "\<exists>S. (\<forall>x\<in>A. \<exists>y\<in>S. P(x,y)) \<and> (\<forall>y\<in>S. \<exists>x\<in>A. P(x,y))"
proof -
  let ?a = "\<lambda>x. \<mu> a. \<exists>y\<in>Vset(a). P(x,y)"
  let ?S = "\<Union>x\<in>A. {y\<in>Vset(?a(x)). P(x,y)}"
  have "\<exists>y\<in>Vset(?a(x)). P(x,y)" if x: "x \<in> A" for x
  proof -
    from assms [OF x] obtain y where y: "P(x,y)" ..
    have "\<exists>y\<in>Vset(succ(rank(y))). P(x,y)" using y by (intro bexI) (assumption, simp add: VsetI)
    then show ?thesis by (rule LeastI) simp
  qed
  then have "(\<forall>x\<in>A. \<exists>y\<in>?S. P(x,y)) \<and> (\<forall>y\<in>?S. \<exists>x\<in>A. P(x,y))" by blast
  then show ?thesis by (rule exI [of _ ?S])
qed

lemma SEP_ex: assumes p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))" shows "SEP(K, \<lambda>e. \<exists>x. N(x) \<and> P(x,e))"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  let ?A = "{e\<in>A. \<exists>x. N(x) \<and> P(x,e)}"
  have "\<exists>S. (\<forall>e\<in>?A. \<exists>x\<in>S. N(x) \<and> P(x,e)) \<and> (\<forall>x\<in>S. \<exists>e\<in>?A. N(x) \<and> P(x,e))" by (rule collection) blast
  then obtain S where S: "\<forall>e\<in>?A. \<exists>x\<in>S. N(x) \<and> P(x,e)" "\<forall>x\<in>S. \<exists>e\<in>?A. N(x) \<and> P(x,e)" by blast
  from S(2) have "\<And>x. x \<in> S \<Longrightarrow> N(x)" by blast
  from K_cover [OF this] obtain Y where Y: "K(Y)" "S \<subseteq> Y" by blast
  have "?A = range({d\<in>Y \<times> A. P(fst(d), snd(d))})"
  proof (intro equalityI subsetI)
    fix e assume e: "e \<in> ?A"
    with S(1) obtain x where "x \<in> S" "P(x,e)" by blast
    then have "\<langle>x,e\<rangle> \<in> {d\<in>Y \<times> A. P(fst(d), snd(d))}" using Y(2) e by auto
    then show "e \<in> range({d\<in>Y \<times> A. P(fst(d), snd(d))})" by (rule rangeI)
  next
    fix e assume "e \<in> range({d\<in>Y \<times> A. P(fst(d), snd(d))})"
    then obtain x where "\<langle>x,e\<rangle> \<in> {d\<in>Y \<times> A. P(fst(d), snd(d))}" by (rule rangeE)
    then show "e \<in> ?A" using K_mem [OF _ Y(1)] by auto
  qed
  moreover have "K(range({d\<in>Y \<times> A. P(fst(d), snd(d))}))"
    by (rule K_range, rule SEP_D [OF p], rule goedel_K(2) [OF Y(1) A])
  ultimately show "K(?A)" by simp
qed

lemma SEP_all: assumes p: "SEP(K, \<lambda>d. P(fst(d), snd(d)))" shows "SEP(K, \<lambda>e. \<forall>x. N(x) \<longrightarrow> P(x,e))"
  by (rule SEP_cong [OF SEP_not [OF SEP_ex [of "\<lambda>x e. \<not> P(x,e)", OF SEP_not [OF p]]]]) blast

section \<open>Functions\<close>

lemma swap_last_iff: "\<langle>\<langle>u,v\<rangle>,w\<rangle> \<in> swap_last(A) \<longleftrightarrow> \<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> A"
  unfolding swap_last_def by (auto simp: Replace_iff)

lemma rotate_iff: "\<langle>\<langle>u,v\<rangle>,w\<rangle> \<in> rotate(A) \<longleftrightarrow> \<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> A"
  unfolding rotate_def by (auto simp: Replace_iff)

lemma eps_on_iff: "\<langle>u,v\<rangle> \<in> eps_on(A,B) \<longleftrightarrow> u \<in> A \<and> v \<in> B \<and> u \<in> v"
  unfolding eps_on_def by blast

lemma K_equal: assumes U: "K(U)" and V: "K(V)" shows "K({d\<in>U \<times> V. fst(d) = snd(d)})"
proof -
  let ?W = "\<Union>(U) \<union> \<Union>(V)"
  let ?E = "swap_last(converse(eps_on(?W,U)) \<times> V)" and ?F = "rotate(converse(eps_on(?W,V)) \<times> U)"
  have E: "\<langle>\<langle>u,v\<rangle>,z\<rangle> \<in> ?E \<longleftrightarrow> z \<in> u" and F: "\<langle>\<langle>u,v\<rangle>,z\<rangle> \<in> ?F \<longleftrightarrow> z \<in> v" if "u \<in> U" "v \<in> V" for u v z
    using that by (auto simp: swap_last_iff rotate_iff eps_on_iff)
  have "{d\<in>U \<times> V. fst(d) = snd(d)} = U \<times> V - domain((?E - ?F) \<union> (?F - ?E))"
  proof (intro equalityI subsetI)
    fix d assume "d \<in> {d\<in>U \<times> V. fst(d) = snd(d)}"
    then obtain u where d: "d = \<langle>u,u\<rangle>" "u \<in> U" "u \<in> V" by auto
    have "\<langle>d,z\<rangle> \<notin> (?E - ?F) \<union> (?F - ?E)" for z using E F d by simp
    then show "d \<in> U \<times> V - domain((?E - ?F) \<union> (?F - ?E))" using d by blast
  next
    fix d assume d: "d \<in> U \<times> V - domain((?E - ?F) \<union> (?F - ?E))"
    then obtain u v where e: "d = \<langle>u,v\<rangle>" "u \<in> U" "v \<in> V" by blast
    have "\<langle>d,z\<rangle> \<notin> (?E - ?F) \<union> (?F - ?E)" for z using d by blast
    then have "z \<in> u \<longleftrightarrow> z \<in> v" for z using E [OF e(2,3), of z] F [OF e(2,3), of z] unfolding e(1) by blast
    then have "u = v" by (intro equalityI subsetI) blast+
    then show "d \<in> {d\<in>U \<times> V. fst(d) = snd(d)}" using e by simp
  qed
  moreover have "K(?W)" using U V K_0 by (intro K_Un goedel_K)
  then have "K(?E)" "K(?F)" using U V K_0 by (blast intro: goedel_K)+
  then have "K(U \<times> V - domain((?E - ?F) \<union> (?F - ?E)))" using U V K_0 by (intro goedel_K(4,2,7) K_Un)
  ultimately show ?thesis by simp
qed

lemma FN_I: "(\<And>e. N(e) \<Longrightarrow> N(F(e))) \<Longrightarrow> SEP(K, \<lambda>d. fst(d) = F(snd(d))) \<Longrightarrow> FNK(N,K,F)"
  unfolding FNK_def by blast

lemma FN_N: "FNK(N,K,F) \<Longrightarrow> N(e) \<Longrightarrow> N(F(e))"
  unfolding FNK_def by blast

lemma FN_SEP: "FNK(N,K,F) \<Longrightarrow> SEP(K, \<lambda>d. fst(d) = F(snd(d)))"
  unfolding FNK_def by blast

lemma FN_id: "FNK(N,K, \<lambda>e. e)"
  using SEP_pairs [of "\<lambda>x y. x = y", OF K_equal] by (intro FN_I)

lemma graph:
  assumes f: "FNK(N,K,F)" and E: "K(E)"
  obtains Y G where "K(Y)" "K(G)" "\<And>e. e \<in> E \<Longrightarrow> F(e) \<in> Y" "\<And>u e. \<langle>u,e\<rangle> \<in> G \<longleftrightarrow> e \<in> E \<and> u = F(e)" "G \<subseteq> Y \<times> E"
proof -
  have "N(x)" if "x \<in> {F(e). e\<in>E}" for x using that FN_N [OF f] K_mem [OF _ E] by blast
  from K_cover [OF this] obtain Y where Y: "K(Y)" "{F(e). e\<in>E} \<subseteq> Y" by blast
  have G: "K({d\<in>Y \<times> E. fst(d) = F(snd(d))})" by (rule SEP_D [OF FN_SEP [OF f] goedel_K(2) [OF Y(1) E]])
  show thesis
  proof (rule that [OF Y(1) G])
    show m: "e \<in> E \<Longrightarrow> F(e) \<in> Y" for e using Y(2) by blast
    show "\<langle>u,e\<rangle> \<in> {d\<in>Y \<times> E. fst(d) = F(snd(d))} \<longleftrightarrow> e \<in> E \<and> u = F(e)" for u e using m by auto
    show "{d\<in>Y \<times> E. fst(d) = F(snd(d))} \<subseteq> Y \<times> E" by blast
  qed
qed

lemma SEP_comp: assumes p: "SEP(K,P)" and f: "FNK(N,K,F)" shows "SEP(K, \<lambda>e. P(F(e)))"
proof (rule SEP_I)
  fix A assume A: "K(A)"
  from f A obtain Y G where G: "K(Y)" "K(G)" "\<And>e. e \<in> A \<Longrightarrow> F(e) \<in> Y" "\<And>u e. \<langle>u,e\<rangle> \<in> G \<longleftrightarrow> e \<in> A \<and> u = F(e)"
    "G \<subseteq> Y \<times> A" by (rule graph) blast
  have "{e\<in>A. P(F(e))} = range({d\<in>G. P(fst(d))})" using G(4,5) by (intro equalityI subsetI) (auto intro!: rangeI)
  moreover have "K(range({d\<in>G. P(fst(d))}))" by (rule K_range [OF SEP_D [OF SEP_fst [OF p] G(2)]])
  ultimately show "K({e\<in>A. P(F(e))})" by simp
qed

lemma FN_comp: assumes f: "FNK(N,K,F)" and g: "FNK(N,K,G)" shows "FNK(N,K, \<lambda>e. F(G(e)))"
proof (rule FN_I)
  show "N(F(G(e)))" if "N(e)" for e by (rule FN_N [OF f FN_N [OF g that]])
  show "SEP(K, \<lambda>d. fst(d) = F(G(snd(d))))"
  proof (rule SEP_pairs [of "\<lambda>x y. x = F(G(y))"])
    fix U V assume U: "K(U)" and V: "K(V)"
    from g V obtain Y A where A: "K(Y)" "K(A)" "\<And>e. e \<in> V \<Longrightarrow> G(e) \<in> Y" "\<And>u e. \<langle>u,e\<rangle> \<in> A \<longleftrightarrow> e \<in> V \<and> u = G(e)"
      by (rule graph) blast
    from f A(1) obtain Z B where B: "K(Z)" "K(B)" "\<And>e. e \<in> Y \<Longrightarrow> F(e) \<in> Z" "\<And>u e. \<langle>u,e\<rangle> \<in> B \<longleftrightarrow> e \<in> Y \<and> u = F(e)"
      by (rule graph) blast
    let ?C = "domain(swap_last(B \<times> V) \<inter> rotate(converse(A) \<times> Z))"
    have "{d\<in>U \<times> V. fst(d) = F(G(snd(d)))} = (U \<times> V) \<inter> ?C"
    proof (intro equalityI subsetI)
      fix d assume "d \<in> {d\<in>U \<times> V. fst(d) = F(G(snd(d)))}"
      then obtain e where d: "d = \<langle>F(G(e)),e\<rangle>" "F(G(e)) \<in> U" "e \<in> V" by auto
      then have "\<langle>d,G(e)\<rangle> \<in> swap_last(B \<times> V) \<inter> rotate(converse(A) \<times> Z)"
        using A(3) B(3) by (simp add: swap_last_iff rotate_iff A(4) B(4))
      then show "d \<in> (U \<times> V) \<inter> ?C" using d by blast
    next
      fix d assume d: "d \<in> (U \<times> V) \<inter> ?C"
      then obtain u e z where e: "d = \<langle>u,e\<rangle>" "u \<in> U" "e \<in> V"
        and z: "\<langle>\<langle>u,e\<rangle>,z\<rangle> \<in> swap_last(B \<times> V)" "\<langle>\<langle>u,e\<rangle>,z\<rangle> \<in> rotate(converse(A) \<times> Z)" by blast
      from z have "u = F(z)" "z = G(e)" by (simp_all add: swap_last_iff rotate_iff A(4) B(4))
      then show "d \<in> {d\<in>U \<times> V. fst(d) = F(G(snd(d)))}" using e by simp
    qed
    moreover have "K((U \<times> V) \<inter> ?C)" using U V A(1,2) B(1,2) K_0 by (intro goedel_K)
    ultimately show "K({d\<in>U \<times> V. fst(d) = F(G(snd(d)))})" by simp
  qed
qed

lemma FN_Pair: assumes f: "FNK(N,K,F)" and g: "FNK(N,K,G)" shows "FNK(N,K, \<lambda>e. \<langle>F(e), G(e)\<rangle>)"
proof (rule FN_I)
  show "N(\<langle>F(e),G(e)\<rangle>)" if "N(e)" for e using FN_N [OF f that] FN_N [OF g that] by (rule N_pair)
  show "SEP(K, \<lambda>d. fst(d) = \<langle>F(snd(d)), G(snd(d))\<rangle>)"
  proof (rule SEP_pairs [of "\<lambda>x y. x = \<langle>F(y),G(y)\<rangle>"])
    fix U V assume U: "K(U)" and V: "K(V)"
    from f V obtain Y A where A: "K(Y)" "K(A)" "\<And>e. e \<in> V \<Longrightarrow> F(e) \<in> Y" "\<And>u e. \<langle>u,e\<rangle> \<in> A \<longleftrightarrow> e \<in> V \<and> u = F(e)"
      by (rule graph) blast
    from g V obtain Z B where B: "K(Z)" "K(B)" "\<And>e. e \<in> V \<Longrightarrow> G(e) \<in> Z" "\<And>u e. \<langle>u,e\<rangle> \<in> B \<longleftrightarrow> e \<in> V \<and> u = G(e)"
      by (rule graph) blast
    let ?C = "swap_last(A \<times> Z) \<inter> rotate(B \<times> Y)"
    have "{d\<in>U \<times> V. fst(d) = \<langle>F(snd(d)),G(snd(d))\<rangle>} = (U \<times> V) \<inter> ?C"
    proof (intro equalityI subsetI)
      fix d assume "d \<in> {d\<in>U \<times> V. fst(d) = \<langle>F(snd(d)),G(snd(d))\<rangle>}"
      then obtain e where d: "d = \<langle>\<langle>F(e),G(e)\<rangle>,e\<rangle>" "\<langle>F(e),G(e)\<rangle> \<in> U" "e \<in> V" by auto
      then have "d \<in> ?C" using A(3) B(3) by (simp add: swap_last_iff rotate_iff A(4) B(4))
      then show "d \<in> (U \<times> V) \<inter> ?C" using d by blast
    next
      fix d assume d: "d \<in> (U \<times> V) \<inter> ?C"
      then have "d \<in> swap_last(A \<times> Z)" by blast
      then obtain u v e where e: "d = \<langle>\<langle>u,v\<rangle>,e\<rangle>" unfolding swap_last_def by (blast elim: ReplaceE)
      with d have "u = F(e)" "v = G(e)" by (simp_all add: swap_last_iff rotate_iff A(4) B(4))
      then show "d \<in> {d\<in>U \<times> V. fst(d) = \<langle>F(snd(d)),G(snd(d))\<rangle>}" using d e by simp
    qed
    moreover have "K((U \<times> V) \<inter> ?C)" using U V A(1,2) B(1,2) K_0 by (intro goedel_K)
    ultimately show "K({d\<in>U \<times> V. fst(d) = \<langle>F(snd(d)),G(snd(d))\<rangle>})" by simp
  qed
qed

lemma N_fst: assumes e: "N(e)" shows "N(fst(e))" "N(snd(e))"
proof -
  from pair_or_not [of e] have "N(fst(e)) \<and> N(snd(e))"
  proof (elim disjE exE conjE)
    fix a b assume ab: "e = \<langle>a,b\<rangle>"
    from N_pairD [OF e [unfolded ab]] show ?thesis unfolding ab by simp
  next
    assume "fst(e) = 0" "snd(e) = 0" then show ?thesis using N_0 by simp
  qed
  then show "N(fst(e))" "N(snd(e))" by blast+
qed

lemma FN_fst_0: "FNK(N,K, \<lambda>e. fst(e))"
proof (rule FN_I)
  show "N(fst(e))" if "N(e)" for e using that by (rule N_fst)
  show "SEP(K, \<lambda>d. fst(d) = fst(snd(d)))"
  proof (rule SEP_pairs [of "\<lambda>x y. x = fst(y)"])
    fix U V assume U: "K(U)" and V: "K(V)"
    let ?D = "domain(V)" and ?R = "range(V)"
    let ?I = "{d\<in>?D \<times> ?D. fst(d) = snd(d)}"
    let ?C = "converse(swap_last(?I \<times> ?R)) \<union> {0} \<times> (V - ?D \<times> ?R)"
    have "{d\<in>U \<times> V. fst(d) = fst(snd(d))} = (U \<times> V) \<inter> ?C"
    proof (intro equalityI subsetI)
      fix d assume "d \<in> {d\<in>U \<times> V. fst(d) = fst(snd(d))}"
      then obtain e where d: "d = \<langle>fst(e),e\<rangle>" "fst(e) \<in> U" "e \<in> V" by auto
      from pair_or_not [of e] have "d \<in> ?C"
      proof (elim disjE exE conjE)
        fix a b assume e: "e = \<langle>a,b\<rangle>"
        then have "a \<in> ?D" "b \<in> ?R" using d(3) by blast+
        then show ?thesis using d(1) e by (simp add: swap_last_iff)
      next
        assume "fst(e) = 0" "\<forall>a b. e \<noteq> \<langle>a,b\<rangle>" then show ?thesis using d(1,3) by blast
      qed
      moreover have "d \<in> U \<times> V" using d by simp
      ultimately show "d \<in> (U \<times> V) \<inter> ?C" by (rule IntI [rotated])
    next
      fix d assume d: "d \<in> (U \<times> V) \<inter> ?C"
      then obtain u e where e: "d = \<langle>u,e\<rangle>" "u \<in> U" "e \<in> V" by blast
      from d have "\<langle>u,e\<rangle> \<in> converse(swap_last(?I \<times> ?R)) \<or> \<langle>u,e\<rangle> \<in> {0} \<times> (V - ?D \<times> ?R)" unfolding e(1) by blast
      then have "u = fst(e)"
      proof
        assume "\<langle>u,e\<rangle> \<in> converse(swap_last(?I \<times> ?R))"
        then have h: "\<langle>e,u\<rangle> \<in> swap_last(?I \<times> ?R)" by blast
        then obtain a b where ab: "e = \<langle>a,b\<rangle>" unfolding swap_last_def by (blast elim: ReplaceE)
        with h show ?thesis by (simp add: swap_last_iff)
      next
        assume h: "\<langle>u,e\<rangle> \<in> {0} \<times> (V - ?D \<times> ?R)"
        then have "fst(e) = 0" by (blast intro: not_pair)
        with h show ?thesis by simp
      qed
      then show "d \<in> {d\<in>U \<times> V. fst(d) = fst(snd(d))}" using e by simp
    qed
    moreover have DR: "K(?D)" "K(?R)" using V K_0 by (blast intro: goedel_K K_range)+
    then have "K(?I)" by (blast intro: K_equal)
    then have "K((U \<times> V) \<inter> ?C)" using U V DR K_0 by (intro goedel_K K_Un K_cons)
    ultimately show "K({d\<in>U \<times> V. fst(d) = fst(snd(d))})" by simp
  qed
qed

lemma FN_snd_0: "FNK(N,K, \<lambda>e. snd(e))"
proof (rule FN_I)
  show "N(snd(e))" if "N(e)" for e using that by (rule N_fst)
  show "SEP(K, \<lambda>d. fst(d) = snd(snd(d)))"
  proof (rule SEP_pairs [of "\<lambda>x y. x = snd(y)"])
    fix U V assume U: "K(U)" and V: "K(V)"
    let ?D = "domain(V)" and ?R = "range(V)"
    let ?I = "{d\<in>?R \<times> ?R. fst(d) = snd(d)}"
    let ?C = "converse(rotate(?I \<times> ?D)) \<union> {0} \<times> (V - ?D \<times> ?R)"
    have "{d\<in>U \<times> V. fst(d) = snd(snd(d))} = (U \<times> V) \<inter> ?C"
    proof (intro equalityI subsetI)
      fix d assume "d \<in> {d\<in>U \<times> V. fst(d) = snd(snd(d))}"
      then obtain e where d: "d = \<langle>snd(e),e\<rangle>" "snd(e) \<in> U" "e \<in> V" by auto
      from pair_or_not [of e] have "d \<in> ?C"
      proof (elim disjE exE conjE)
        fix a b assume e: "e = \<langle>a,b\<rangle>"
        then have "a \<in> ?D" "b \<in> ?R" using d(3) by blast+
        then show ?thesis using d(1) e by (simp add: rotate_iff)
      next
        assume "snd(e) = 0" "\<forall>a b. e \<noteq> \<langle>a,b\<rangle>" then show ?thesis using d(1,3) by blast
      qed
      moreover have "d \<in> U \<times> V" using d by simp
      ultimately show "d \<in> (U \<times> V) \<inter> ?C" by (rule IntI [rotated])
    next
      fix d assume d: "d \<in> (U \<times> V) \<inter> ?C"
      then obtain u e where e: "d = \<langle>u,e\<rangle>" "u \<in> U" "e \<in> V" by blast
      from d have "\<langle>u,e\<rangle> \<in> converse(rotate(?I \<times> ?D)) \<or> \<langle>u,e\<rangle> \<in> {0} \<times> (V - ?D \<times> ?R)" unfolding e(1) by blast
      then have "u = snd(e)"
      proof
        assume "\<langle>u,e\<rangle> \<in> converse(rotate(?I \<times> ?D))"
        then have h: "\<langle>e,u\<rangle> \<in> rotate(?I \<times> ?D)" by blast
        then obtain a b where ab: "e = \<langle>a,b\<rangle>" unfolding rotate_def by (blast elim: ReplaceE)
        with h show ?thesis by (simp add: rotate_iff)
      next
        assume h: "\<langle>u,e\<rangle> \<in> {0} \<times> (V - ?D \<times> ?R)"
        then have "snd(e) = 0" by (blast intro: not_pair)
        with h show ?thesis by simp
      qed
      then show "d \<in> {d\<in>U \<times> V. fst(d) = snd(snd(d))}" using e by simp
    qed
    moreover have DR: "K(?D)" "K(?R)" using V K_0 by (blast intro: goedel_K K_range)+
    then have "K(?I)" by (blast intro: K_equal)
    then have "K((U \<times> V) \<inter> ?C)" using U V DR K_0 by (intro goedel_K K_Un K_cons)
    ultimately show "K({d\<in>U \<times> V. fst(d) = snd(snd(d))})" by simp
  qed
qed

lemma FN_const: assumes a: "K(a)" shows "FNK(N,K, \<lambda>e. a)"
proof (rule FN_I [OF K_N [OF a]])
  have "SEP(K, \<lambda>x. x = a)"
  proof (rule SEP_I)
    fix A assume A: "K(A)"
    have "{x\<in>A. x = a} = A \<inter> {a,a}" by blast
    then show "K({x\<in>A. x = a})" using goedel_K(5) [OF A goedel_K(1) [OF a a]] by simp
  qed
  then show "SEP(K, \<lambda>d. fst(d) = a)" by (rule SEP_fst)
qed

subsection \<open>Sets with a parameter from \<open>N\<close>\<close>

text \<open>A property that has \<open>SEP\<close> for \<open>K\<close> has it for \<open>N\<close> as well, also when a parameter \<open>e \<in> N\<close> is fixed.\<close>

lemma SEP_slice:
  assumes q: "SEP(K, \<lambda>d. Q(fst(d), snd(d)))" and Y: "N(Y)" and e: "N(e)" shows "N({x\<in>Y. Q(x,e)})"
proof -
  have "\<And>x. x \<in> Y \<Longrightarrow> N(x)" using Y by (rule mem_N [rotated])
  from K_cover [OF this] obtain Y' where Y': "K(Y')" "Y \<subseteq> Y'" by blast
  have "\<And>x. x \<in> {e} \<Longrightarrow> N(x)" using e by blast
  from K_cover [OF this] obtain E where E: "K(E)" "e \<in> E" by blast
  have 1: "N({d\<in>Y' \<times> E. Q(fst(d), snd(d))})" by (rule K_N, rule SEP_D [OF q], rule goedel_K(2) [OF Y'(1) E(1)])
  have 2: "N(Y \<times> {e,e})" using Y goedel(1) [OF e e] by (rule goedel)
  have "{x\<in>Y. Q(x,e)} = domain({d\<in>Y' \<times> E. Q(fst(d), snd(d))} \<inter> (Y \<times> {e,e}))"
    using Y'(2) E(2) by (intro equalityI subsetI) (auto simp: domain_iff)
  then show ?thesis using goedel(7) [OF goedel(5) [OF 1 2] N_0] by simp
qed

lemma SEP_N: assumes q: "SEP(K,P)" shows "SEP(N,P)"
proof (unfold SEP_def, intro allI impI)
  fix Y assume Y: "N(Y)"
  have "\<And>x. x \<in> Y \<Longrightarrow> N(x)" using Y by (rule mem_N [rotated])
  from K_cover [OF this] obtain Y' where Y': "K(Y')" "Y \<subseteq> Y'" by blast
  have "{x\<in>Y. P(x)} = Y \<inter> {x\<in>Y'. P(x)}" using Y'(2) by blast
  then show "N({x\<in>Y. P(x)})" using goedel(5) [OF Y K_N [OF SEP_D [OF q Y'(1)]]] by simp
qed

end

text \<open>The case of an inner model \<open>N\<close>, with \<open>K = N\<close>\<close>

locale inner =
  fixes N :: "i \<Rightarrow> o"
  assumes inner: "inner_model(N)"

sublocale inner \<subseteq> amenable N N
proof
  show "inner_model(N)" by (rule inner)
  show "\<And>x. N(x) \<Longrightarrow> N(x)" .
  show "Goedel_closed(N)" using inner unfolding inner_model_def by blast
  show "\<exists>Y. N(Y) \<and> A \<subseteq> Y" if "\<And>x. x \<in> A \<Longrightarrow> N(x)" for A
    using inner that unfolding inner_model_def almost_universal_def by blast
qed

end
