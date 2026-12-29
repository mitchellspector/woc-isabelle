theory Inner_Model_Axioms
  imports Inner_Model_Operations
begin

text \<open>
  What the definition of \<open>inner_model\<close> gives: the class contains every ordinal, and the axioms of ZF hold in it.

  The axioms are stated with the predicates \<open>extensionality\<close>, \<open>foundation_ax\<close>, \<open>upair_ax\<close>, \<open>Union_ax\<close>, \<open>power_ax\<close>,
  \<open>separation\<close> and \<open>strong_replacement\<close> of Isabelle's library, in which every quantifier is restricted to the class.
  Separation and Replacement are schemes. They are proved for every formula by rules for \<open>\<in>\<close>, \<open>=\<close>, the
  connectives and the quantifiers restricted to the class.
\<close>

theorem inner_model_ordinals: assumes N: "inner_model(N)" and \<alpha>: "Ord(\<alpha>)" shows "N(\<alpha>)"
proof -
  interpret inner N using N by unfold_locales
  from \<alpha> show ?thesis by (rule N_Ord)
qed

theorem inner_model_axioms:
  assumes N: "inner_model(N)"
  shows "extensionality(N)" "foundation_ax(N)" "upair_ax(N)" "Union_ax(N)" "power_ax(N)" "N(nat)"
proof -
  interpret inner N using N by unfold_locales
  show "extensionality(N)" unfolding extensionality_def rall_def
  proof (intro allI impI)
    fix x y assume x: "N(x)" and y: "N(y)" and e: "\<forall>z. N(z) \<longrightarrow> (z \<in> x \<longleftrightarrow> z \<in> y)"
    show "x = y" using e mem_N [OF _ x] mem_N [OF _ y] by (intro equalityI subsetI) blast+
  qed
  show "foundation_ax(N)" unfolding foundation_ax_def rall_def rex_def
  proof (intro allI impI)
    fix x assume x: "N(x)" and "\<exists>y. N(y) \<and> y \<in> x"
    then have "x \<noteq> 0" by blast
    with foundation [of x] obtain y where y: "y \<in> x" "\<forall>z\<in>y. z \<notin> x" by blast
    then show "\<exists>y. N(y) \<and> y \<in> x \<and> \<not> (\<exists>z. N(z) \<and> z \<in> x \<and> z \<in> y)" using mem_N [OF y(1) x] by blast
  qed
  show "upair_ax(N)" unfolding upair_ax_def rall_def rex_def upair_def
    using goedel(1) by blast
  show "Union_ax(N)" unfolding Union_ax_def rall_def rex_def big_union_def
  proof (intro allI impI)
    fix x assume x: "N(x)"
    have "N(\<Union>(x))" using x N_0 by (rule goedel(6))
    then show "\<exists>z. N(z) \<and> (\<forall>u. N(u) \<longrightarrow> (u \<in> z \<longleftrightarrow> (\<exists>y. N(y) \<and> y \<in> x \<and> u \<in> y)))" using mem_N [OF _ x] by blast
  qed
  show "power_ax(N)" unfolding power_ax_def rall_def rex_def powerset_def subset_def
  proof (intro allI impI)
    fix x assume x: "N(x)"
    have p: "N({y\<in>Pow(x). N(y)})" by (rule N_by, intro closure FN_const [OF x])
    have "u \<in> {y\<in>Pow(x). N(y)} \<longleftrightarrow> (\<forall>v. N(v) \<longrightarrow> v \<in> u \<longrightarrow> v \<in> x)" if u: "N(u)" for u
      using u mem_N [OF _ u] by blast
    with p show "\<exists>z. N(z) \<and> (\<forall>u. N(u) \<longrightarrow> (u \<in> z \<longleftrightarrow> (\<forall>v. N(v) \<longrightarrow> v \<in> u \<longrightarrow> v \<in> x)))" by blast
  qed
  show "N(nat)" using Ord_nat by (rule N_Ord)
qed

text \<open>Separation: \<open>SEP(N,P)\<close> is the instance of Separation in \<open>N\<close> for \<open>P\<close>. It holds for every property \<open>P\<close> given by a
  formula with parameters in \<open>N\<close> and quantifiers restricted to \<open>N\<close>. A sequence of variables is given as one
  variable \<open>e\<close>; its members are obtained from \<open>e\<close> by \<open>fst\<close> and \<open>snd\<close>.\<close>

theorem inner_model_separation:
  assumes N: "inner_model(N)"
  shows "SEP(N,P) \<longleftrightarrow> separation(N,P)"
    and "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) \<in> G(e))"
    and "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) = G(e))"
    and "SEP(N,P) \<Longrightarrow> SEP(N, \<lambda>e. \<not> P(e))"
    and "SEP(N,P) \<Longrightarrow> SEP(N,Q) \<Longrightarrow> SEP(N, \<lambda>e. P(e) \<and> Q(e))"
    and "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> SEP(N, \<lambda>e. \<exists>x. N(x) \<and> R(x,e))"
    and "FN(N, \<lambda>e. e)"
    and "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. fst(F(e)))"
    and "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. snd(F(e)))"
    and "N(c) \<Longrightarrow> FN(N, \<lambda>e. c)"
proof -
  interpret inner N using N by unfold_locales
  show "SEP(N,P) \<longleftrightarrow> separation(N,P)"
  proof
    assume p: "SEP(N,P)"
    show "separation(N,P)" unfolding separation_def rall_def rex_def
    proof (intro allI impI)
      fix z assume "N(z)"
      with p have "N({x\<in>z. P(x)})" by (rule SEP_D)
      then show "\<exists>y. N(y) \<and> (\<forall>x. N(x) \<longrightarrow> (x \<in> y \<longleftrightarrow> x \<in> z \<and> P(x)))" by blast
    qed
  next
    assume p: "separation(N,P)"
    show "SEP(N,P)"
    proof (rule SEP_I)
      fix A assume A: "N(A)"
      with p obtain y where y: "N(y)" "\<forall>x. N(x) \<longrightarrow> (x \<in> y \<longleftrightarrow> x \<in> A \<and> P(x))"
        unfolding separation_def rall_def rex_def by blast
      have "{x\<in>A. P(x)} = y" using y(2) mem_N [OF _ y(1)] mem_N [OF _ A] by (intro equalityI subsetI) blast+
      with y(1) show "N({x\<in>A. P(x)})" by simp
    qed
  qed
  show "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) \<in> G(e))" "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) = G(e))"
    "SEP(N,P) \<Longrightarrow> SEP(N, \<lambda>e. \<not> P(e))" "SEP(N,P) \<Longrightarrow> SEP(N,Q) \<Longrightarrow> SEP(N, \<lambda>e. P(e) \<and> Q(e))"
    "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> SEP(N, \<lambda>e. \<exists>x. N(x) \<and> R(x,e))" "FN(N, \<lambda>e. e)"
    "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. fst(F(e)))" "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. snd(F(e)))"
    by (intro closure; assumption)+
  show "FN(N, \<lambda>e. c)" if "N(c)" using that by (rule FN_const)
qed

text \<open>Replacement, for the same formulas\<close>

theorem inner_model_replacement:
  assumes N: "inner_model(N)" and p: "SEP(N, \<lambda>d. R(fst(d),snd(d)))" shows "strong_replacement(N,R)"
proof -
  interpret inner N using N by unfold_locales
  show ?thesis unfolding strong_replacement_def rall_def rex_def univalent_def
  proof (intro allI impI)
    fix A assume A: "N(A)" and u: "\<forall>x. N(x) \<longrightarrow> x \<in> A \<longrightarrow> (\<forall>y. N(y) \<longrightarrow> (\<forall>z. N(z) \<longrightarrow> R(x,y) \<and> R(x,z) \<longrightarrow> y = z))"
    let ?Y = "{y. x\<in>A, N(y) \<and> R(x,y)}"
    have m: "y \<in> ?Y \<longleftrightarrow> N(y) \<and> (\<exists>x\<in>A. R(x,y))" for y
    proof
      assume "y \<in> ?Y" then show "N(y) \<and> (\<exists>x\<in>A. R(x,y))" by (rule ReplaceE) blast
    next
      assume "N(y) \<and> (\<exists>x\<in>A. R(x,y))"
      then obtain x where x: "N(y)" "x \<in> A" "R(x,y)" by blast
      show "y \<in> ?Y"
      proof (rule ReplaceI [OF _ x(2)])
        show "N(y) \<and> R(x,y)" using x by blast
        show "z = y" if "N(z) \<and> R(x,z)" for z using u mem_N [OF x(2) A] x that by blast
      qed
    qed
    have "\<And>y. y \<in> ?Y \<Longrightarrow> N(y)" unfolding m by blast
    from cover_N [OF this] obtain T where T: "N(T)" "?Y \<subseteq> T" by blast
    show "\<exists>Y. N(Y) \<and> (\<forall>b. N(b) \<longrightarrow> (b \<in> Y \<longleftrightarrow> (\<exists>x. N(x) \<and> x \<in> A \<and> R(x,b))))"
    proof (rule exI, rule conjI)
      show "N({y\<in>T. \<exists>x\<in>A. R(x,y)})"
        by (rule N_by, intro closure SEP_app2 [OF p] FN_const [OF T(1)] FN_const [OF A])
      show "\<forall>b. N(b) \<longrightarrow> (b \<in> {y\<in>T. \<exists>x\<in>A. R(x,y)} \<longleftrightarrow> (\<exists>x. N(x) \<and> x \<in> A \<and> R(x,b)))"
      proof (rule allI, rule impI, rule iffI)
        fix y assume y: "N(y)"
        show "\<exists>x. N(x) \<and> x \<in> A \<and> R(x,y)" if "y \<in> {y\<in>T. \<exists>x\<in>A. R(x,y)}" using that mem_N [OF _ A] by blast
        assume "\<exists>x. N(x) \<and> x \<in> A \<and> R(x,y)"
        then have x: "\<exists>x\<in>A. R(x,y)" by blast
        with y have "y \<in> ?Y" unfolding m by blast
        with T(2) have "y \<in> T" by (rule subsetD)
        with x show "y \<in> {y\<in>T. \<exists>x\<in>A. R(x,y)}" by blast
      qed
    qed
  qed
qed

end
