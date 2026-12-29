theory Statements
  imports Shift_Graph Lemma_4_1 Proposition_6_3 Theorem_C Theorem_D Lemma_7_1
begin

text \<open>
  THE STATEMENTS THAT ARE PROVED IN THIS PACKAGE

  This file states the verified results of Mitchell Spector, "The Incompatibility of Infinite-Exponent
  Partition Relations with Well-Ordered Choice" (Hexagon 2612.06433), in the order of the paper. The
  numbering is that of the draft dated December 27, 2026. To compare what has been proved with the paper
  it is enough to read this file. The other files contain the proofs.

    Part 1 spells out every definition that the results use. Each one is a lemma, so Isabelle has checked
      that the formula shown here agrees with the definition used in the proofs.
    Part 2 states the results. A note says where the wording differs from the paper.
    Part 3 does for the notions of Isabelle's library what Part 1 does for the definitions of this package.
    Part 4 is an audit. It stops with an error if any step is unproved, if any axiom beyond those of ZF is
      present, or if a result uses a notion that is not covered by Parts 1 and 3.

  The file Tests.thy tries the definitions on cases where the answer is known.

  How to read the symbols:

    \<open>0\<close> is the empty set and the number zero. Each ordinal is the set of the smaller ordinals, so
      \<open>2 = {0,1}\<close>, \<open>\<omega>\<close> is the set of natural numbers, and \<open>i \<in> n\<close> means \<open>i < n\<close>.
    \<open>f`x\<close> is the value of the function \<open>f\<close> at \<open>x\<close>, and \<open>A \<rightarrow> B\<close> is the set of functions from \<open>A\<close> to \<open>B\<close>.
    \<open>\<langle>a,b\<rangle>\<close> is an ordered pair, \<open>Pow(A)\<close> is the power set, and \<open>\<lambda>x\<in>A. t\<close> is the function on \<open>A\<close> with value \<open>t\<close> at \<open>x\<close>.
    \<open>\<alpha> \<le> \<beta>\<close> and \<open>\<alpha> < \<beta>\<close> are used for ordinals only, and they include the claim that \<open>\<alpha>\<close> and \<open>\<beta>\<close> are ordinals.
    \<open>\<mu> x. P(x)\<close> is the least ordinal \<open>x\<close> with \<open>P(x)\<close>.
    \<open>m #+ n\<close> and \<open>m #- n\<close> are the sum and the difference of natural numbers, where \<open>m #- n = 0\<close> if \<open>m < n\<close>.
    \<open>\<gamma> ++ \<alpha>\<close> is the ordinal sum, \<open>Vset(\<alpha>)\<close> is \<open>V_\<alpha>\<close>, and \<open>S^j (a)\<close> is \<open>S\<close> applied \<open>j\<close> times to \<open>a\<close>.
    \<open>[]\<close>, \<open>[p]\<close> and \<open>[p,x]\<close> are finite lists, and \<open>ps @ e\<close> is the list \<open>ps\<close> followed by the list \<open>e\<close>.
    "assumes A and B shows C" and \<open>A \<Longrightarrow> B \<Longrightarrow> C\<close> both mean: if \<open>A\<close> and \<open>B\<close>, then \<open>C\<close>. Letters that are not
      bound by a quantifier stand for arbitrary sets.

  The paper's \<open>\<lambda>\<close> is written \<open>\<Lambda>\<close>, because \<open>\<lambda>\<close> is a reserved symbol, and \<open>\<mu> = \<omega>\<^sub>1\<close> is written \<open>\<omega>\<^sub>1\<close>.
\<close>

abbreviation omega_1 :: i  (\<open>\<omega>\<^sub>1\<close>)
  where "\<omega>\<^sub>1 \<equiv> csucc(\<omega>)"

(* Remove notation that could be read in two ways. The library has a second name for the number 3. The file
   Lemma_3_1.thy uses [X]\<^sup>\<omega> for all infinite subsets of X, and defines \<omega> \<rightarrow> (\<omega>)\<^sup>\<omega> separately. Here [A]\<^sup>\<alpha> and
   \<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha> always have the paper's meaning, also when \<alpha> is \<omega>. *)
no_notation digit3  (\<open>3\<close>)
no_notation infinite_subsets  (\<open>[_]\<^sup>\<omega>\<close>)
no_notation omega_arrow  (\<open>\<omega> \<rightarrow> '(\<omega>')\<^sup>\<omega>\<close>)

text \<open>Two lemmas that are used in the proofs below\<close>

lemma conj_right: "(P \<and> Q) \<and> R \<longleftrightarrow> P \<and> (Q \<and> R)"
  by blast

lemma omega_1_ranks: assumes "DC" "Ord(\<theta>)" "0 \<in> \<theta>" shows "rank_setup(\<omega>\<^sub>1,\<theta>)"
proof
  show "DC" by (rule assms)
  show "Limit(\<omega>\<^sub>1)" using InfCard_csucc [OF InfCard_nat] by (rule InfCard_is_Limit)
  show "\<exists>k\<in>\<omega>\<^sub>1. \<forall>n\<in>\<omega>. f`n \<le> k" if "f \<in> \<omega> \<rightarrow> \<omega>\<^sub>1" for f using assms(1) that by (rule bounded_in_omega1)
  show "Ord(\<theta>)" "0 \<in> \<theta>" using assms by blast+
qed

section \<open>Part 1. The definitions\<close>

subsection \<open>Choice principles (Section 1 of the paper)\<close>

text \<open>WOC: for each ordinal \<open>\<eta>\<close>, every family \<open>\<langle>A_\<xi> : \<xi> < \<eta>\<rangle>\<close> of nonempty sets has a choice function.\<close>

lemma meaning_of_WOC:
  "WOC \<longleftrightarrow> (\<forall>\<eta> A. Ord(\<eta>) \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0) \<longrightarrow> (\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>))"
proof
  assume woc: "WOC"
  show "\<forall>\<eta> A. Ord(\<eta>) \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0) \<longrightarrow> (\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>)"
  proof (intro allI impI, elim conjE)
    fix \<eta> A assume "Ord(\<eta>)" and ne: "\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0"
    then show "\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>" by (intro WOC_choice [OF woc]) blast+
  qed
next
  assume h: "\<forall>\<eta> A. Ord(\<eta>) \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0) \<longrightarrow> (\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>)"
  show "WOC" unfolding WOC_def
  proof (intro allI impI, elim conjE)
    fix \<eta> A assume "Ord(\<eta>)" "\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0"
    with h obtain g where "\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>" by blast
    then have "(\<lambda>\<xi>\<in>\<eta>. g`\<xi>) \<in> (\<Prod>\<xi>\<in>\<eta>. A`\<xi>)" by (intro lam_type) blast
    then show "\<exists>g. g \<in> (\<Prod>\<xi>\<in>\<eta>. A`\<xi>)" ..
  qed
qed

text \<open>DC: if \<open>A\<close> is not empty and every \<open>x \<in> A\<close> is related to some \<open>y \<in> A\<close>, there is an infinite sequence of
  members of \<open>A\<close> in which each term is related to the next.\<close>

lemma meaning_of_DC:
  "DC \<longleftrightarrow> (\<forall>A R. A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R) \<longrightarrow> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R))"
  unfolding DC_def ..

subsection \<open>Unbounded families (Section 1)\<close>

lemma meaning_of_eventually_le:
  "f \<le>\<^sup>* g \<longleftrightarrow> (\<exists>m\<in>\<omega>. \<forall>n\<in>\<omega>. m \<le> n \<longrightarrow> f`n \<le> g`n)"
  unfolding eventually_le_def ..

lemma meaning_of_unbounded:
  "unbounded_family(F) \<longleftrightarrow> F \<subseteq> (\<omega> \<rightarrow> \<omega>) \<and> \<not> (\<exists>g \<in> \<omega> \<rightarrow> \<omega>. \<forall>f\<in>F. f \<le>\<^sup>* g)"
  unfolding unbounded_family_def ..

subsection \<open>Partition relations (Section 1)\<close>

text \<open>\<open>[A]\<^sup>\<alpha>\<close> is the set of subsets of \<open>A\<close> of order type \<open>\<alpha>\<close>. A set \<open>a\<close> of ordinals has order type \<open>\<alpha>\<close> if
  there is an increasing bijection from \<open>a\<close> onto \<open>\<alpha>\<close>.\<close>

lemma meaning_of_subsets_of_type:
  "[A]\<^sup>\<alpha> = {a \<in> Pow(A). order_type(a) = \<alpha>}"
  unfolding subsets_of_type_def ..

lemma meaning_of_order_type:
  assumes "Ord(\<Lambda>)" "a \<subseteq> \<Lambda>"
  shows "order_type(a) = \<alpha> \<longleftrightarrow> Ord(\<alpha>) \<and> (\<exists>h \<in> bij(a,\<alpha>). \<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y)"
proof
  interpret ordinal_sets \<Lambda> using assms(1) by unfold_locales
  assume t: "order_type(a) = \<alpha>"
  have "Ord(order_type(a))" unfolding order_type_def using wo_subset [OF assms(2)] by (rule Ord_ordertype)
  moreover have "\<exists>h \<in> bij(a, order_type(a)). \<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y" using assms(2) by (rule collapse)
  ultimately show "Ord(\<alpha>) \<and> (\<exists>h \<in> bij(a,\<alpha>). \<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y)" unfolding t ..
next
  assume "Ord(\<alpha>) \<and> (\<exists>h \<in> bij(a,\<alpha>). \<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y)"
  then obtain h where o: "Ord(\<alpha>)" and h: "h \<in> bij(a,\<alpha>)" and p: "\<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y" by blast
  have "order_type(a) = order_type(\<alpha>)" using h well_ord_Memrel [OF o] by (rule same_type) (use p in blast)
  then show "order_type(a) = \<alpha>" using type_of_ordinal [OF o] by simp
qed

text \<open>\<open>\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>\<close>: every \<open>c : [\<Lambda>]\<^sup>\<alpha> \<rightarrow> 2\<close> is constant on \<open>[H]\<^sup>\<alpha>\<close> for some \<open>H \<in> [\<Lambda>]\<^sup>\<beta>\<close>.\<close>

lemma meaning_of_arrow:
  "\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha> \<longleftrightarrow> (\<forall>c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> 2. \<exists>H \<in> [\<Lambda>]\<^sup>\<beta>. \<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>\<alpha>. c`a = i)"
  unfolding arrow_def ..

text \<open>The negation of \<open>\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>\<close>: some coloring of \<open>[\<Lambda>]\<^sup>\<alpha>\<close> by natural numbers takes every value in \<open>\<omega>\<close>
  on \<open>[H]\<^sup>\<alpha>\<close>, for every \<open>H \<in> [\<Lambda>]\<^sup>\<beta>\<close>.\<close>

lemma meaning_of_not_square_arrow:
  "\<not> (\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>) \<longleftrightarrow> (\<exists>c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>. \<forall>H \<in> [\<Lambda>]\<^sup>\<beta>. \<forall>n\<in>\<omega>. \<exists>a \<in> [H]\<^sup>\<alpha>. c`a = n)"
  unfolding square_arrow_def by blast

subsection \<open>The shift and the forward orbit (Section 1)\<close>

text \<open>The infinite subsets of \<open>\<Lambda>\<close>, of any order type. \<open>S(a)\<close> is \<open>a\<close> without its least member, and the
  forward orbit of \<open>a\<close> consists of the sets \<open>S^j (a)\<close> for \<open>j \<in> \<omega>\<close>.\<close>

lemma meaning_of_infinite_subsets:
  "infinite_subsets(\<Lambda>) = {a \<in> Pow(\<Lambda>). \<not> Finite(a)}"
  unfolding infinite_subsets_def ..

lemma meaning_of_S:
  "S(a) = a - {\<mu> x. x \<in> a}"
  unfolding S_def minimum_def ..

text \<open>The first \<open>\<omega>\<close> members of \<open>a\<close> are those with only finitely many members of \<open>a\<close> below them.\<close>

lemma meaning_of_first_members:
  "first_members(a) = {x \<in> a. Finite(a \<inter> x)}"
  unfolding first_members_def ..

subsection \<open>Cofinal sequences (Lemma 3.1)\<close>

lemma meaning_of_cofinal_seq:
  "cofinal_seq(h,\<zeta>) \<longleftrightarrow>
     h \<in> \<omega> \<rightarrow> \<zeta> \<and> (\<forall>m\<in>\<omega>. \<forall>n\<in>\<omega>. m < n \<longrightarrow> h`m < h`n) \<and> (\<forall>x\<in>\<zeta>. \<exists>n\<in>\<omega>. x \<le> h`n)"
  unfolding cofinal_seq_def ..

lemma meaning_of_cofinality_omega:
  "cofinality_omega(\<zeta>) \<longleftrightarrow> (\<exists>h. cofinal_seq(h,\<zeta>))"
  unfolding cofinality_omega_def ..

subsection \<open>Colorings of the shift graph (Section 3)\<close>

text \<open>The coloring \<open>c\<close> gives \<open>a\<close> and \<open>S(a)\<close> different colors, for every infinite \<open>a \<subseteq> \<Lambda>\<close>.\<close>

lemma meaning_of_proper_coloring:
  "proper_coloring(\<Lambda>,c) \<longleftrightarrow> (\<forall>a \<in> infinite_subsets(\<Lambda>). c`a \<noteq> c`(S(a)))"
  unfolding proper_coloring_def ..

text \<open>Adjacent letters of the word \<open>s\<close> of length \<open>n\<close> are different.\<close>

lemma meaning_of_proper_word:
  "proper_word(n,s) \<longleftrightarrow> (\<forall>i\<in>\<omega>. succ(i) \<in> n \<longrightarrow> s`i \<noteq> s`succ(i))"
  unfolding proper_word_def ..

text \<open>The shift graph on the family \<open>V\<close> has a proper coloring with \<open>k\<close> colors.\<close>

lemma meaning_of_colorable:
  "colorable(V,k) \<longleftrightarrow> (\<exists>c \<in> V \<rightarrow> k. \<forall>a\<in>V. c`a \<noteq> c`(S(a)))"
  unfolding colorable_def ..

text \<open>The property of Truss's model that is quoted in the paper: every two-coloring of \<open>[\<omega>]\<^sup>\<omega>\<close> is constant
  on some family \<open>{a : A \<subseteq> a \<subseteq> B}\<close> where \<open>A\<close> and \<open>B - A\<close> are infinite. It is a hypothesis of
  \<open>Statement_Sharpness\<close>.\<close>

lemma meaning_of_constant_on_intervals:
  "constant_on_intervals \<longleftrightarrow>
     (\<forall>c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> 2. \<exists>A B. A \<subseteq> B \<and> B \<subseteq> \<omega> \<and> \<not> Finite(A) \<and> \<not> Finite(B - A) \<and>
        (\<exists>i\<in>2. \<forall>a. A \<subseteq> a \<and> a \<subseteq> B \<longrightarrow> c`a = i))"
  unfolding constant_on_intervals_def omega_sets [symmetric] ..

text \<open>The set \<open>D_x\<close>. \<open>elt(y,n)\<close> is the \<open>n\<close>th member of \<open>y\<close> in increasing order, counting from 0.\<close>

lemma meaning_of_D:
  "D(x) = {y \<in> infinite_subsets(\<omega>). \<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(y,n) \<le> x`n}"
  "elt(y,n) = (\<mu> m. m \<in> S^n (y))"
  unfolding D_def elt_def minimum_def by (rule refl)+

subsection \<open>Functions, sets and trees that are recursive in an oracle (Lemma 4.1)\<close>

text \<open>A \<open>k\<close>-ary function on \<open>\<omega>\<close> is a function from \<open>k \<rightarrow> \<omega>\<close> to \<open>\<omega>\<close>, where \<open>k \<rightarrow> \<omega>\<close> is the set of the \<open>k\<close>-tuples
  \<open>a = (a_0, \<dots>, a_(k-1))\<close>. The \<open>(k+1)\<close>-tuple \<open>(a_0, \<dots>, a_(k-1), n)\<close> is \<open>snoc(k,a,n)\<close>.\<close>

lemma meaning_of_snoc:
  assumes "a \<in> k \<rightarrow> \<omega>" "n \<in> \<omega>"
  shows "snoc(k,a,n) \<in> succ(k) \<rightarrow> \<omega>" "i \<in> k \<Longrightarrow> snoc(k,a,n)`i = a`i" "snoc(k,a,n)`k = n"
  by (rule snoc_type [OF assms], rule snoc_old [OF assms(1)], assumption, rule snoc_last [OF assms(1)])

text \<open>\<open>recursive_in(Y,k,f)\<close>: the \<open>k\<close>-ary function \<open>f\<close> is recursive in the set \<open>Y\<close> of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close>. So \<open>recursive_in({y},k,f)\<close> says
  that \<open>f\<close> is recursive in the oracle \<open>y\<close>, and \<open>recursive_in(0,k,f)\<close> says that \<open>f\<close> is recursive. The definition is Kleene's: \<open>f\<close>
  belongs to every set \<open>R\<close> that is closed in the sense of \<open>recursive_closed(Y,R)\<close>.\<close>

lemma meaning_of_recursive_in:
  "recursive_in(Y,k,f) \<longleftrightarrow> k \<in> \<omega> \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and> (\<forall>R. recursive_closed(Y,R) \<longrightarrow> f \<in> R)"
  unfolding recursive_in_def ..

text \<open>The conditions say, in this order, that \<open>R\<close> contains the zero functions, the successor function, the projections and the
  members of \<open>Y\<close>, and that it is closed under composition, \<open>f(a) = g(h_0(a), \<dots>, h_(m-1)(a))\<close>; under primitive recursion,
  \<open>f(a,0) = g(a)\<close> and \<open>f(a,n+1) = h(a,n,f(a,n))\<close>; and under minimization, where \<open>f(a)\<close> is the least \<open>n\<close> with \<open>g(a,n) = 0\<close>, and for
  every \<open>a\<close> there is such an \<open>n\<close>.\<close>

lemma meaning_of_recursive_closed:
  "recursive_closed(Y,R) \<longleftrightarrow>
     (\<forall>k\<in>\<omega>. (\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> R) \<and>
     (\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> R \<and>
     (\<forall>k\<in>\<omega>. \<forall>i\<in>k. (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> R) \<and>
     (\<forall>y\<in>Y. (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R) \<and>
     (\<forall>k\<in>\<omega>. \<forall>m\<in>\<omega>. \<forall>g h. g \<in> R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<longrightarrow>
        (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> R) \<and>
     (\<forall>k\<in>\<omega>. \<forall>g h f. g \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and>
           (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))) \<longrightarrow> f \<in> R) \<and>
     (\<forall>k\<in>\<omega>. \<forall>g f. g \<in> R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)) \<longrightarrow> f \<in> R)"
  unfolding recursive_closed_def ..

text \<open>A set of natural numbers is recursive in \<open>Y\<close> if its characteristic function is.\<close>

lemma meaning_of_recursive_set:
  "recursive_set(Y,A) \<longleftrightarrow> A \<subseteq> \<omega> \<and> recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. if a`0 \<in> A then 1 else 0)"
  unfolding recursive_set_def ..

text \<open>Cantor's pairing function, \<open>cantor(x,y) = (0 + 1 + \<dots> + (x + y)) + x\<close>, and the code of a finite sequence \<open>s\<close> of natural
  numbers. The empty sequence has code 0, and \<open>(s_0, \<dots>, s_k)\<close> has code \<open>cantor(c,s_k) + 1\<close>, where \<open>c\<close> is the code of
  \<open>(s_0, \<dots>, s_(k-1))\<close>.\<close>

lemma meaning_of_tri: "tri(0) = 0" "n \<in> \<omega> \<Longrightarrow> tri(succ(n)) = tri(n) #+ succ(n)"
  by (rule tri_0, rule tri_succ)

lemma meaning_of_cantor: "cantor(x,y) = tri(x #+ y) #+ x"
  unfolding cantor_def ..

lemma meaning_of_seq_code:
  "seq_code(0) = 0"
  "k \<in> \<omega> \<Longrightarrow> s \<in> succ(k) \<rightarrow> \<omega> \<Longrightarrow> seq_code(s) = succ(cantor(seq_code(\<lambda>i\<in>k. s`i), s`k))"
proof -
  show "seq_code(0) = 0" using seq_code [of 0 0] by simp
  assume k: "k \<in> \<omega>" and s: "s \<in> succ(k) \<rightarrow> \<omega>"
  have "seg(s,k) \<in> k \<rightarrow> \<omega>" using s by (rule seg_type) blast
  then have "seq_code(seg(s,k)) = bar(seg(s,k),k)" by (rule seq_code)
  also have "\<dots> = bar(s,k)" using k by (rule bar_cong) (rule seg_apply)
  finally have "seq_code(\<lambda>i\<in>k. s`i) = bar(s,k)" unfolding seg_def .
  then show "seq_code(s) = succ(cantor(seq_code(\<lambda>i\<in>k. s`i), s`k))" unfolding seq_code [OF s] bar_succ [OF k] by simp
qed

text \<open>A tree on \<open>\<omega>\<close> is a set of finite sequences of natural numbers that contains the empty sequence and is closed under
  initial segments. It is ill-founded if the relation "\<open>t\<close> is a proper extension of \<open>s\<close>" is not well-founded on it. The file
  Tests.thy proves that this holds if and only if the tree has an infinite branch.\<close>

lemma meaning_of_tree_on_omega:
  "tree_on_omega(T) \<longleftrightarrow> T \<subseteq> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>) \<and> 0 \<in> T \<and> (\<forall>s\<in>T. \<forall>m\<in>domain(s). (\<lambda>i\<in>m. s`i) \<in> T)"
  unfolding tree_on_omega_def ..

lemma meaning_of_ill_founded:
  "ill_founded(T) \<longleftrightarrow> \<not> wf({z \<in> T \<times> T. snd(z) \<subseteq> fst(z) \<and> snd(z) \<noteq> fst(z)})"
  unfolding ill_founded_def ..

text \<open>The tree \<open>T\<close> is \<open>y\<close>-recursive.\<close>

lemma meaning_of_recursive_tree:
  "recursive_tree(y,T) \<longleftrightarrow> tree_on_omega(T) \<and> recursive_set({y}, {seq_code(s). s \<in> T})"
  unfolding recursive_tree_def ..

text \<open>The paper's \<open>y_n\<close>, which codes the tail \<open>(d_n, d_(n+1), \<dots>)\<close> of a sequence of functions: \<open>y_n(\<langle>i,j\<rangle>) = d_(n+i)(j)\<close>. Here \<open>p\<close> is the
  fixed bijection \<open>(i,j) \<mapsto> \<langle>i,j\<rangle>\<close> from \<open>\<omega> \<times> \<omega>\<close> onto \<open>\<omega>\<close>.\<close>

lemma meaning_of_tail_code:
  assumes "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" "d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
  shows "tail_code(p,d,n) \<in> \<omega> \<rightarrow> \<omega>" "i \<in> \<omega> \<Longrightarrow> j \<in> \<omega> \<Longrightarrow> tail_code(p,d,n)`(p`\<langle>i,j\<rangle>) = d`(n #+ i)`j"
  by (rule tail_code_type [OF assms], rule tail_code [OF assms(1)])

subsection \<open>Ordinal definability (Section 4)\<close>

text \<open>\<open>OD(ps,y)\<close>: \<open>y\<close> is definable from the parameters in the finite list \<open>ps\<close> and finitely many ordinals.
  That is, there are an ordinal \<open>\<theta>\<close>, a formula \<open>\<phi>\<close> and a finite list \<open>e\<close> of ordinals below \<open>\<theta>\<close> such that the
  parameters are in \<open>V_\<theta>\<close> and \<open>y\<close> is the only \<open>z \<in> V_\<theta>\<close> for which \<open>\<phi>(z, ps, e)\<close> holds in \<open>V_\<theta>\<close>. So
  \<open>OD([],\<sqdot>)\<close> is OD, \<open>OD([p],\<sqdot>)\<close> is \<open>OD\<^sub>p\<close>, and \<open>OD([p,x],\<sqdot>)\<close> is \<open>OD\<^sub>p\<^sub>,\<^sub>x\<close>.\<close>

lemma meaning_of_OD:
  "OD(ps,y) \<longleftrightarrow> (\<exists>\<theta>. Ord(\<theta>) \<and> (\<exists>\<phi>\<in>formula. \<exists>e\<in>list(\<theta>).
     ps \<in> list(Vset(\<theta>)) \<and> y \<in> Vset(\<theta>) \<and> (\<forall>z\<in>Vset(\<theta>). sats(Vset(\<theta>), \<phi>, Cons(z, ps @ e)) \<longleftrightarrow> z = y)))"
  unfolding OD_def Codes_def code_defines_def by simp

text \<open>\<open>HOD(ps,x)\<close>: \<open>x\<close> and all members of its transitive closure are in \<open>OD(ps)\<close>. So \<open>HOD([],\<sqdot>)\<close> is HOD and
  \<open>HOD([q],\<sqdot>)\<close> is \<open>HOD\<^sub>q\<close>.\<close>

lemma meaning_of_HOD:
  "HOD(ps,x) \<longleftrightarrow> (\<forall>y\<in>eclose({x}). OD(ps,y))"
  unfolding HOD_def ..

subsection \<open>Ranks and the set X (Section 5)\<close>

lemma meaning_of_unbounded_in:
  "unbounded_in(\<kappa>,A) \<longleftrightarrow> A \<subseteq> \<kappa> \<and> (\<forall>j\<in>\<kappa>. \<exists>i\<in>A. j \<le> i)"
  unfolding unbounded_in_def ..

text \<open>The relation \<open>g <\<^sub>A f\<close> on functions from \<open>\<kappa>\<close> to \<open>\<theta>\<close>\<close>

lemma meaning_of_less_mod:
  "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A) \<longleftrightarrow>
     g \<in> \<kappa> \<rightarrow> \<theta> \<and> f \<in> \<kappa> \<rightarrow> \<theta> \<and> (\<exists>j\<in>\<kappa>. \<forall>i\<in>A. j \<le> i \<longrightarrow> g`i < f`i)"
  unfolding less_mod_def by simp

text \<open>The rank \<open>r\<^sub>A(f)\<close> is \<open>rank_on(\<kappa>,\<theta>,A,f)\<close>: the least ordinal greater than the ranks of all \<open>g <\<^sub>A f\<close>.
  (\<open>Statement_Lemma_5_1\<close> says that \<open><\<^sub>A\<close> is well-founded.)\<close>

lemma meaning_of_rank_on:
  assumes "wf(less_mod(\<kappa>,\<theta>,A))"
  shows "rank_on(\<kappa>,\<theta>,A,f) = (\<Union>g \<in> {g \<in> \<kappa> \<rightarrow> \<theta>. \<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)}. succ(rank_on(\<kappa>,\<theta>,A,g)))"
proof -
  have "less_mod(\<kappa>,\<theta>,A)-``{f} = {g \<in> \<kappa> \<rightarrow> \<theta>. \<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)}" unfolding less_mod_def by blast
  then show ?thesis using rk_eq [OF assms, of f] unfolding rank_on_def by simp
qed

text \<open>The set \<open>E\<^sub>f\<close>\<close>

lemma meaning_of_full_rank_sets:
  "full_rank_sets(\<kappa>,\<theta>,f) = {A \<in> Pow(\<kappa>). unbounded_in(\<kappa>,A) \<and> rank_on(\<kappa>,\<theta>,A,f) = rank_on(\<kappa>,\<theta>,\<kappa>,f)}"
  unfolding full_rank_sets_def ..

text \<open>The paper's \<open>X = V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>1\<^sub>)\<close>. The paper's \<open>Z\<close> is \<open>VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)\<close>.\<close>

lemma meaning_of_VV:
  "VV(\<gamma>) = Vset(succ(\<gamma> ++ \<omega>\<^sub>1))"
  unfolding VV_def ..

text \<open>The function that drops the first term of a sequence (Lemma 5.5)\<close>

lemma meaning_of_sh:
  "sh(y) = (\<lambda>n\<in>\<omega>. y`succ(n))"
  unfolding sh_def ..

subsection \<open>Generic extensions of HOD (Corollary 5.4)\<close>

text \<open>\<open>leq\<close> is a reflexive and transitive relation on \<open>P\<close>, and \<open>top\<close> is a largest element. Stronger
  conditions are smaller.\<close>

lemma meaning_of_forcing_notion:
  "forcing_notion(P,leq,top) \<longleftrightarrow>
     leq \<subseteq> P \<times> P \<and> top \<in> P \<and>
     (\<forall>p\<in>P. \<langle>p,p\<rangle> \<in> leq \<and> \<langle>p,top\<rangle> \<in> leq) \<and>
     (\<forall>p\<in>P. \<forall>r\<in>P. \<forall>s\<in>P. \<langle>p,r\<rangle> \<in> leq \<and> \<langle>r,s\<rangle> \<in> leq \<longrightarrow> \<langle>p,s\<rangle> \<in> leq)"
  unfolding forcing_notion_def ..

text \<open>\<open>G\<close> is a filter on \<open>P\<close> that meets every dense subset of \<open>P\<close> that is in HOD.\<close>

lemma meaning_of_generic:
  "generic_over_HOD(P,leq,G) \<longleftrightarrow>
     G \<subseteq> P \<and> G \<noteq> 0 \<and>
     (\<forall>p\<in>G. \<forall>r\<in>P. \<langle>p,r\<rangle> \<in> leq \<longrightarrow> r \<in> G) \<and>
     (\<forall>p\<in>G. \<forall>r\<in>G. \<exists>s\<in>G. \<langle>s,p\<rangle> \<in> leq \<and> \<langle>s,r\<rangle> \<in> leq) \<and>
     (\<forall>D. HOD([],D) \<and> D \<subseteq> P \<and> (\<forall>p\<in>P. \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> leq) \<longrightarrow> D \<inter> G \<noteq> 0)"
  unfolding generic_over_HOD_def filter_on_def dense_in_def by (simp only: conj_right)

text \<open>A \<open>P\<close>-name is a set of pairs of a \<open>P\<close>-name and a condition, and \<open>val(G,\<tau>)\<close> is the value of \<open>\<tau>\<close> at
  \<open>G\<close>.\<close>

lemma meaning_of_P_name:
  "P_name(P,\<tau>) \<longleftrightarrow> (\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>))"
proof
  assume "P_name(P,\<tau>)"
  then show "\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)" by (intro ballI) (rule P_name_mem)
next
  assume "\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)"
  then show "P_name(P,\<tau>)" by (intro P_name_I) (rule bspec)
qed

lemma meaning_of_val:
  "x \<in> val(G,\<tau>) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> p \<in> G \<and> x = val(G,\<sigma>))"
  by (rule val_mem)

subsection \<open>Small violations of choice (Section 6)\<close>

lemma meaning_of_SVC:
  "SVC(T) \<longleftrightarrow> (\<forall>a. a \<noteq> 0 \<longrightarrow> (\<exists>\<eta> f. Ord(\<eta>) \<and> f \<in> surj(\<eta> \<times> T, a)))"
  unfolding SVC_def ..

subsection \<open>Inner models (Section 6)\<close>

text \<open>A class is given by a property \<open>N\<close> of sets, and \<open>N(x)\<close> says that \<open>x\<close> belongs to the class.

  \<open>inner_model(N)\<close> says that \<open>N\<close> is transitive, that every set of members of \<open>N\<close> is included in a member of \<open>N\<close>, and
  that \<open>N\<close> is closed under the ten Goedel operations. By Theorem 13.9 of Jech's "Set Theory" this is equivalent to
  the paper's condition: \<open>N\<close> is transitive, contains all the ordinals and satisfies ZF. The file Tests.thy proves
  that a class with these three properties does contain all the ordinals and satisfy the axioms of ZF.\<close>

lemma meaning_of_inner_model:
  "inner_model(N) \<longleftrightarrow>
     (\<forall>x. N(x) \<longrightarrow> (\<forall>y\<in>x. N(y))) \<and>
     (\<forall>A. (\<forall>x\<in>A. N(x)) \<longrightarrow> (\<exists>Y. N(Y) \<and> A \<subseteq> Y)) \<and>
     (\<forall>x y. N(x) \<and> N(y) \<longrightarrow>
        N({x,y}) \<and> N(x \<times> y) \<and> N({z \<in> x \<times> y. \<exists>u v. z = \<langle>u,v\<rangle> \<and> u \<in> v}) \<and> N(x - y) \<and> N(x \<inter> y) \<and>
        N(\<Union>(x)) \<and> N(domain(x)) \<and> N(converse(x)) \<and> N(swap_last(x)) \<and> N(rotate(x)))"
  unfolding inner_model_def transitive_class_def almost_universal_def Goedel_closed_def eps_on_def ..

text \<open>The last two operations permute the entries of the triples in a set. The triple \<open>(u,v,w)\<close> is \<open>\<langle>\<langle>u,v\<rangle>,w\<rangle>\<close>.\<close>

lemma meaning_of_swap_last:
  "z \<in> swap_last(A) \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> A \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)"
  unfolding swap_last_def by (auto simp: Replace_iff)

lemma meaning_of_rotate:
  "z \<in> rotate(A) \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> A \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)"
  unfolding rotate_def by (auto simp: Replace_iff)

text \<open>The axiom of choice in \<open>M\<close>, as the well-ordering theorem; WOC in \<open>N\<close>; and SVC in \<open>N\<close> with witness \<open>T\<close>. These are
  the statements about V with the quantifiers restricted to the class. The notions that occur in them (ordinal,
  value of a function, surjection, well-order) have the same meaning in an inner model as in V.\<close>

lemma meaning_of_AC_in:
  "AC_in(M) \<longleftrightarrow> (\<forall>A. M(A) \<longrightarrow> (\<exists>r. M(r) \<and> well_ord(A,r)))"
  unfolding AC_in_def ..

lemma meaning_of_WOC_in:
  "WOC_in(N) \<longleftrightarrow> (\<forall>\<eta> A. Ord(\<eta>) \<and> N(A) \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0) \<longrightarrow> (\<exists>g. N(g) \<and> (\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>)))"
  unfolding WOC_in_def ..

lemma meaning_of_SVC_in:
  "SVC_in(N,T) \<longleftrightarrow> (\<forall>a. N(a) \<and> a \<noteq> 0 \<longrightarrow> (\<exists>\<eta> f. Ord(\<eta>) \<and> N(f) \<and> f \<in> surj(\<eta> \<times> T, a)))"
  unfolding SVC_in_def ..

text \<open>The class \<open>M(X)\<close>, as in the paper: the union of \<open>L(M\<^sub>\<alpha> \<union> {X})\<close> over all ordinals \<open>\<alpha>\<close>, where \<open>M\<^sub>\<alpha>\<close> is the set of
  members of \<open>M\<close> that are in \<open>V_\<alpha>\<close>. The levels of \<open>L(B)\<close> start with the transitive closure of \<open>{B}\<close>. \<open>DPow(A)\<close> is the
  set of all subsets of \<open>A\<close> that are definable over \<open>A\<close> from parameters in \<open>A\<close>.\<close>

lemma meaning_of_Seg:
  "Seg(M,\<alpha>) = {x \<in> Vset(\<alpha>). M(x)}"
  unfolding Seg_def ..

lemma meaning_of_Lev:
  "Lev(B,0) = eclose({B})"
  "Lev(B,succ(\<beta>)) = DPow(Lev(B,\<beta>))"
  "Limit(\<beta>) \<Longrightarrow> Lev(B,\<beta>) = (\<Union>\<alpha>\<in>\<beta>. Lev(B,\<alpha>))"
  by (rule Lev_0, rule Lev_succ, rule Lev_Limit)

lemma meaning_of_L_from:
  "L_from(B,x) \<longleftrightarrow> (\<exists>\<beta>. Ord(\<beta>) \<and> x \<in> Lev(B,\<beta>))"
  unfolding L_from_def ..

lemma meaning_of_Adjoin:
  "Adjoin(M,X,x) \<longleftrightarrow> (\<exists>\<alpha>. Ord(\<alpha>) \<and> L_from(Seg(M,\<alpha>) \<union> {X}, x))"
  unfolding Adjoin_def ..

subsection \<open>The model V in Theorem D and in the last part of Theorem C\<close>

text \<open>These results speak about filters that are generic over V, and such a filter is usually not in V. So here V is an
  arbitrary inner model of a larger universe, for instance of a forcing extension of V, and Isabelle's sets are the sets of
  the larger universe. What the paper says about V is said here about the sets \<open>x\<close> with \<open>V(x)\<close>.

  \<open>Seg(V,\<theta>)\<close>, defined above, is \<open>V_\<theta>\<close> in the sense of V. \<open>OD_in(V,\<sqdot>)\<close> and \<open>HOD_in(V,\<sqdot>)\<close> are OD and HOD in the sense of V.
  If V is the whole universe, they agree with \<open>Vset(\<theta>)\<close>, \<open>OD([],\<sqdot>)\<close> and \<open>HOD([],\<sqdot>)\<close>. This is proved in the file Tests.thy.\<close>

lemma meaning_of_OD_in:
  "OD_in(V,y) \<longleftrightarrow> (\<exists>\<theta>. Ord(\<theta>) \<and> (\<exists>\<phi>\<in>formula. \<exists>e\<in>list(\<theta>).
     y \<in> Seg(V,\<theta>) \<and> (\<forall>z\<in>Seg(V,\<theta>). sats(Seg(V,\<theta>), \<phi>, Cons(z,e)) \<longleftrightarrow> z = y)))"
  unfolding OD_in_def ..

lemma meaning_of_HOD_in:
  "HOD_in(V,x) \<longleftrightarrow> (\<forall>y\<in>eclose({x}). OD_in(V,y))"
  unfolding HOD_in_def ..

subsection \<open>Generic extensions of an inner model (Section 7)\<close>

text \<open>\<open>G\<close> is a filter on \<open>P\<close> that meets every dense subset of \<open>P\<close> that is in \<open>M\<close>.\<close>

lemma meaning_of_generic_over:
  "generic_over(M,P,leq,G) \<longleftrightarrow>
     G \<subseteq> P \<and> G \<noteq> 0 \<and>
     (\<forall>p\<in>G. \<forall>r\<in>P. \<langle>p,r\<rangle> \<in> leq \<longrightarrow> r \<in> G) \<and>
     (\<forall>p\<in>G. \<forall>r\<in>G. \<exists>s\<in>G. \<langle>s,p\<rangle> \<in> leq \<and> \<langle>s,r\<rangle> \<in> leq) \<and>
     (\<forall>D. M(D) \<and> D \<subseteq> P \<and> (\<forall>p\<in>P. \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> leq) \<longrightarrow> D \<inter> G \<noteq> 0)"
  unfolding generic_over_def filter_on_def dense_in_def by (simp only: conj_right)

text \<open>\<open>M[G]\<close>: the class of the values at \<open>G\<close> of the \<open>P\<close>-names in \<open>M\<close>\<close>

lemma meaning_of_Extension:
  "Extension(M,P,G,x) \<longleftrightarrow> (\<exists>\<tau>. M(\<tau>) \<and> P_name(P,\<tau>) \<and> x = val(G,\<tau>))"
  unfolding Extension_def ..

subsection \<open>Symmetric systems (Section 7)\<close>

lemma meaning_of_automorphism:
  "automorphism(P,leq,top,a) \<longleftrightarrow>
     a \<in> bij(P,P) \<and> a`top = top \<and> (\<forall>p\<in>P. \<forall>q\<in>P. \<langle>p,q\<rangle> \<in> leq \<longleftrightarrow> \<langle>a`p,a`q\<rangle> \<in> leq)"
  unfolding automorphism_def ..

text \<open>\<open>K\<close> is a group of automorphisms. \<open>a O b\<close> is the composition: first \<open>b\<close>, then \<open>a\<close>.\<close>

lemma meaning_of_automorphism_group:
  "automorphism_group(P,leq,top,K) \<longleftrightarrow>
     (\<forall>a\<in>K. automorphism(P,leq,top,a)) \<and> id(P) \<in> K \<and>
     (\<forall>a\<in>K. \<forall>b\<in>K. a O b \<in> K) \<and> (\<forall>a\<in>K. converse(a) \<in> K)"
  unfolding automorphism_group_def ..

text \<open>The action of \<open>a\<close> on names: \<open>a(\<tau>) = {\<langle>a(\<sigma>),a(p)\<rangle> : \<langle>\<sigma>,p\<rangle> \<in> \<tau>}\<close>\<close>

lemma meaning_of_act:
  assumes "P_name(P,\<tau>)"
  shows "z \<in> act(a,\<tau>) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> z = \<langle>act(a,\<sigma>), a`p\<rangle>)"
proof
  assume "z \<in> act(a,\<tau>)"
  from act_pair_D [OF assms this] show "\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> z = \<langle>act(a,\<sigma>), a`p\<rangle>" by blast
next
  assume "\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> z = \<langle>act(a,\<sigma>), a`p\<rangle>"
  then obtain \<sigma> p where "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "z = \<langle>act(a,\<sigma>), a`p\<rangle>" by blast
  then show "z \<in> act(a,\<tau>)" using act_pair_I by simp
qed

lemma meaning_of_stabilizer:
  "stabilizer(Gr,\<tau>) = {a \<in> Gr. act(a,\<tau>) = \<tau>}"
  unfolding stabilizer_def ..

text \<open>\<open>Fl\<close> is a normal filter of subgroups of \<open>Gr\<close> in the sense of \<open>M\<close>: only subgroups in \<open>M\<close> are considered. Normal means
  that \<open>a K a\<^sup>-\<^sup>1 \<in> Fl\<close> for \<open>K \<in> Fl\<close> and \<open>a \<in> Gr\<close>.\<close>

lemma meaning_of_normal_filter_in:
  "normal_filter_in(M,P,leq,top,Gr,Fl) \<longleftrightarrow>
     Gr \<in> Fl \<and>
     (\<forall>K\<in>Fl. K \<subseteq> Gr \<and> automorphism_group(P,leq,top,K)) \<and>
     (\<forall>K\<in>Fl. \<forall>L. M(L) \<and> K \<subseteq> L \<and> L \<subseteq> Gr \<and> automorphism_group(P,leq,top,L) \<longrightarrow> L \<in> Fl) \<and>
     (\<forall>K\<in>Fl. \<forall>L\<in>Fl. K \<inter> L \<in> Fl) \<and>
     (\<forall>K\<in>Fl. \<forall>a\<in>Gr. {a O (k O converse(a)). k \<in> K} \<in> Fl)"
  unfolding normal_filter_in_def ..

text \<open>A symmetric system \<open>(P,Gr,Fl)\<close> in \<open>M\<close>\<close>

lemma meaning_of_symmetric_system_in:
  "symmetric_system_in(M,P,leq,top,Gr,Fl) \<longleftrightarrow>
     M(P) \<and> M(leq) \<and> M(Gr) \<and> M(Fl) \<and> forcing_notion(P,leq,top) \<and>
     automorphism_group(P,leq,top,Gr) \<and> normal_filter_in(M,P,leq,top,Gr,Fl)"
  unfolding symmetric_system_in_def ..

text \<open>A name is hereditarily symmetric if its stabilizer is in the filter and all its subnames are hereditarily symmetric.\<close>

lemma meaning_of_HS_name:
  "HS_name(P,Gr,Fl,\<tau>) \<longleftrightarrow>
     stabilizer(Gr,\<tau>) \<in> Fl \<and> (\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> HS_name(P,Gr,Fl,\<sigma>))"
  by (rule HS_name_iff)

text \<open>The symmetric extension of \<open>M\<close> by \<open>G\<close>: the class of the values at \<open>G\<close> of the hereditarily symmetric names in \<open>M\<close>\<close>

lemma meaning_of_Symmetric_extension:
  "Symmetric_extension(M,P,Gr,Fl,G,x) \<longleftrightarrow> (\<exists>\<tau>. M(\<tau>) \<and> HS_name(P,Gr,Fl,\<tau>) \<and> x = val(G,\<tau>))"
  unfolding Symmetric_extension_def ..

subsection \<open>Boolean algebras (Theorem D)\<close>

text \<open>A Boolean algebra is given by its set of elements \<open>C\<close> and its order \<open>leq\<close>, with least element \<open>bot\<close> and greatest
  element \<open>top\<close>. It is a distributive lattice with complements.\<close>

lemma meaning_of_is_partial_order:
  "is_partial_order(C,leq) \<longleftrightarrow>
     leq \<subseteq> C \<times> C \<and> (\<forall>x\<in>C. \<langle>x,x\<rangle> \<in> leq) \<and>
     (\<forall>x\<in>C. \<forall>y\<in>C. \<langle>x,y\<rangle> \<in> leq \<and> \<langle>y,x\<rangle> \<in> leq \<longrightarrow> x = y) \<and>
     (\<forall>x\<in>C. \<forall>y\<in>C. \<forall>z\<in>C. \<langle>x,y\<rangle> \<in> leq \<and> \<langle>y,z\<rangle> \<in> leq \<longrightarrow> \<langle>x,z\<rangle> \<in> leq)"
  unfolding is_partial_order_def ..

text \<open>\<open>x\<close> is the least upper bound of \<open>A\<close>, or the greatest lower bound.\<close>

lemma meaning_of_is_sup:
  "is_sup(C,leq,A,x) \<longleftrightarrow>
     x \<in> C \<and> (\<forall>a\<in>A. \<langle>a,x\<rangle> \<in> leq) \<and> (\<forall>y\<in>C. (\<forall>a\<in>A. \<langle>a,y\<rangle> \<in> leq) \<longrightarrow> \<langle>x,y\<rangle> \<in> leq)"
  unfolding is_sup_def ..

lemma meaning_of_is_inf:
  "is_inf(C,leq,A,x) \<longleftrightarrow>
     x \<in> C \<and> (\<forall>a\<in>A. \<langle>x,a\<rangle> \<in> leq) \<and> (\<forall>y\<in>C. (\<forall>a\<in>A. \<langle>y,a\<rangle> \<in> leq) \<longrightarrow> \<langle>y,x\<rangle> \<in> leq)"
  unfolding is_inf_def ..

lemma meaning_of_complement_of:
  "complement_of(C,leq,bot,top,x,y) \<longleftrightarrow>
     y \<in> C \<and> is_inf(C,leq,{x,y},bot) \<and> is_sup(C,leq,{x,y},top)"
  unfolding complement_of_def ..

text \<open>The clause with \<open>s\<close>, \<open>t\<close>, \<open>u\<close> and \<open>v\<close> is the distributive law \<open>x \<and> (y \<or> z) = (x \<and> y) \<or> (x \<and> z)\<close>.\<close>

lemma meaning_of_Boolean_algebra:
  "Boolean_algebra(C,leq,bot,top) \<longleftrightarrow>
     is_partial_order(C,leq) \<and> bot \<in> C \<and> top \<in> C \<and> bot \<noteq> top \<and>
     (\<forall>x\<in>C. \<langle>bot,x\<rangle> \<in> leq \<and> \<langle>x,top\<rangle> \<in> leq) \<and>
     (\<forall>x\<in>C. \<forall>y\<in>C. (\<exists>z. is_sup(C,leq,{x,y},z)) \<and> (\<exists>z. is_inf(C,leq,{x,y},z))) \<and>
     (\<forall>x\<in>C. \<forall>y\<in>C. \<forall>z\<in>C. \<forall>s t u v.
        is_sup(C,leq,{y,z},s) \<and> is_inf(C,leq,{x,s},t) \<and> is_inf(C,leq,{x,y},u) \<and> is_inf(C,leq,{x,z},v) \<longrightarrow>
        is_sup(C,leq,{u,v},t)) \<and>
     (\<forall>x\<in>C. \<exists>y. complement_of(C,leq,bot,top,x,y))"
  unfolding Boolean_algebra_def ..

text \<open>Complete in \<open>M\<close>: every subset of \<open>C\<close> that is in \<open>M\<close> has a least upper bound. At most countable in \<open>M\<close>: some function in
  \<open>M\<close> maps the set one-to-one into \<open>\<omega>\<close>. Countably generated in \<open>M\<close>: there is a set \<open>E \<subseteq> C\<close> that is at most countable in \<open>M\<close>,
  and \<open>C\<close> is the only subset of \<open>C\<close> in \<open>M\<close> that includes \<open>E\<close> and is closed under complements and under least upper bounds
  of its subsets in \<open>M\<close>.\<close>

lemma meaning_of_complete_in:
  "complete_in(M,C,leq) \<longleftrightarrow> (\<forall>A. M(A) \<and> A \<subseteq> C \<longrightarrow> (\<exists>x. is_sup(C,leq,A,x)))"
  unfolding complete_in_def ..

lemma meaning_of_countable_in:
  "countable_in(M,A) \<longleftrightarrow> (\<exists>f. M(f) \<and> f \<in> inj(A,\<omega>))"
  unfolding countable_in_def ..

lemma meaning_of_countably_generated_in:
  "countably_generated_in(M,C,leq,bot,top) \<longleftrightarrow>
     (\<exists>E. M(E) \<and> E \<subseteq> C \<and> countable_in(M,E) \<and>
        (\<forall>B. M(B) \<and> E \<subseteq> B \<and> B \<subseteq> C \<and>
             (\<forall>x\<in>B. \<forall>y. complement_of(C,leq,bot,top,x,y) \<longrightarrow> y \<in> B) \<and>
             (\<forall>A x. M(A) \<and> A \<subseteq> B \<and> is_sup(C,leq,A,x) \<longrightarrow> x \<in> B) \<longrightarrow> B = C))"
  unfolding countably_generated_in_def ..

subsection \<open>Finite conditions (Section 7)\<close>

text \<open>The paper's forcing notion \<open>P\<^sub>X\<close>: the finite partial functions from \<open>\<omega>\<close> to \<open>X\<close>, ordered by extension. \<open>Fin(A)\<close> is the set of
  all finite subsets of \<open>A\<close>. The largest condition is the empty function.\<close>

lemma meaning_of_Fn:
  "Fn(X) = {p \<in> Fin(\<omega> \<times> X). function(p)}"
  unfolding Fn_def ..

lemma meaning_of_Fn_order:
  "\<langle>q,p\<rangle> \<in> Fn_order(X) \<longleftrightarrow> q \<in> Fn(X) \<and> p \<in> Fn(X) \<and> p \<subseteq> q"
  by (rule Fn_order_iff)

text \<open>What Theorem D says about \<open>X\<close>, a generic filter \<open>G\<close> over \<open>N = H(X)\<close> and the filter \<open>I\<close>. Here \<open>H\<close> is a class, \<open>(P,Gr,Fl)\<close>
  is the symmetric system and \<open>\<tau>\<close> is the name. In the paper's notation: \<open>I \<in> N[G]\<close> is generic over \<open>H\<close>, \<open>H[I] = N[G]\<close>,
  \<open>H[I]\<^sub>S = N\<close> and \<open>\<tau>\<^sup>I = X\<close>.\<close>

lemma meaning_of_witnesses:
  "witnesses(H,P,leq,Gr,Fl,\<tau>,X,G,I) \<longleftrightarrow>
     Extension(Adjoin(H,X),Fn(X),G,I) \<and> generic_over(H,P,leq,I) \<and>
     (\<forall>x. Extension(H,P,I,x) \<longleftrightarrow> Extension(Adjoin(H,X),Fn(X),G,x)) \<and>
     (\<forall>x. Symmetric_extension(H,P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(H,X,x)) \<and>
     val(I,\<tau>) = X"
  unfolding witnesses_def ..

subsection \<open>Names with finite supports (Lemma 7.1)\<close>

text \<open>The group \<open>\<Pi>\<close> of the permutations of \<open>\<omega>\<close> that move only finitely many points\<close>

lemma meaning_of_Perms:
  "Perms = {f \<in> bij(\<omega>,\<omega>). \<exists>n\<in>\<omega>. \<forall>k\<in>\<omega>. n \<le> k \<longrightarrow> f`k = k}"
  unfolding Perms_def ..

text \<open>The action on conditions, \<open>(f p)(f i) = p(i)\<close>, and the resulting automorphism of \<open>P\<^sub>X\<close>\<close>

lemma meaning_of_shift:
  assumes "p \<in> Fn(X)"
  shows "\<langle>j,x\<rangle> \<in> shift(f,p) \<longleftrightarrow> (\<exists>i. \<langle>i,x\<rangle> \<in> p \<and> j = f`i)"
  by (rule shift_iff [OF FnD(1) [OF assms]])

lemma meaning_of_Fn_auto:
  "Fn_auto(X,f) = (\<lambda>p\<in>Fn(X). shift(f,p))"
  unfolding Fn_auto_def ..

text \<open>The set \<open>s\<close> supports the \<open>P\<^sub>X\<close>-name \<open>\<rho>\<close>.\<close>

lemma meaning_of_supports:
  "supports(X,s,\<rho>) \<longleftrightarrow> (\<forall>f\<in>Perms. (\<forall>i\<in>s. f`i = i) \<longrightarrow> act(Fn_auto(X,f),\<rho>) = \<rho>)"
  unfolding supports_def ..

lemma meaning_of_hereditarily_supported:
  "hereditarily_supported(X,\<rho>) \<longleftrightarrow>
     (\<exists>s\<in>Fin(\<omega>). supports(X,s,\<rho>)) \<and>
     (\<forall>z\<in>\<rho>. \<exists>\<nu> r. z = \<langle>\<nu>,r\<rangle> \<and> r \<in> Fn(X) \<and> hereditarily_supported(X,\<nu>))"
  by (rule hereditarily_supported_iff)

text \<open>The name rank, and the canonical name \<open>check(top,x)\<close> of the set \<open>x\<close>\<close>

lemma meaning_of_name_rank:
  "name_rank(\<rho>) = (\<Union>z\<in>\<rho>. succ(name_rank(fst(z))))"
  by (rule name_rank_eq)

lemma meaning_of_check:
  "check(top,x) = {\<langle>check(top,y),top\<rangle>. y \<in> x}"
  by (rule check_eq)

text \<open>\<open>forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)\<close> is the set of all conditions that force \<open>\<tau> = \<sigma>\<close>, by the usual recursion on names. The file
  Tests.thy proves that for a generic \<open>G\<close> the values of \<open>\<tau>\<close> and \<open>\<sigma>\<close> are equal if and only if some \<open>p \<in> G\<close> forces this.\<close>

lemma meaning_of_forces_equal:
  assumes "P_name(P,\<tau>)" "P_name(P,\<sigma>)"
  shows "p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>) \<longleftrightarrow> p \<in> P \<and>
     (\<forall>\<rho> s. \<langle>\<rho>,s\<rangle> \<in> \<tau> \<longrightarrow> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,s\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>\<pi> t. \<langle>\<pi>,t\<rangle> \<in> \<sigma> \<and> \<langle>r,t\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>))))) \<and>
     (\<forall>\<pi> t. \<langle>\<pi>,t\<rangle> \<in> \<sigma> \<longrightarrow> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,t\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>\<rho> s. \<langle>\<rho>,s\<rangle> \<in> \<tau> \<and> \<langle>r,s\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>)))))"
  by (rule forces_equal_iff [OF assms])

section \<open>Part 2. The results\<close>

text \<open>\<open>Statement_X\<close> is result X of the paper. Two differences from the wording of the paper occur
  throughout. A well-order \<open>R\<close> is a strict order here, where the paper uses the non-strict order \<open>\<preceq>\<close>. And a
  coloring that the paper gives for each infinite ordinal \<open>\<lambda>\<close> is given for every ordinal \<open>\<Lambda>\<close>. If \<open>\<Lambda>\<close> is
  finite, this says nothing.\<close>

subsection \<open>Section 1\<close>

theorem Statement_Theorem_A:
  assumes "WOC"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
  using assms by (rule Theorem_A)

text \<open>The main result of the abstract\<close>

theorem Statement_omega_arrow:
  assumes "WOC"
  shows "\<not> (\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>)"
  using main_theorem [OF assms] unfolding arrow_omega .

text \<open>Theorem B: the two negative relations; the single coloring that spells every finite word infinitely
  often on every forward orbit, with the color of a set depending only on its first \<open>\<omega>\<close> members; and the
  two-coloring in which every infinite set changes color after a finite deletion. "Infinitely many \<open>j\<close>" is
  expressed by: for every \<open>k\<close> there is such a \<open>j \<ge> k\<close>. The empty word is allowed.\<close>

theorem Statement_Theorem_B:
  assumes "WOC" "\<omega> \<le> \<alpha>" "\<alpha> \<le> \<beta>" "\<beta> \<le> \<Lambda>"
  shows "\<not> (\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>)" "\<not> (\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>)"
  using assms by (rule Theorem_B)+

theorem Statement_Theorem_B_coloring:
  assumes "WOC" "Ord(\<Lambda>)"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>b \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(b) \<longrightarrow> c`a = c`b)"
  using assms by (rule Theorem_B_coloring)

theorem Statement_Theorem_B_two_colors:
  assumes "WOC" "Ord(\<Lambda>)"
  shows "\<exists>p \<in> infinite_subsets(\<Lambda>) \<rightarrow> 2.
           \<forall>a \<in> infinite_subsets(\<Lambda>). \<exists>j\<in>\<omega>. p`(S^j (a)) \<noteq> p`a"
  using assms by (rule Theorem_B_parity)

subsection \<open>Section 3\<close>

text \<open>Lemma 3.1. The sequence chosen for \<open>\<zeta>\<close> is \<open>b`\<zeta>\<close>. The paper also asks that it start with 0, which is
  not needed here.\<close>

theorem Statement_Lemma_3_1:
  assumes "Ord(\<Lambda>)" "well_ord(F,R)" "unbounded_family(F)"
    and "\<forall>\<zeta>. \<zeta> \<le> \<Lambda> \<and> cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)"
  shows "\<exists>d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>c \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(c) \<longrightarrow> d`a = d`c)"
  using assms by (rule Lemma_3_1_general)

theorem Statement_Lemma_3_1_for_omega:
  assumes "well_ord(F,R)" "unbounded_family(F)"
  shows "\<not> (\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>)"
  using Lemma_3_1_coloring [OF assms] unfolding arrow_omega .

theorem Statement_Corollary_3_2:
  assumes "WOC" "Ord(\<Lambda>)" "3 \<le> k" "k \<le> \<omega>"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k. proper_coloring(\<Lambda>,c) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
  using assms by (rule Corollary_3_2)

text \<open>Sharpness. That Truss's model satisfies \<open>constant_on_intervals\<close> is quoted in the paper, not proved
  here.\<close>

theorem Statement_Sharpness:
  assumes "\<omega> \<le> \<alpha>" "\<alpha> \<le> \<Lambda>"
  shows "WOC \<Longrightarrow> colorable([\<Lambda>]\<^sup>\<alpha>, 3)" "constant_on_intervals \<Longrightarrow> \<not> colorable([\<Lambda>]\<^sup>\<alpha>, 2)"
  by (rule Sharpness [OF assms], assumption)+

text \<open>The other proof of the three-color bound: a three-coloring of the shift graph on \<open>D_x\<close> for each
  strictly increasing \<open>x\<close>, and a three-coloring at \<open>\<omega>\<close> from a well-orderable unbounded family alone.\<close>

theorem Statement_three_colors_on_D:
  assumes "x \<in> \<omega> \<rightarrow> \<omega>" "\<forall>m\<in>\<omega>. \<forall>n\<in>\<omega>. m < n \<longrightarrow> x`m < x`n"
  shows "\<exists>c \<in> D(x) \<rightarrow> 3. \<forall>y\<in>D(x). S(y) \<in> D(x) \<longrightarrow> c`y \<noteq> c`(S(y))"
proof -
  have x: "increasing(x)" using assms unfolding increasing_def by blast
  let ?c = "\<lambda>y\<in>D(x). tone(ends(x),y)"
  have "?c \<in> D(x) \<rightarrow> 3" by (rule lam_type) (rule tone_in)
  moreover have "?c`y \<noteq> ?c`(S(y))" if "y \<in> D(x)" "S(y) \<in> D(x)" for y
    using three_colors_on_D [OF x that(1)] that by simp
  ultimately show ?thesis by blast
qed

theorem Statement_three_colors_again:
  assumes "well_ord(F,R)" "unbounded_family(F)"
  shows "colorable([\<omega>]\<^sup>\<omega>, 3)"
  using assms by (rule three_colors_again)

text \<open>Shani's graph, on all subsets of \<open>\<omega>\<close>. The paper applies this in Shani's model. That the ground-model
  functions are a well-orderable unbounded family there is shown in the paper, not here.\<close>

theorem Statement_Shani_graph:
  assumes "well_ord(F,R)" "unbounded_family(F)"
  shows "\<exists>c \<in> Pow(\<omega>) \<rightarrow> 3. (\<forall>a \<in> Pow(\<omega>). a \<noteq> 0 \<longrightarrow> c`a \<noteq> c`(S(a))) \<and>
           (\<forall>a \<in> infinite_subsets(\<omega>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> 3. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
  using assms by (rule Shani_graph)

subsection \<open>Section 4\<close>

text \<open>Lemma 4.1. The paper fixes a recursive bijection from \<open>\<omega> \<times> \<omega>\<close> onto \<open>\<omega>\<close>. Here \<open>p\<close> is any such bijection. "Has a branch
  \<open>b \<le>\<^sup>* d_n\<close>" is written out: some function \<open>b\<close> from \<open>\<omega>\<close> to \<open>\<omega>\<close> has all its finite initial segments in \<open>T\<close>, and \<open>b \<le>\<^sup>* d_n\<close>.\<close>

theorem Statement_Lemma_4_1:
  assumes "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. p`\<langle>a`0,a`1\<rangle>)"
  shows "\<not> (\<exists>d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>T.
           recursive_tree(tail_code(p,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
           (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n))"
  using assms by (rule Lemma_4_1)

theorem Statement_Proposition_4_2:
  assumes "OD([p],X)" "x \<in> X"
    and "\<forall>A. A \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>) \<and> A \<noteq> 0 \<and> OD([p],A) \<longrightarrow> (\<exists>z\<in>A. OD([p,x],z))"
  shows "unbounded_family({f \<in> \<omega> \<rightarrow> \<omega>. OD([p,x],f)})"
proof -
  have "\<forall>A\<in>OD_family(p,X). \<exists>z\<in>A. OD([p,x],z)" using assms(3) unfolding OD_family_def by blast
  with assms(1,2) show ?thesis unfolding OD_reals_def [symmetric] by (rule Proposition_4_2)
qed

theorem Statement_Corollary_4_3:
  assumes "WOC" "X \<noteq> 0" "OD([],X)"
    and "\<forall>W r. W \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>q\<in>X. \<forall>z\<in>W. OD([q],z))"
  shows "\<exists>q\<in>X. unbounded_family({f \<in> \<omega> \<rightarrow> \<omega>. OD([q],f)})"
  using Corollary_4_3 [OF assms(1,3)] assms(4) unfolding OD_reals_def by blast

subsection \<open>Section 5\<close>

text \<open>Lemma 5.1, for \<open>\<mu> = \<omega>\<^sub>1\<close>. The first statement says that \<open><\<^sub>A\<close> is well-founded, so that the rank is
  defined. The third is the last sentence of the lemma: if \<open>A\<close> and \<open>B\<close> agree above some \<open>j\<close>, they give the
  same ranks. The minimum of two ordinals is their intersection.\<close>

theorem Statement_Lemma_5_1:
  assumes "DC" "Ord(\<theta>)" "\<theta> \<noteq> 0"
    and A: "unbounded_in(\<omega>\<^sub>1,A)" and B: "unbounded_in(\<omega>\<^sub>1,B)"
  shows "wf(less_mod(\<omega>\<^sub>1,\<theta>,A))"
    and "A \<inter> B = 0 \<Longrightarrow> f \<in> \<omega>\<^sub>1 \<rightarrow> \<theta> \<Longrightarrow>
           rank_on(\<omega>\<^sub>1,\<theta>,A \<union> B,f) = rank_on(\<omega>\<^sub>1,\<theta>,A,f) \<inter> rank_on(\<omega>\<^sub>1,\<theta>,B,f)"
    and "j \<in> \<omega>\<^sub>1 \<Longrightarrow> (\<forall>i\<in>\<omega>\<^sub>1. j \<le> i \<longrightarrow> (i \<in> A \<longleftrightarrow> i \<in> B)) \<Longrightarrow>
           rank_on(\<omega>\<^sub>1,\<theta>,A,f) = rank_on(\<omega>\<^sub>1,\<theta>,B,f)"
proof -
  have "0 \<in> \<theta>" using assms(2,3) by (rule Ord_0_lt [THEN ltD])
  with assms(1,2) interpret rank_setup "\<omega>\<^sub>1" \<theta> by (rule omega_1_ranks)
  show "wf(less_mod(\<omega>\<^sub>1,\<theta>,A))" using A by (rule wf_less_mod)
  show "A \<inter> B = 0 \<Longrightarrow> f \<in> \<omega>\<^sub>1 \<rightarrow> \<theta> \<Longrightarrow> rank_on(\<omega>\<^sub>1,\<theta>,A \<union> B,f) = rank_on(\<omega>\<^sub>1,\<theta>,A,f) \<inter> rank_on(\<omega>\<^sub>1,\<theta>,B,f)"
    using A B by (rule Lemma_5_1)
  assume j: "j \<in> \<omega>\<^sub>1" and same: "\<forall>i\<in>\<omega>\<^sub>1. j \<le> i \<longrightarrow> (i \<in> A \<longleftrightarrow> i \<in> B)"
  have "less_mod(\<omega>\<^sub>1,\<theta>,A) = less_mod(\<omega>\<^sub>1,\<theta>,B)"
    using j A [unfolded unbounded_in_def, THEN conjunct1] B [unfolded unbounded_in_def, THEN conjunct1]
    by (rule less_mod_tail) (use same in blast)
  then show "rank_on(\<omega>\<^sub>1,\<theta>,A,f) = rank_on(\<omega>\<^sub>1,\<theta>,B,f)" unfolding rank_on_def by simp
qed

theorem Statement_Lemma_5_2:
  assumes "DC" "Ord(\<theta>)" "f \<in> \<omega>\<^sub>1 \<rightarrow> \<theta>" "g \<in> \<omega>\<^sub>1 \<rightarrow> \<theta>"
    and "rank_on(\<omega>\<^sub>1,\<theta>,\<omega>\<^sub>1,f) = rank_on(\<omega>\<^sub>1,\<theta>,\<omega>\<^sub>1,g)"
    and "full_rank_sets(\<omega>\<^sub>1,\<theta>,f) = full_rank_sets(\<omega>\<^sub>1,\<theta>,g)"
  shows "unbounded_in(\<omega>\<^sub>1, {i\<in>\<omega>\<^sub>1. f`i = g`i})"
proof -
  have "Ord(\<omega>\<^sub>1)" using Card_csucc [OF Ord_nat] by (rule Card_is_Ord)
  moreover have "\<omega>\<^sub>1 \<noteq> 0" using lt_csucc [OF Ord_nat, THEN ltD] by (rule not_emptyI)
  ultimately have "0 \<in> \<omega>\<^sub>1" by (rule Ord_0_lt [THEN ltD])
  with assms(3) have "f`0 \<in> \<theta>" by (rule apply_type)
  then have "\<theta> \<noteq> 0" by blast
  with assms(2) have "0 \<in> \<theta>" by (rule Ord_0_lt [THEN ltD])
  with assms(1,2) interpret rank_setup "\<omega>\<^sub>1" \<theta> by (rule omega_1_ranks)
  show ?thesis using assms(3-6) by (rule Lemma_5_2)
qed

text \<open>Theorem 5.3, for \<open>W \<subseteq> Z\<close> and for \<open>W \<subseteq> X\<close>. The paper's \<open>X\<close> is \<open>VV(\<gamma>)\<close> and its \<open>Z\<close> is \<open>VV(\<gamma>) \<times> (\<omega> \<rightarrow>
  \<omega>)\<close>.\<close>

theorem Statement_Theorem_5_3:
  assumes "DC" "\<omega>\<^sub>1 \<le> \<gamma>" and "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,r)"
  shows "\<exists>q\<in>VV(\<gamma>). \<exists>C R. OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and>
           W \<subseteq> C \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> (\<forall>z\<in>W. OD([q],z))"
  using assms by (rule Theorem_5_3)

theorem Statement_Theorem_5_3_for_X:
  assumes "DC" "\<omega>\<^sub>1 \<le> \<gamma>" and "W \<subseteq> VV(\<gamma>)" "well_ord(W,r)"
  shows "\<exists>q\<in>VV(\<gamma>). \<exists>C R. OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and>
           W \<subseteq> C \<and> C \<subseteq> VV(\<gamma>) \<and> (\<forall>x\<in>W. OD([q],x))"
  using assms by (rule Theorem_5_3_for_X)

text \<open>Jensen's theorem, which the paper recalls\<close>

theorem Statement_WOC_implies_DC:
  assumes "WOC" shows "DC"
  using assms by (rule WOC_implies_DC)

text \<open>The conclusion of the first proof of Theorem A: for some \<open>q \<in> V\<^sub>(\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>1\<^sub>)\<close>, the functions from
  \<open>\<omega>\<close> to \<open>\<omega>\<close> that are definable from \<open>q\<close> and ordinals are a well-orderable unbounded family.\<close>

theorem Statement_first_proof:
  assumes "WOC"
  shows "\<exists>q\<in>VV(\<omega>\<^sub>1). unbounded_family({f \<in> \<omega> \<rightarrow> \<omega>. OD([q],f)}) \<and>
           (\<exists>R. well_ord({f \<in> \<omega> \<rightarrow> \<omega>. OD([q],f)}, R))"
  using First_proof_of_Theorem_A [OF assms] unfolding OD_reals_def by blast

text \<open>Corollary 5.4: there are a notion of forcing in HOD and a filter \<open>G\<close> (in V, like all sets here) that
  is generic over HOD, such that the functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> in \<open>HOD[G]\<close> are an unbounded family. \<open>HOD[G]\<close>
  is the class of the values at \<open>G\<close> of the names in HOD. The well-known facts that HOD and \<open>HOD[G]\<close> are
  models of ZFC are not part of the statement.\<close>

theorem Statement_Corollary_5_4:
  assumes "WOC"
  shows "\<exists>P leq top G. HOD([],P) \<and> HOD([],leq) \<and>
           forcing_notion(P,leq,top) \<and> generic_over_HOD(P,leq,G) \<and>
           unbounded_family({f \<in> \<omega> \<rightarrow> \<omega>. \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> f = val(G,\<tau>)})"
  using assms by (rule Corollary_5_4)

text \<open>From the proof of Corollary 5.4: for every set \<open>q\<close>, \<open>HOD\<^sub>q\<close> is \<open>HOD[G]\<close> for such a \<open>G\<close>.\<close>

theorem Statement_HOD_q_is_an_extension:
  "\<exists>P leq top G. HOD([],P) \<and> HOD([],leq) \<and>
     forcing_notion(P,leq,top) \<and> generic_over_HOD(P,leq,G) \<and>
     (\<forall>a. HOD([q],a) \<longleftrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> a = val(G,\<tau>)))"
  by (rule Vopenka)

text \<open>Lemma 5.5. The paper's \<open>B\<close> is \<open>\<omega> \<rightarrow> \<omega>\<close>.\<close>

theorem Statement_Lemma_5_5:
  "\<exists>b \<in> (\<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)) \<rightarrow> (\<omega> \<rightarrow> \<omega>).
     \<not> (\<exists>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n)"
  using Lemma_5_5 by blast

text \<open>Corollary 5.6. The function on \<open>X\<close> for the ordinal \<open>\<gamma>\<close> is \<open>F(\<gamma>)\<close>, and its value at \<open>u\<close> is the pair
  \<open>\<langle>C_u, \<preceq>_u\<rangle>\<close>. The second half says that \<open>F(\<gamma>)\<close> is definable from \<open>\<gamma>\<close>: a single formula \<open>\<phi>(y,\<gamma>)\<close> defines
  the relation \<open>y = F(\<gamma>)\<close> in \<open>V_\<theta>\<close>, for all \<open>\<theta>\<close> in a closed unbounded class \<open>Cl\<close> of ordinals. By the
  reflection theorem, that is what a definition in V amounts to. The symbol \<open>\<Or>\<close> is "there exists" for
  classes.\<close>

theorem Statement_Corollary_5_6:
  assumes "DC"
  shows "\<Or>F Cl \<phi>.
    ((\<forall>\<gamma>. \<omega>\<^sub>1 \<le> \<gamma> \<longrightarrow>
        (\<exists>B. F(\<gamma>) \<in> VV(\<gamma>) \<rightarrow> B) \<and>
        (\<forall>u\<in>VV(\<gamma>). \<exists>C R. F(\<gamma>)`u = \<langle>C,R\<rangle> \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(C,R)) \<and>
        (\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow>
           (\<exists>u\<in>VV(\<gamma>). \<exists>C R. F(\<gamma>)`u = \<langle>C,R\<rangle> \<and> W \<subseteq> C))) \<and>
     (\<phi> \<in> formula \<and> Closed_Unbounded(Cl) \<and>
        (\<forall>\<theta>. Cl(\<theta>) \<longrightarrow> (\<forall>\<gamma>\<in>Vset(\<theta>). \<forall>y\<in>Vset(\<theta>). y = F(\<gamma>) \<longleftrightarrow> sats(Vset(\<theta>), \<phi>, [y,\<gamma>])))))"
  apply (rule DEF_E [OF FUN_D [OF Cover_definable]])
  subgoal premises h for \<phi> Cl
    apply (rule meta_exI [of _ Cover])
    apply (rule meta_exI [of _ Cl])
    apply (rule meta_exI [of _ \<phi>])
    apply (intro conjI [OF allI [OF impI [OF conjI]] conjI] conjI h(1,2) allI impI ballI)
    subgoal for \<gamma> unfolding Cover_def by (rule exI, rule lam_funtype)
    subgoal premises p for \<gamma> u by (rule Corollary_5_6_full(1) [OF assms p(1), THEN bspec, OF p(2)])
    subgoal premises p for \<gamma> W r
      by (rule Corollary_5_6_full(2) [OF assms p(1), THEN spec, THEN spec, THEN mp, OF p(2)])
    subgoal premises p for \<theta> \<gamma> y
    proof -
      have "[y,\<gamma>] \<in> list(Vset(\<theta>))" using p(2,3) by (intro list.intros)
      from h(3) [OF p(1) this] show ?thesis by simp
    qed
    done
  done

subsection \<open>Section 6\<close>

text \<open>Lemma 6.1. The code and the ordered cover of Theorem 5.3 are given by a function \<open>F\<close> on \<open>X\<close>: \<open>F`q\<close> is the ordered
  cover \<open>\<langle>C,R\<rangle>\<close> with code \<open>q\<close>. The first two parts repeat what Theorem 5.3 says about it. The third part says that \<open>F\<close>,
  and hence each ordered cover, belongs to every inner model \<open>N\<close> that contains \<open>X\<close>. The symbols \<open>\<Or>F. \<And>N.\<close> mean: there
  is a set \<open>F\<close> such that for every class \<open>N\<close>. So one and the same \<open>F\<close> works for all inner models.\<close>

theorem Statement_Lemma_6_1:
  assumes "DC" "\<omega>\<^sub>1 \<le> \<gamma>"
  shows "\<Or>F. \<And>N.
    (\<forall>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and>
       OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)) \<and>
    (\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow>
       (\<exists>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)) \<and>
    (inner_model(N) \<and> N(VV(\<gamma>)) \<longrightarrow>
       N(F) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R)))"
proof (rule meta_exI [of _ "Cover(\<gamma>)"])
  fix N
  note c = Cov_facts [OF assms]
  have F: "Cover(\<gamma>)`q = \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>" if "q \<in> VV(\<gamma>)" for q unfolding Cover_def using that by simp
  have a: "\<forall>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)"
  proof
    fix q assume q: "q \<in> VV(\<gamma>)"
    have "OD([q], \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>)" using assms(2) by (rule Cov_OD)
    then show "\<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)"
      using F [OF q] c(1,2) by blast
  qed
  have b: "\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)"
  proof (intro allI impI)
    fix W r assume "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r)"
    then obtain q where q: "q \<in> VV(\<gamma>)" "W \<subseteq> Cov(\<gamma>,q)" using c(3) by blast
    then show "\<exists>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C" using F [OF q(1)] by blast
  qed
  have "N(Cover(\<gamma>)) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R))"
    if N: "inner_model(N)" "N(VV(\<gamma>))" using Lemma_6_1 [OF assms N] F by blast
  with a b show "(\<forall>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)) \<and>
    (\<forall>W r. W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)) \<and>
    (inner_model(N) \<and> N(VV(\<gamma>)) \<longrightarrow>
       N(Cover(\<gamma>)) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. Cover(\<gamma>)`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R)))" by blast
qed

text \<open>The same for \<open>W \<subseteq> X\<close>\<close>

theorem Statement_Lemma_6_1_for_X:
  assumes "DC" "\<omega>\<^sub>1 \<le> \<gamma>"
  shows "\<Or>F. \<And>N.
    (\<forall>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and>
       OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>)) \<and>
    (\<forall>W r. W \<subseteq> VV(\<gamma>) \<and> well_ord(W,r) \<longrightarrow>
       (\<exists>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)) \<and>
    (inner_model(N) \<and> N(VV(\<gamma>)) \<longrightarrow>
       N(F) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. F`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R)))"
proof (rule meta_exI [of _ "CoverX(\<gamma>)"])
  fix N
  note c = CovX_facts [OF assms]
  have F: "CoverX(\<gamma>)`q = \<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>" if "q \<in> VV(\<gamma>)" for q unfolding CoverX_def using that by simp
  have a: "\<forall>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>)"
  proof
    fix q assume q: "q \<in> VV(\<gamma>)"
    then show "\<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>)"
      using F [OF q] c(1,2) c(3) [OF q] by blast
  qed
  have b: "\<forall>W r. W \<subseteq> VV(\<gamma>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)"
  proof (intro allI impI)
    fix W r assume "W \<subseteq> VV(\<gamma>) \<and> well_ord(W,r)"
    then obtain q where q: "q \<in> VV(\<gamma>)" "W \<subseteq> CovX(\<gamma>,q)" using c(4) by blast
    then show "\<exists>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C" using F [OF q(1)] by blast
  qed
  have "N(CoverX(\<gamma>)) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R))"
    if N: "inner_model(N)" "N(VV(\<gamma>))" using Lemma_6_1_for_X [OF assms N] F by blast
  with a b show "(\<forall>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> OD([q], \<langle>C,R\<rangle>) \<and> well_ord(C,R) \<and> C \<subseteq> VV(\<gamma>)) \<and>
    (\<forall>W r. W \<subseteq> VV(\<gamma>) \<and> well_ord(W,r) \<longrightarrow> (\<exists>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> W \<subseteq> C)) \<and>
    (inner_model(N) \<and> N(VV(\<gamma>)) \<longrightarrow>
       N(CoverX(\<gamma>)) \<and> (\<forall>q\<in>VV(\<gamma>). \<exists>C R. CoverX(\<gamma>)`q = \<langle>C,R\<rangle> \<and> N(C) \<and> N(R)))" by blast
qed

text \<open>The middle part of Lemma 6.1. The code \<open>q\<close> is a function whose value at each \<open>i \<le> \<omega>\<^sub>1\<close> is a well-ordered set, and
  \<open>\<theta>\<close> is the supremum of the ordinals \<open>l\<^sub>i + 1\<close> for \<open>i < \<omega>\<^sub>1\<close>, where \<open>l\<^sub>i\<close> is the order type of the set at \<open>i\<close>. The first
  conclusion says that \<open>N\<close> has all the functions from \<open>\<omega>\<^sub>1\<close> to \<open>\<theta>\<close>. The second says that the function that takes \<open>f\<close> to
  its rank \<open>r\<^sub>A(f)\<close> is in \<open>N\<close>.\<close>

theorem Statement_Lemma_6_1_ranks:
  assumes "DC" "\<omega>\<^sub>1 \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
    and "q \<in> VV(\<gamma>)" "\<forall>i\<in>succ(\<omega>\<^sub>1). well_ord(fst(q`i), snd(q`i))"
    and "\<theta> = (\<Union>i\<in>\<omega>\<^sub>1. succ(ordertype(fst(q`i), snd(q`i))))"
  shows "N(\<omega>\<^sub>1 \<rightarrow> \<theta>)"
    and "unbounded_in(\<omega>\<^sub>1,A) \<Longrightarrow> N(\<lambda>f \<in> \<omega>\<^sub>1 \<rightarrow> \<theta>. rank_on(\<omega>\<^sub>1,\<theta>,A,f))"
  using assms by (rule Lemma_6_1_ranks)+

theorem Statement_Proposition_6_2:
  assumes "WOC" "\<omega>\<^sub>1 \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
  shows "\<forall>\<tau> A. Ord(\<tau>) \<and> N(A) \<and> (\<forall>i\<in>\<tau>. A`i \<noteq> 0 \<and> A`i \<subseteq> VV(\<gamma>)) \<longrightarrow>
           (\<exists>g. N(g) \<and> (\<forall>i\<in>\<tau>. g`i \<in> A`i))"
    and "SVC_in(N,VV(\<gamma>)) \<Longrightarrow> WOC_in(N)"
proof -
  show "\<forall>\<tau> A. Ord(\<tau>) \<and> N(A) \<and> (\<forall>i\<in>\<tau>. A`i \<noteq> 0 \<and> A`i \<subseteq> VV(\<gamma>)) \<longrightarrow> (\<exists>g. N(g) \<and> (\<forall>i\<in>\<tau>. g`i \<in> A`i))"
    using Proposition_6_2_choice [OF assms(1,3,2,4)] by blast
  show "SVC_in(N,VV(\<gamma>)) \<Longrightarrow> WOC_in(N)" using assms(1,3,2,4) by (rule Proposition_6_2)
qed

text \<open>\<open>M(X)\<close> is the least inner model that includes \<open>M\<close> and has \<open>X\<close> as an element.\<close>

theorem Statement_least_inner_model:
  assumes "inner_model(M)"
  shows "inner_model(Adjoin(M,X))"
    and "M(x) \<Longrightarrow> Adjoin(M,X,x)"
    and "Adjoin(M,X,X)"
    and "inner_model(N) \<Longrightarrow> (\<And>x. M(x) \<Longrightarrow> N(x)) \<Longrightarrow> N(X) \<Longrightarrow> Adjoin(M,X,x) \<Longrightarrow> N(x)"
proof -
  show "inner_model(Adjoin(M,X))" using assms by (rule Adjoin_inner_model)
  show "M(x) \<Longrightarrow> Adjoin(M,X,x)" by (rule Adjoin_extends)
  show "Adjoin(M,X,X)" by (rule Adjoin_new)
  show "inner_model(N) \<Longrightarrow> (\<And>x. M(x) \<Longrightarrow> N(x)) \<Longrightarrow> N(X) \<Longrightarrow> Adjoin(M,X,x) \<Longrightarrow> N(x)" by (rule Adjoin_least [OF assms])
qed

text \<open>The first assertion of Theorem C. The hypotheses on \<open>M\<close> say that \<open>M\<close> is an inner model of ZFC.\<close>

theorem Statement_Theorem_C:
  assumes "WOC" "inner_model(M)" "AC_in(M)" "\<omega>\<^sub>1 \<le> \<gamma>"
  shows "WOC_in(Adjoin(M,VV(\<gamma>)))" "SVC_in(Adjoin(M,VV(\<gamma>)), VV(\<gamma>))"
  using assms by (rule Theorem_C)+

text \<open>The second assertion, in two parts. First: HOD is an inner model of ZFC. For every set \<open>a\<close> there is a \<open>\<gamma> \<ge> \<omega>\<^sub>1\<close> with
  \<open>a \<in> X\<close>, and then \<open>HOD(X)\<close> contains \<open>a\<close> and all the reals of V, and it satisfies WOC and \<open>SVC(X)\<close>.\<close>

theorem Statement_HOD_is_an_inner_model:
  "inner_model(HOD([]))" "AC_in(HOD([]))"
  by (rule HOD_model)+

theorem Statement_Theorem_C_for_HOD:
  assumes "WOC"
  shows "\<exists>\<gamma>. \<omega>\<^sub>1 \<le> \<gamma> \<and> a \<in> VV(\<gamma>)"
    and "\<omega>\<^sub>1 \<le> \<gamma> \<Longrightarrow> a \<in> VV(\<gamma>) \<Longrightarrow>
           Adjoin(HOD([]),VV(\<gamma>),a) \<and> (\<forall>f \<in> \<omega> \<rightarrow> \<omega>. Adjoin(HOD([]),VV(\<gamma>),f)) \<and>
           WOC_in(Adjoin(HOD([]),VV(\<gamma>))) \<and> SVC_in(Adjoin(HOD([]),VV(\<gamma>)), VV(\<gamma>))"
proof -
  show "\<exists>\<gamma>. \<omega>\<^sub>1 \<le> \<gamma> \<and> a \<in> VV(\<gamma>)" by (rule large_VV)
  assume h: "\<omega>\<^sub>1 \<le> \<gamma>" "a \<in> VV(\<gamma>)"
  note t = Theorem_C_HOD [OF assms h]
  show "Adjoin(HOD([]),VV(\<gamma>),a) \<and> (\<forall>f \<in> \<omega> \<rightarrow> \<omega>. Adjoin(HOD([]),VV(\<gamma>),f)) \<and>
      WOC_in(Adjoin(HOD([]),VV(\<gamma>))) \<and> SVC_in(Adjoin(HOD([]),VV(\<gamma>)), VV(\<gamma>))"
    using t(2) t(3) t(4) t(5) by (intro conjI ballI)
qed

text \<open>Second: \<open>H(X)\<close> is a symmetric extension of \<open>H\<close> by a system \<open>(P,Gr,Fl)\<close> in \<open>H\<close>, and a generic filter \<open>I\<close> that witnesses
  this can be taken in a set-forcing extension \<open>V[K]\<close> of V. The forcing notion for this extension is \<open>(R,Rleq,Rtop)\<close>. Here V
  is an inner model of a larger universe, as explained in Part 1, \<open>H\<close> is \<open>HOD_in(V)\<close>, and \<open>X\<close> is \<open>V_\<eta>\<close> in the sense of V. The paper
  has \<open>\<eta> = \<gamma> + \<omega>\<^sub>1 + 1\<close>, but any \<open>\<eta> > 0\<close> will do, and WOC is not needed for this part.\<close>

theorem Statement_Theorem_C_symmetric:
  assumes "inner_model(V)" "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>P leq top Gr Fl.
    symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
    (\<exists>R Rleq Rtop. V(R) \<and> V(Rleq) \<and> forcing_notion(R,Rleq,Rtop) \<and>
      (\<forall>K. generic_over(V,R,Rleq,K) \<longrightarrow>
        (\<exists>I. Extension(V,R,K,I) \<and> generic_over(HOD_in(V),P,leq,I) \<and>
          (\<forall>x. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),Seg(V,\<eta>),x)))))"
  using assms by (rule Theorem_C_symmetric)

text \<open>\<open>SVC(T)\<close> is the paper's \<open>SVC(S)\<close>. The letter \<open>S\<close> is taken here.\<close>

theorem Statement_Proposition_6_3:
  assumes "WOC" "SVC(T)"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
  using assms by (rule Proposition_6_3)

subsection \<open>Section 7\<close>

text \<open>HOD in the sense of an inner model V is an inner model, and it is included in V.\<close>

theorem Statement_HOD_in_V:
  assumes "inner_model(V)"
  shows "inner_model(HOD_in(V))" and "HOD_in(V,x) \<Longrightarrow> V(x)"
proof -
  interpret ground V using assms by unfold_locales
  show "inner_model(HOD_in(V))" by (rule HOD_inner_model)
  show "HOD_in(V,x) \<Longrightarrow> V(x)" by (rule HOD_V)
qed

text \<open>The generic model theorem, for inner models: \<open>M[G]\<close> is the least inner model that includes \<open>M\<close> and has \<open>G\<close> as an
  element.\<close>

theorem Statement_generic_extension:
  assumes "inner_model(M)" "M(P)" "M(leq)" "forcing_notion(P,leq,top)" "generic_over(M,P,leq,G)"
  shows "inner_model(Extension(M,P,G))"
    and "M(x) \<Longrightarrow> Extension(M,P,G,x)"
    and "Extension(M,P,G,G)"
    and "inner_model(N) \<Longrightarrow> (\<And>x. M(x) \<Longrightarrow> N(x)) \<Longrightarrow> N(G) \<Longrightarrow> Extension(M,P,G,x) \<Longrightarrow> N(x)"
proof -
  interpret generic M P leq top G using assms by unfold_locales
  show "inner_model(Extension(M,P,G))" by (rule extension_model)
  show "M(x) \<Longrightarrow> Extension(M,P,G,x)" by (rule extension_ground)
  show "Extension(M,P,G,G)" by (rule extension_generic)
  show "inner_model(N) \<Longrightarrow> (\<And>x. M(x) \<Longrightarrow> N(x)) \<Longrightarrow> N(G) \<Longrightarrow> Extension(M,P,G,x) \<Longrightarrow> N(x)" by (rule extension_least)
qed

text \<open>The symmetric model theorem, which the paper cites: the symmetric extension is an inner model that includes \<open>M\<close>.\<close>

theorem Statement_symmetric_model:
  assumes "inner_model(M)" "symmetric_system_in(M,P,leq,top,Gr,Fl)" "generic_over(M,P,leq,G)"
  shows "inner_model(Symmetric_extension(M,P,Gr,Fl,G))"
    and "M(x) \<Longrightarrow> Symmetric_extension(M,P,Gr,Fl,G,x)"
proof -
  interpret symmetric_generic M P leq top G Gr Fl
    by unfold_locales (use assms in \<open>simp_all add: symmetric_system_in_def\<close>)
  show "inner_model(Symmetric_extension(M,P,Gr,Fl,G))" by (rule symmetric_model)
  show "M(x) \<Longrightarrow> Symmetric_extension(M,P,Gr,Fl,G,x)" by (rule ground_in_extension)
qed

text \<open>Lemma 7.1. The conclusion says that \<open>p\<close> forces \<open>\<rho>\<close> to be equal to the canonical name of a set \<open>z \<in> Vset(\<Lambda> + 1)\<close>, where
  \<open>\<Lambda>\<close> is the name rank of \<open>\<rho>\<close>. The largest condition of \<open>P\<^sub>X\<close> is the empty function, which is \<open>0\<close>.\<close>

theorem Statement_Lemma_7_1:
  assumes "X \<noteq> 0" "hereditarily_supported(X,\<rho>)" "s \<in> Fin(\<omega>)" "supports(X,s,\<rho>)"
    and "p \<in> Fn(X)" "s \<subseteq> domain(p)"
  shows "\<exists>z \<in> Vset(succ(name_rank(\<rho>))). p \<in> forces_equal(Fn(X), Fn_order(X), \<langle>\<rho>, check(0,z)\<rangle>)"
  using Lemma_7_1 [OF assms] unfolding forces_eq_def .

text \<open>Theorem D. Here \<open>H\<close> is \<open>HOD_in(V)\<close>. The forcing notion \<open>Q\<close> is the paper's \<open>C\<^sup>+\<close>. The system \<open>(Q,Gr,Fl)\<close> and the
  invariant name \<open>\<tau>\<close> (the paper's \<open>X\<close> with a dot) are in \<open>H\<close>, and they do not depend on the sets \<open>X\<close> below.

  Then come three assertions. In the first two, \<open>X\<close> is any nonempty transitive subset of \<open>V_\<eta>\<close> that is in V.

    1. For each \<open>X\<close> there is a single name \<open>\<iota>\<close> in \<open>N = H(X)\<close> such that for every generic \<open>G\<close> over \<open>N\<close> the filter \<open>I = \<iota>\<^sup>G\<close> is
       as the paper says: \<open>I\<close> is generic over \<open>H\<close>, \<open>H[I] = N[G]\<close>, \<open>H[I]\<^sub>S = N\<close> and \<open>\<tau>\<^sup>I = X\<close>. This is what \<open>witnesses\<close> means.
    2. There is a single name \<open>\<iota>\<close> in V such that for every \<open>K\<close> that is generic over V for the finite partial functions from
       \<open>\<omega>\<close> to \<open>V_\<eta>\<close>, the value \<open>\<iota>\<^sup>K\<close> is a function that gives such a filter for all \<open>X\<close> simultaneously.
    3. For every \<open>a \<in> V_\<eta>\<close> there is such an \<open>X\<close> with \<open>H(a) = H(X)\<close>. So the same system presents \<open>H(a)\<close>.\<close>

theorem Statement_Theorem_D:
  assumes "inner_model(V)" "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>C leq bot top Gr Fl \<tau> Q Qleq.
    HOD_in(V,C) \<and> HOD_in(V,leq) \<and> Boolean_algebra(C,leq,bot,top) \<and>
    complete_in(HOD_in(V),C,leq) \<and> countably_generated_in(HOD_in(V),C,leq,bot,top) \<and>
    Q = C - {bot} \<and> Qleq = leq \<inter> Q \<times> Q \<and>
    symmetric_system_in(HOD_in(V),Q,Qleq,top,Gr,Fl) \<and> countable_in(HOD_in(V),Gr) \<and>
    HOD_in(V,\<tau>) \<and> HS_name(Q,Gr,Fl,\<tau>) \<and> (\<forall>a\<in>Gr. act(a,\<tau>) = \<tau>) \<and>
    (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow>
      (\<exists>\<iota>. Adjoin(HOD_in(V),X,\<iota>) \<and> P_name(Fn(X),\<iota>) \<and>
        (\<forall>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<longrightarrow>
          witnesses(HOD_in(V),Q,Qleq,Gr,Fl,\<tau>,X,G,val(G,\<iota>))))) \<and>
    (\<exists>\<iota>. V(\<iota>) \<and> P_name(Fn(Seg(V,\<eta>)),\<iota>) \<and>
      (\<forall>K. generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K) \<longrightarrow> function(val(K,\<iota>)) \<and>
        (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow> X \<in> domain(val(K,\<iota>)) \<and>
          (\<exists>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<and>
            witnesses(HOD_in(V),Q,Qleq,Gr,Fl,\<tau>,X,G,val(K,\<iota>)`X))))) \<and>
    (\<forall>a. V(a) \<and> a \<in> Vset(\<eta>) \<longrightarrow>
      (\<exists>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<and>
        (\<forall>x. Adjoin(HOD_in(V),a,x) \<longleftrightarrow> Adjoin(HOD_in(V),X,x))))"
  using assms by (rule Theorem_D)

text \<open>The last sentence of Theorem D in full: one system in \<open>H\<close> presents \<open>H(a)\<close> for every \<open>a \<in> V_\<eta>\<close>, and the generic filters that
  witness this can be taken in one extension \<open>V[K]\<close>.\<close>

theorem Statement_Theorem_D_for_elements:
  assumes "inner_model(V)" "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>P leq top Gr Fl.
    symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
    (\<forall>K a. generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K) \<and> V(a) \<and> a \<in> Vset(\<eta>) \<longrightarrow>
      (\<exists>I. Extension(V,Fn(Seg(V,\<eta>)),K,I) \<and> generic_over(HOD_in(V),P,leq,I) \<and>
        (\<forall>x. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),a,x))))"
  using assms by (rule Theorem_D_for_elements)

section \<open>Part 3. Notions from Isabelle's library\<close>

text \<open>These are standard notions. Each lemma gives the usual definition or a property that determines the
  notion.\<close>

subsection \<open>Functions and orders\<close>

lemma library_function: "f \<in> A \<rightarrow> B \<longleftrightarrow> f \<subseteq> A \<times> B \<and> (\<forall>x\<in>A. \<exists>!y. \<langle>x,y\<rangle> \<in> f)"
  by (rule Pi_iff_old)

lemma library_value: "f \<in> A \<rightarrow> B \<Longrightarrow> x \<in> A \<Longrightarrow> \<langle>x, f`x\<rangle> \<in> f"
  by (rule apply_Pair)

lemma library_injection: "f \<in> inj(A,B) \<longleftrightarrow> f \<in> A \<rightarrow> B \<and> (\<forall>x\<in>A. \<forall>y\<in>A. f`x = f`y \<longrightarrow> x = y)"
  unfolding inj_def by blast

lemma library_surjection: "f \<in> surj(A,B) \<longleftrightarrow> f \<in> A \<rightarrow> B \<and> (\<forall>y\<in>B. \<exists>x\<in>A. f`x = y)"
  unfolding surj_def by blast

lemma library_bijection: "f \<in> bij(A,B) \<longleftrightarrow> f \<in> inj(A,B) \<and> f \<in> surj(A,B)"
  unfolding bij_def by blast

text \<open>The identity function and the composition \<open>g O f\<close>: first \<open>f\<close>, then \<open>g\<close>. A relation that is a function: \<open>function(f)\<close>.\<close>

lemma library_identity_and_composition:
  "id(A) = (\<lambda>x\<in>A. x)" "f \<in> A \<rightarrow> B \<Longrightarrow> g \<in> B \<rightarrow> E \<Longrightarrow> g O f \<in> A \<rightarrow> E"
  "f \<in> A \<rightarrow> B \<Longrightarrow> x \<in> A \<Longrightarrow> (g O f)`x = g`(f`x)"
  "function(f) \<longleftrightarrow> (\<forall>x y. \<langle>x,y\<rangle> \<in> f \<longrightarrow> (\<forall>z. \<langle>x,z\<rangle> \<in> f \<longrightarrow> y = z))"
proof -
  show "id(A) = (\<lambda>x\<in>A. x)" unfolding id_def ..
  show "f \<in> A \<rightarrow> B \<Longrightarrow> g \<in> B \<rightarrow> E \<Longrightarrow> g O f \<in> A \<rightarrow> E" by (rule comp_fun)
  show "f \<in> A \<rightarrow> B \<Longrightarrow> x \<in> A \<Longrightarrow> (g O f)`x = g`(f`x)" by (rule comp_fun_apply)
  show "function(f) \<longleftrightarrow> (\<forall>x y. \<langle>x,y\<rangle> \<in> f \<longrightarrow> (\<forall>z. \<langle>x,z\<rangle> \<in> f \<longrightarrow> y = z))" unfolding function_def ..
qed

lemma library_well_founded: "wf(R) \<longleftrightarrow> (\<forall>Z. Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> R))"
proof -
  have "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> R \<longrightarrow> y \<notin> Z) \<longleftrightarrow> (Z \<noteq> 0 \<longrightarrow> (\<exists>x\<in>Z. \<forall>y\<in>Z. \<langle>y,x\<rangle> \<notin> R))" for Z by blast
  then show ?thesis unfolding wf_def by (simp only:)
qed

text \<open>\<open>well_ord(A,R)\<close>: the relation \<open>R\<close> is irreflexive, transitive and total on \<open>A\<close>, and every nonempty
  subset of \<open>A\<close> has a least element.\<close>

lemma library_well_ord:
  "well_ord(A,R) \<longleftrightarrow>
     (\<forall>x\<in>A. \<langle>x,x\<rangle> \<notin> R) \<and>
     (\<forall>x\<in>A. \<forall>y\<in>A. \<forall>z\<in>A. \<langle>x,y\<rangle> \<in> R \<longrightarrow> \<langle>y,z\<rangle> \<in> R \<longrightarrow> \<langle>x,z\<rangle> \<in> R) \<and>
     (\<forall>x\<in>A. \<forall>y\<in>A. \<langle>x,y\<rangle> \<in> R \<or> x = y \<or> \<langle>y,x\<rangle> \<in> R) \<and>
     (\<forall>B. B \<subseteq> A \<and> B \<noteq> 0 \<longrightarrow> (\<exists>m\<in>B. \<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R))"
proof -
  have "wf[A](R) \<longleftrightarrow> (\<forall>B. B \<subseteq> A \<and> B \<noteq> 0 \<longrightarrow> (\<exists>m\<in>B. \<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R))"
  proof
    assume w: "wf[A](R)"
    show "\<forall>B. B \<subseteq> A \<and> B \<noteq> 0 \<longrightarrow> (\<exists>m\<in>B. \<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R)"
    proof (intro allI impI, elim conjE)
      fix B assume B: "B \<subseteq> A" "B \<noteq> 0"
      from w [unfolded wf_on_def wf_def, THEN spec, of B] B(2)
      obtain m where m: "m \<in> B" "\<forall>y. \<langle>y,m\<rangle> \<in> R \<inter> A \<times> A \<longrightarrow> y \<notin> B" by blast
      then have "\<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R" using B(1) by blast
      with m(1) show "\<exists>m\<in>B. \<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R" by blast
    qed
  next
    assume h: "\<forall>B. B \<subseteq> A \<and> B \<noteq> 0 \<longrightarrow> (\<exists>m\<in>B. \<forall>y\<in>B. \<langle>y,m\<rangle> \<notin> R)"
    show "wf[A](R)" unfolding wf_on_def wf_def
    proof (intro allI)
      fix Z
      show "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> R \<inter> A \<times> A \<longrightarrow> y \<notin> Z)"
      proof (cases "Z \<inter> A = 0")
        case True then show ?thesis by blast
      next
        case False
        with h [THEN spec, of "Z \<inter> A"] obtain m where "m \<in> Z \<inter> A" "\<forall>y\<in>Z \<inter> A. \<langle>y,m\<rangle> \<notin> R" by blast
        then show ?thesis by blast
      qed
    qed
  qed
  then show ?thesis unfolding well_ord_def tot_ord_def part_ord_def irrefl_def trans_on_def linear_def
    by (simp only: conj_right)
qed

text \<open>The entries of a pair, and the domain and the converse of a relation\<close>

lemma library_pairs:
  "fst(\<langle>a,b\<rangle>) = a" "snd(\<langle>a,b\<rangle>) = b"
  "x \<in> domain(r) \<longleftrightarrow> (\<exists>y. \<langle>x,y\<rangle> \<in> r)" "z \<in> converse(r) \<longleftrightarrow> (\<exists>x y. \<langle>x,y\<rangle> \<in> r \<and> z = \<langle>y,x\<rangle>)"
  by (rule fst_conv, rule snd_conv, rule domain_iff, auto simp: converse_def)

text \<open>The order type of a well-ordered set\<close>

lemma library_order_type:
  assumes "well_ord(A,R)"
  shows "Ord(ordertype(A,R)) \<and> (\<exists>h \<in> bij(A,ordertype(A,R)). \<forall>x\<in>A. \<forall>y\<in>A. \<langle>x,y\<rangle> \<in> R \<longleftrightarrow> h`x \<in> h`y)"
proof -
  have "Ord(ordertype(A,R))" using assms by (rule Ord_ordertype)
  moreover have "ordermap(A,R) \<in> ord_iso(A,R,ordertype(A,R),Memrel(ordertype(A,R)))" using assms by (rule ordertype_ord_iso)
  then have h: "ordermap(A,R) \<in> bij(A,ordertype(A,R))"
      "\<forall>x\<in>A. \<forall>y\<in>A. \<langle>x,y\<rangle> \<in> R \<longleftrightarrow> \<langle>ordermap(A,R)`x,ordermap(A,R)`y\<rangle> \<in> Memrel(ordertype(A,R))"
    unfolding ord_iso_def by blast+
  have "\<forall>x\<in>A. \<forall>y\<in>A. \<langle>x,y\<rangle> \<in> R \<longleftrightarrow> ordermap(A,R)`x \<in> ordermap(A,R)`y"
    using h(2) bij_is_fun [OF h(1), THEN apply_type] by simp
  ultimately show ?thesis using h(1) by blast
qed

subsection \<open>Ordinals, natural numbers and cardinality\<close>

lemma library_ordinal:
  "Ord(\<alpha>) \<longleftrightarrow> Transset(\<alpha>) \<and> (\<forall>x\<in>\<alpha>. Transset(x))" "Transset(T) \<longleftrightarrow> (\<forall>y\<in>T. y \<subseteq> T)"
  unfolding Ord_def Transset_def by (rule iff_refl)+

lemma library_order_of_ordinals:
  "\<alpha> < \<beta> \<longleftrightarrow> \<alpha> \<in> \<beta> \<and> Ord(\<beta>)" "\<alpha> \<le> \<beta> \<longleftrightarrow> \<alpha> < \<beta> \<or> (\<alpha> = \<beta> \<and> Ord(\<beta>))"
  by (simp add: lt_def, rule le_iff)

lemma library_least:
  assumes "Ord(\<alpha>)" "P(\<alpha>)"
  shows "Ord(\<mu> x. P(x))" "P(\<mu> x. P(x))" "(\<mu> x. P(x)) \<le> \<alpha>"
  using assms by (rule_tac [2] LeastI, rule_tac [4] Least_le) (rule Ord_Least)

lemma library_numbers: "1 = {0}" "2 = {0,1}" "3 = {0,1,2}"
  by blast+

lemma library_omega:
  "0 \<in> \<omega>" "n \<in> \<omega> \<Longrightarrow> succ(n) \<in> \<omega>" "0 \<in> A \<Longrightarrow> (\<forall>n\<in>A. succ(n) \<in> A) \<Longrightarrow> \<omega> \<subseteq> A"
proof -
  show "0 \<in> \<omega>" "n \<in> \<omega> \<Longrightarrow> succ(n) \<in> \<omega>" by simp_all
  assume A: "0 \<in> A" "\<forall>n\<in>A. succ(n) \<in> A"
  show "\<omega> \<subseteq> A"
  proof
    fix n assume "n \<in> \<omega>" then show "n \<in> A" by induct (use A in blast)+
  qed
qed

lemma library_arithmetic:
  "n \<in> \<omega> \<Longrightarrow> 0 #+ n = n" "succ(m) #+ n = succ(m #+ n)"
  "m \<in> \<omega> \<Longrightarrow> m #- 0 = m" "0 #- n = 0" "succ(m) #- succ(n) = m #- n"
  by simp_all

lemma library_iterates: "F^0 (a) = a" "F^(succ(j)) (a) = F(F^j (a))"
  by simp_all

lemma library_finite: "Finite(A) \<longleftrightarrow> (\<exists>n\<in>\<omega>. \<exists>f. f \<in> bij(A,n))"
  unfolding Finite_def eqpoll_def ..

lemma library_finite_subsets: "B \<in> Fin(A) \<longleftrightarrow> B \<subseteq> A \<and> Finite(B)"
proof
  assume "B \<in> Fin(A)" then show "B \<subseteq> A \<and> Finite(B)" by (intro conjI FinD Fin_into_Finite)
next
  assume "B \<subseteq> A \<and> Finite(B)" then show "B \<in> Fin(A)" by (elim conjE) (rule Finite_Fin)
qed

text \<open>\<open>\<omega>\<^sub>1\<close> is the set of the countable ordinals.\<close>

lemma library_omega_1:
  "Ord(\<omega>\<^sub>1)" "Ord(\<alpha>) \<Longrightarrow> \<alpha> \<in> \<omega>\<^sub>1 \<longleftrightarrow> (\<exists>f. f \<in> inj(\<alpha>,\<omega>))"
proof -
  show o: "Ord(\<omega>\<^sub>1)" using Card_csucc [OF Ord_nat] by (rule Card_is_Ord)
  assume \<alpha>: "Ord(\<alpha>)"
  have a: "\<alpha> \<in> \<omega>\<^sub>1 \<longleftrightarrow> \<alpha> < \<omega>\<^sub>1" using o by (blast intro: ltI ltD)
  have b: "\<alpha> < \<omega>\<^sub>1 \<longleftrightarrow> |\<alpha>| \<le> \<omega>" using \<alpha> Card_nat by (rule lt_csucc_iff)
  have c: "|\<alpha>| \<le> \<omega> \<longleftrightarrow> \<alpha> \<lesssim> \<omega>"
  proof
    assume "|\<alpha>| \<le> \<omega>"
    then have "|\<alpha>| \<lesssim> \<omega>" by (rule le_imp_lepoll)
    with eqpoll_sym [OF Ord_cardinal_eqpoll [OF \<alpha>]] show "\<alpha> \<lesssim> \<omega>" by (rule eq_lepoll_trans)
  next
    assume "\<alpha> \<lesssim> \<omega>"
    then have "|\<alpha>| \<le> |\<omega>|" using well_ord_Memrel [OF Ord_nat] by (intro well_ord_lepoll_imp_cardinal_le)
    then show "|\<alpha>| \<le> \<omega>" by (simp add: Card_nat [THEN Card_cardinal_eq])
  qed
  show "\<alpha> \<in> \<omega>\<^sub>1 \<longleftrightarrow> (\<exists>f. f \<in> inj(\<alpha>,\<omega>))"
    using iff_trans [OF a iff_trans [OF b c]] unfolding lepoll_def .
qed

lemma library_limit: "Limit(\<alpha>) \<longleftrightarrow> Ord(\<alpha>) \<and> 0 < \<alpha> \<and> (\<forall>\<beta>. \<beta> < \<alpha> \<longrightarrow> succ(\<beta>) < \<alpha>)"
  unfolding Limit_def ..

lemma library_ordinal_sum:
  "Ord(\<gamma>) \<Longrightarrow> \<gamma> ++ 0 = \<gamma>" "Ord(\<alpha>) \<Longrightarrow> \<gamma> ++ succ(\<alpha>) = succ(\<gamma> ++ \<alpha>)" "Limit(\<alpha>) \<Longrightarrow> \<gamma> ++ \<alpha> = (\<Union>\<beta>\<in>\<alpha>. \<gamma> ++ \<beta>)"
  by (rule oadd_0, assumption, rule oadd_succ, assumption, rule oadd_Limit, assumption)

subsection \<open>The sets \<open>V_\<alpha>\<close> and transitive closures\<close>

lemma library_ranks:
  "Vset(0) = 0" "Vset(succ(\<alpha>)) = Pow(Vset(\<alpha>))" "Limit(\<alpha>) \<Longrightarrow> Vset(\<alpha>) = (\<Union>\<beta>\<in>\<alpha>. Vset(\<beta>))"
  by (simp add: Vfrom_0, rule Vset_succ, rule Limit_Vfrom_eq)

text \<open>\<open>eclose({x})\<close> is the transitive closure of \<open>{x}\<close>: the least transitive set that contains \<open>x\<close>.\<close>

lemma library_transitive_closure:
  "x \<in> eclose({x})" "Transset(eclose({x}))" "Transset(T) \<Longrightarrow> x \<in> T \<Longrightarrow> eclose({x}) \<subseteq> T"
proof -
  show "x \<in> eclose({x})" by (rule arg_in_eclose_sing)
  show "Transset(eclose({x}))" by (rule Transset_eclose)
  show "Transset(T) \<Longrightarrow> x \<in> T \<Longrightarrow> eclose({x}) \<subseteq> T" by (rule eclose_least) blast+
qed

subsection \<open>Finite lists, formulas and satisfaction\<close>

text \<open>\<open>list(A)\<close> is the set of finite lists of members of \<open>A\<close>. \<open>Cons(a,l)\<close> is the list with first entry \<open>a\<close>
  and rest \<open>l\<close>, and \<open>nth(n,l)\<close> is entry number \<open>n\<close> of \<open>l\<close>, counting from 0.\<close>

lemma library_lists:
  "l \<in> list(A) \<longleftrightarrow> l = [] \<or> (\<exists>a\<in>A. \<exists>k\<in>list(A). l = Cons(a,k))"
  "[a,b] = Cons(a, Cons(b, []))"
  "[] @ l = l" "Cons(a,k) @ l = Cons(a, k @ l)"
  "nth(0, Cons(a,l)) = a" "n \<in> \<omega> \<Longrightarrow> nth(succ(n), Cons(a,l)) = nth(n,l)"
  by (blast elim: list.cases intro: list.intros) (rule refl, simp_all)

text \<open>Formulas are built from \<open>Member(i,j)\<close> and \<open>Equal(i,j)\<close> with \<open>Nand\<close> and \<open>Forall\<close>. \<open>sats(A,\<phi>,e)\<close> says
  that \<open>\<phi>\<close> holds in \<open>(A,\<in>)\<close> when variable number \<open>i\<close> stands for entry number \<open>i\<close> of the finite list \<open>e\<close>. The
  variable bound by \<open>Forall\<close> is number 0 inside it.\<close>

lemma library_formulas:
  "\<phi> \<in> formula \<longleftrightarrow>
     (\<exists>i\<in>\<omega>. \<exists>j\<in>\<omega>. \<phi> = Member(i,j)) \<or> (\<exists>i\<in>\<omega>. \<exists>j\<in>\<omega>. \<phi> = Equal(i,j)) \<or>
     (\<exists>\<psi>\<in>formula. \<exists>\<chi>\<in>formula. \<phi> = Nand(\<psi>,\<chi>)) \<or> (\<exists>\<psi>\<in>formula. \<phi> = Forall(\<psi>))"
  by (blast elim: formula.cases intro: formula.intros)

lemma library_satisfaction:
  assumes "e \<in> list(A)"
  shows "sats(A, Member(i,j), e) \<longleftrightarrow> nth(i,e) \<in> nth(j,e)"
    and "sats(A, Equal(i,j), e) \<longleftrightarrow> nth(i,e) = nth(j,e)"
    and "sats(A, Nand(\<phi>,\<psi>), e) \<longleftrightarrow> \<not> (sats(A,\<phi>,e) \<and> sats(A,\<psi>,e))"
    and "sats(A, Forall(\<phi>), e) \<longleftrightarrow> (\<forall>x\<in>A. sats(A, \<phi>, Cons(x,e)))"
  using assms by simp_all

text \<open>The definable subsets of a transitive set \<open>A\<close>\<close>

lemma library_definable_subsets:
  assumes "Transset(A)"
  shows "X \<in> DPow(A) \<longleftrightarrow> (\<exists>\<phi>\<in>formula. \<exists>e\<in>list(A). X = {x \<in> A. sats(A, \<phi>, Cons(x,e))})"
  unfolding DPow_eq_DPow' [OF assms] DPow'_def by blast

lemma library_closed_unbounded:
  "Closed_Unbounded(Cl) \<longleftrightarrow>
     (\<forall>I. I \<noteq> 0 \<longrightarrow> (\<forall>i\<in>I. Ord(i) \<and> Cl(i)) \<longrightarrow> Cl(\<Union>(I))) \<and> (\<forall>\<alpha>. Ord(\<alpha>) \<longrightarrow> (\<exists>\<theta>. \<alpha> < \<theta> \<and> Cl(\<theta>)))"
  unfolding Closed_Unbounded_def Closed_def Unbounded_def ..

section \<open>Part 4. Audit\<close>

text \<open>Isabelle's own command \<open>thm_oracles\<close> lists every unproved step on which the given theorems depend,
  directly or indirectly. The list that it prints here is empty.\<close>

thm_oracles
  Statement_Theorem_A Statement_omega_arrow Statement_Theorem_B Statement_Theorem_B_coloring
  Statement_Theorem_B_two_colors Statement_Lemma_3_1 Statement_Lemma_3_1_for_omega Statement_Corollary_3_2
  Statement_Sharpness Statement_three_colors_on_D Statement_three_colors_again Statement_Shani_graph
  Statement_Lemma_4_1 Statement_Proposition_4_2 Statement_Corollary_4_3 Statement_Lemma_5_1 Statement_Lemma_5_2
  Statement_Theorem_5_3 Statement_Theorem_5_3_for_X Statement_WOC_implies_DC Statement_first_proof
  Statement_Corollary_5_4 Statement_HOD_q_is_an_extension Statement_Lemma_5_5 Statement_Corollary_5_6
  Statement_Lemma_6_1 Statement_Lemma_6_1_for_X Statement_Lemma_6_1_ranks Statement_Proposition_6_2
  Statement_least_inner_model Statement_Theorem_C Statement_HOD_is_an_inner_model Statement_Theorem_C_for_HOD
  Statement_Theorem_C_symmetric Statement_Proposition_6_3 Statement_HOD_in_V Statement_generic_extension
  Statement_symmetric_model Statement_Lemma_7_1 Statement_Theorem_D Statement_Theorem_D_for_elements

text \<open>The program below checks four things, and it stops with an error, so that the build fails, if one of them is
  false.

    1. Nothing in this file depends on an unproved step or on a hypothesis that is not displayed.
    2. The only axioms are the rules of classical logic with equality and the ZF axioms of extensionality,
       foundation, infinity, power set, union and replacement. Everything else that Isabelle keeps as an axiom
       is a registered definition. Isabelle's theory AC, with the axiom of choice, is not imported.
    3. Every definition of this package that occurs in Part 2 or Part 1 is spelled out in Part 1.
    4. Every notion of the library that occurs there is explained in Part 3 or is one of the elementary
       notions listed in the program.

  It then prints, for each result, the definitions of this package that the result depends on.\<close>

ML \<open>
let
  val thy = \<^theory>;
  fun check what bad =
    if null bad then writeln ("Checked: " ^ what)
    else error ("NOT TRUE: " ^ what ^ "\nExceptions: " ^ commas (sort_distinct string_ord bad));

  (* everything that is proved in this file *)
  val facts = Global_Theory.dest_thms true (Theory.parents_of thy) thy
    |> map (fn (((name, _), _), th) => (Long_Name.base_name name, Thm.transfer thy th));
  fun named start = filter (String.isPrefix start o #1) facts;
  val part1 = named "meaning_of_" and part2 = named "Statement_" and part3 = named "library_";

  (* 1. proofs *)
  val _ = check "there are no unproved steps"
    (map #1 (filter_out (fn (_, th) => null (Thm_Deps.all_oracles [th])) facts));
  val _ = check "there are no hidden hypotheses"
    (map #1 (filter_out (fn (_, th) => null (Thm.hyps_of th)) facts));

  (* 2. axioms *)
  fun names (theory_name, list) = map (Long_Name.qualify theory_name) list;
  val logic = maps names
    [("Pure", ["reflexive", "symmetric", "transitive", "combination", "abstract_rule", "equal_intr", "equal_elim"]),
     ("IFOL", ["refl", "subst", "conjI", "conjunct1", "conjunct2", "disjI1", "disjI2", "disjE", "impI", "mp",
       "FalseE", "allI", "spec", "exI", "exE", "eq_reflection", "iff_reflection"]),
     ("FOL", ["classical"])];
  val zf = names ("ZF_Base", ["extension", "foundation", "infinity", "Pow_iff", "Union_iff", "replacement"]);
  val definitions = Defs.all_specifications_of (Theory.defs_of thy) |> maps (map_filter #def o #2);
  val axioms = map #1 (Theory.all_axioms_of thy) |> subtract (op =) definitions;
  val _ = check "the only axioms are those of classical logic and the six ZF axioms"
    (subtract (op =) (logic @ zf) axioms);
  val _ = check "the theory AC is not imported"
    (filter (fn a => a = "AC") (map Context.theory_base_name (Theory.nodes_of thy)));

  (* 3. definitions *)
  val space = Consts.space_of (Sign.consts_of thy);
  fun origin c = Long_Name.qualifier (Name_Space.theory_name {long = true} space c);
  fun own c = (origin c = Long_Name.qualifier (Context.theory_long_name thy));
  fun notions t = Term.add_const_names t [];
  fun left_side th =
    (case Logic.strip_imp_concl (Thm.prop_of th) of
      \<^Const_>\<open>Trueprop for \<^Const_>\<open>iff for l _\<close>\<close> => l
    | \<^Const_>\<open>Trueprop for \<^Const_>\<open>IFOL.eq _ for l _\<close>\<close> => l
    | t => t);
  val spelled_out = part1 |> map (fn (name, th) =>
    (case filter own (notions (left_side th)) of
      [c] => (c, filter own (notions (Thm.prop_of th)))
    | _ => error ("Not a definition: " ^ name)));
  val used = distinct (op =) (maps (notions o Thm.prop_of o #2) (part1 @ part2));
  val _ = check "every definition that is used is spelled out in Part 1"
    (subtract (op =) (map #1 spelled_out) (filter own used));

  (* 4. notions of the library *)
  val explained_in_part_3 = maps names
    [("ZF_Base", ["Pi", "apply", "fst", "snd", "domain", "converse", "function"]),
     ("Perm", ["inj", "surj", "bij", "id", "comp"]), ("WF", ["wf"]), ("Order", ["well_ord"]),
     ("Ordinal", ["Ord", "Limit", "lt", "Transset"]), ("Cardinal", ["Least", "Finite"]), ("Finite", ["Fin"]),
     ("Nat", ["nat"]), ("Arith", ["add", "diff"]), ("ZF", ["iterates"]), ("CardinalArith", ["csucc"]),
     ("OrderType", ["oadd", "ordertype"]), ("Univ", ["Vfrom"]), ("Epsilon", ["eclose"]), ("List", ["list", "app"]),
     ("List", names ("list", ["Nil", "Cons"])), ("Formula", ["formula", "satisfies", "DPow"]),
     ("Normal", ["Closed_Unbounded"])];
  val elementary = maps names
    [("Pure", ["imp", "all"]), ("MetaExists", ["ex"]),
     ("IFOL", ["Trueprop", "imp", "iff", "conj", "Not", "eq", "All", "Ex"]),
     ("ZF_Base", ["Ball", "Bex", "mem", "Subset", "zero", "succ", "cons", "Pow", "Union", "Un", "Int", "Diff",
       "Collect", "RepFun", "Pair", "Sigma", "Lambda", "If"])];
  val _ = check "every notion of the library that is used is explained in Part 3 or elementary"
    (subtract (op =) (explained_in_part_3 @ elementary) (filter_out own used));
  val _ = check "Part 3 mentions every notion that it is said to explain"
    (subtract (op =) (maps (notions o Thm.prop_of o #2) part3) explained_in_part_3);

  (* the definitions that each result depends on, directly or through other definitions *)
  fun reach [] seen = rev seen
    | reach (c :: cs) seen =
        if member (op =) seen c then reach cs seen
        else reach (cs @ maps #2 (filter (fn (c', _) => c' = c) spelled_out)) (c :: seen);
  val results = distinct (op =) (map #1 part2);
  val _ = results |> List.app (fn name =>
    let val cs = maps (fn (a, th) => if a = name then filter own (notions (Thm.prop_of th)) else []) part2
    in writeln (name ^ " depends on: " ^ commas (map Long_Name.base_name (reach (distinct (op =) cs) []))) end);
in
  writeln ("Checked: " ^ string_of_int (length results) ^ " results and " ^ string_of_int (length part1) ^
    " definitions. The axioms of set theory are " ^ commas (map Long_Name.base_name zf) ^ ".")
end
\<close>

end
