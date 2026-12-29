theory Corollary_5_6
  imports Theorem_A_from_Cover
begin

text \<open>
  Corollary 5.6 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433), and the rank lemmas behind it, Lemmas 5.1
  and 5.2. Write \<omega>_1 for the first uncountable ordinal.

    In ZF + DC, for each ordinal \<gamma> \<ge> \<omega>_1, the set X = V_(\<gamma> + \<omega>_1 + 1) has a covering function.

  The result is the theorem \<open>Corollary_5_6\<close> at the end of the file. Covering functions are defined
  in Theorem_A_from_Cover.thy. Every step is proved, and the theories imported do not include the
  axiom of choice. Lemma_3_1.thy, Lemma_5_5.thy and Theorem_A_from_Cover.thy have to be in the same
  folder.

  The proof follows the paper, with these differences:

    The paper's \<mu> is called \<open>\<kappa>\<close> here, because Isabelle uses \<open>\<mu>\<close> for "the least".
    The entries of a code only have to be well-ordered sets. The paper's other conditions on a code
      are not needed.
    To show that a code belongs to X, the paper computes bounds on ranks. Here we use that V_\<delta> is
      closed under power sets, products, pairs and subsets, since \<delta> is a limit ordinal.
\<close>

section \<open>Dependent choice and what follows from it\<close>

text \<open>DC, dependent choice: if every \<open>x \<in> A\<close> is related by \<open>R\<close> to some \<open>y \<in> A\<close>, and \<open>A\<close> is not empty,
  then there is an infinite sequence in \<open>A\<close> whose successive terms are related by \<open>R\<close>.\<close>

definition DC :: o
  where "DC \<equiv> \<forall>A R. A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R) \<longrightarrow> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R)"

lemma DC_sequence:
  assumes dc: "DC" and ne: "A \<noteq> 0" and step: "\<And>x. x \<in> A \<Longrightarrow> \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R"
  shows "\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R"
proof -
  from dc have "\<forall>R. A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R) \<longrightarrow> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R)"
    unfolding DC_def ..
  then have "A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R) \<longrightarrow> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R)" ..
  moreover have "A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R)" using ne step by blast
  ultimately show ?thesis ..
qed

text \<open>Countable choice: apply DC to the finite partial choice functions.\<close>

lemma countable_choice:
  assumes dc: "DC" and ne: "\<And>n. n \<in> \<omega> \<Longrightarrow> A(n) \<noteq> 0"
  shows "\<exists>g. \<forall>n\<in>\<omega>. g`n \<in> A(n)"
proof -
  let ?U = "\<Union>n\<in>\<omega>. A(n)"
  let ?D = "{p \<in> (\<Sum>n\<in>\<omega>. n \<rightarrow> ?U). \<forall>i\<in>fst(p). snd(p)`i \<in> A(i)}"
  let ?R = "{r \<in> ?D \<times> ?D. fst(snd(r)) = succ(fst(fst(r)))}"
  have "\<langle>0,0\<rangle> \<in> ?D" by simp
  then have D0: "?D \<noteq> 0" by blast
  have step: "\<exists>q\<in>?D. \<langle>p,q\<rangle> \<in> ?R" if p: "p \<in> ?D" for p
  proof -
    from p obtain n s where e: "p = \<langle>n,s\<rangle>" and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> ?U"
      and sA: "\<forall>i\<in>n. s`i \<in> A(i)" by auto
    from ne [OF n] obtain a where a: "a \<in> A(n)" by blast
    let ?t = "cons(\<langle>n,a\<rangle>, s)"
    have nn: "n \<notin> n" by (rule mem_not_refl)
    have "?t \<in> cons(n,n) \<rightarrow> ?U" using s nn by (rule fun_extend3) (use a n in blast)
    then have t: "?t \<in> succ(n) \<rightarrow> ?U" by (simp add: succ_def)
    have "\<forall>i\<in>succ(n). ?t`i \<in> A(i)" using a sA by (auto simp: fun_extend_apply [OF s nn])
    then have q: "\<langle>succ(n), ?t\<rangle> \<in> ?D" using n t by simp
    have "\<langle>p, \<langle>succ(n), ?t\<rangle>\<rangle> \<in> ?R" using p q unfolding e by simp
    with q show ?thesis by blast
  qed
  from DC_sequence [OF dc D0 step] obtain F where F: "F \<in> \<omega> \<rightarrow> ?D"
    and FR: "\<forall>n\<in>\<omega>. \<langle>F`n, F`succ(n)\<rangle> \<in> ?R" ..
  have FD: "F`n \<in> ?D" if "n \<in> \<omega>" for n using F that by (rule apply_type)
  have long: "n \<le> fst(F`n)" if "n \<in> \<omega>" for n
    using that
  proof (induct n rule: nat_induct)
    case 0
    have "fst(F`0) \<in> \<omega>" using FD [OF nat_0I] by auto
    then show ?case by (rule nat_0_le)
  next
    case (succ n)
    then have "fst(F`succ(n)) = succ(fst(F`n))" using FR by simp
    then show ?case using succ(2) by simp
  qed
  have "\<forall>n\<in>\<omega>. (\<lambda>n\<in>\<omega>. snd(F`succ(n))`n)`n \<in> A(n)"
  proof
    fix n assume n: "n \<in> \<omega>"
    have "n \<in> fst(F`succ(n))" using long [OF nat_succI [OF n]] by (rule ltD [OF succ_leE])
    then show "(\<lambda>n\<in>\<omega>. snd(F`succ(n))`n)`n \<in> A(n)" using FD [OF nat_succI [OF n]] n by simp
  qed
  then show ?thesis ..
qed

lemma inj_imp_lepoll: "f \<in> inj(A,B) \<Longrightarrow> A \<lesssim> B"
  by (auto simp: lepoll_def)

text \<open>A sequence of countable ordinals is bounded by a countable ordinal. (\<open>csucc(\<omega>)\<close> is \<open>\<omega>\<^sub>1\<close>.)\<close>

lemma bounded_in_omega1:
  assumes dc: "DC" and f: "f \<in> \<omega> \<rightarrow> csucc(\<omega>)"
  shows "\<exists>k\<in>csucc(\<omega>). \<forall>n\<in>\<omega>. f`n \<le> k"
proof -
  have o1: "Ord(csucc(\<omega>))" using InfCard_csucc [OF InfCard_nat] by (simp add: InfCard_is_Card Card_is_Ord)
  have fo: "Ord(f`n)" if "n \<in> \<omega>" for n using Ord_in_Ord [OF o1 apply_type [OF f that]] .
  have cnt: "inj(f`n, \<omega>) \<noteq> 0" if n: "n \<in> \<omega>" for n
  proof -
    have "f`n < csucc(\<omega>)" using apply_type [OF f n] o1 by (rule ltI)
    then have "|f`n| \<le> \<omega>" using lt_csucc_iff [OF fo [OF n] Card_nat] by blast
    then have "|f`n| \<lesssim> \<omega>" by (rule le_imp_lepoll)
    moreover have "f`n \<lesssim> |f`n|" using Ord_cardinal_eqpoll [OF fo [OF n]]
      by (blast intro: eqpoll_sym eqpoll_imp_lepoll)
    ultimately have "f`n \<lesssim> \<omega>" by (blast intro: lepoll_trans)
    then show ?thesis by (auto simp: lepoll_def)
  qed
  have "\<exists>e. \<forall>n\<in>\<omega>. e`n \<in> inj(f`n, \<omega>)" using dc cnt by (rule countable_choice)
  then obtain e where e: "\<forall>n\<in>\<omega>. e`n \<in> inj(f`n, \<omega>)" ..
  let ?k = "\<Union>n\<in>\<omega>. f`n"
  have ko: "Ord(?k)" using fo by (rule Ord_UN)
  have up: "\<forall>n\<in>\<omega>. f`n \<le> ?k"
  proof
    fix n assume n: "n \<in> \<omega>"
    show "f`n \<le> ?k" using n ko fo by (intro subset_imp_le) blast+
  qed
  txt \<open>An injection of the union into \<open>\<omega> \<times> \<omega>\<close>\<close>
  let ?N = "\<lambda>a. \<mu> n. n \<in> \<omega> \<and> a \<in> f`n"
  have N: "?N(a) \<in> \<omega> \<and> a \<in> f`?N(a)" if "a \<in> ?k" for a
  proof -
    from that obtain n where n: "n \<in> \<omega> \<and> a \<in> f`n" by blast
    then have "Ord(n)" by (blast intro: nat_into_Ord)
    with n show ?thesis by (rule LeastI [where P = "\<lambda>n. n \<in> \<omega> \<and> a \<in> f`n"])
  qed
  let ?h = "\<lambda>a\<in>?k. \<langle>?N(a), (e`?N(a))`a\<rangle>"
  have eN: "e`?N(a) \<in> inj(f`?N(a), \<omega>)" if "a \<in> ?k" for a using e N [OF that] by blast
  have h: "?h \<in> inj(?k, \<omega> \<times> \<omega>)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> ?k \<rightarrow> \<omega> \<times> \<omega>"
    proof (rule lam_type)
      fix a assume a: "a \<in> ?k"
      show "\<langle>?N(a), (e`?N(a))`a\<rangle> \<in> \<omega> \<times> \<omega>"
        using N [OF a] apply_type [OF inj_is_fun [OF eN [OF a]]] by blast
    qed
    fix a c assume a: "a \<in> ?k" and c: "c \<in> ?k" and same: "?h`a = ?h`c"
    then have NN: "?N(a) = ?N(c)" and vv: "(e`?N(a))`a = (e`?N(c))`c" by simp_all
    have "(e`?N(c))`a = (e`?N(c))`c" using vv unfolding NN .
    moreover have "a \<in> f`?N(c)" using N [OF a] unfolding NN by blast
    moreover have "c \<in> f`?N(c)" using N [OF c] by blast
    ultimately show "a = c" using eN [OF c] by (blast intro: inj_apply_equality)
  qed
  have "?k \<lesssim> \<omega> \<times> \<omega>" using h by (rule inj_imp_lepoll)
  also have "\<omega> \<times> \<omega> \<lesssim> \<omega>" using InfCard_square_eqpoll [OF InfCard_nat] by (rule eqpoll_imp_lepoll)
  finally have "?k \<lesssim> \<omega>" .
  then have "|?k| \<le> |\<omega>|" using well_ord_Memrel [OF Ord_nat] by (intro well_ord_lepoll_imp_cardinal_le)
  then have "|?k| \<le> \<omega>" by (simp add: Card_nat [THEN Card_cardinal_eq])
  then have "?k < csucc(\<omega>)" using lt_csucc_iff [OF ko Card_nat] by blast
  then have "?k \<in> csucc(\<omega>)" by (rule ltD)
  with up show ?thesis by blast
qed

text \<open>A relation with no infinite descending sequence is well-founded.\<close>

lemma wf_from_DC:
  assumes dc: "DC" and no: "\<And>Z f. f \<in> \<omega> \<rightarrow> Z \<Longrightarrow> \<forall>n\<in>\<omega>. \<langle>f`succ(n), f`n\<rangle> \<in> r \<Longrightarrow> False"
  shows "wf(r)"
  unfolding wf_def
proof
  fix Z
  show "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> r \<longrightarrow> y \<notin> Z)"
  proof (rule disjCI)
    assume none: "\<not> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> r \<longrightarrow> y \<notin> Z)"
    show "Z = 0"
    proof (rule ccontr)
      assume Z: "Z \<noteq> 0"
      have "\<exists>y\<in>Z. \<langle>x,y\<rangle> \<in> converse(r)" if "x \<in> Z" for x using none that by blast
      from DC_sequence [OF dc Z this] obtain f where "f \<in> \<omega> \<rightarrow> Z"
        and "\<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> converse(r)" ..
      then show False using no by blast
    qed
  qed
qed

section \<open>The rank of a point in a well-founded relation\<close>

definition rk :: "[i,i] \<Rightarrow> i"
  where "rk(r,a) \<equiv> wfrec(r, a, \<lambda>x f. \<Union>y\<in>r-``{x}. succ(f`y))"

lemma rk_eq: assumes r: "wf(r)" shows "rk(r,a) = (\<Union>y\<in>r-``{a}. succ(rk(r,y)))"
  by (rule trans [OF def_wfrec [OF rk_def r]]) simp

lemma Ord_rk: assumes r: "wf(r)" shows "Ord(rk(r,a))"
proof (rule wf_induct_raw [OF r, where P = "\<lambda>a. Ord(rk(r,a))"])
  fix x assume IH: "\<forall>y. \<langle>y,x\<rangle> \<in> r \<longrightarrow> Ord(rk(r,y))"
  show "Ord(rk(r,x))" unfolding rk_eq [OF r, of x] using IH by (intro Ord_UN) auto
qed

lemma rk_less: assumes r: "wf(r)" and ya: "\<langle>y,a\<rangle> \<in> r" shows "rk(r,y) < rk(r,a)"
proof -
  have "rk(r,y) \<in> (\<Union>y\<in>r-``{a}. succ(rk(r,y)))" using ya by blast
  then have "rk(r,y) \<in> rk(r,a)" unfolding rk_eq [OF r, of a] .
  then show ?thesis using Ord_rk [OF r] by (rule ltI)
qed

lemma rk_above:
  assumes r: "wf(r)" and \<beta>: "\<beta> < rk(r,a)" shows "\<exists>y. \<langle>y,a\<rangle> \<in> r \<and> \<beta> \<le> rk(r,y)"
proof -
  from \<beta> have "\<beta> \<in> (\<Union>y\<in>r-``{a}. succ(rk(r,y)))" unfolding rk_eq [OF r, of a] by (rule ltD)
  then obtain y where "\<langle>y,a\<rangle> \<in> r" "\<beta> \<in> succ(rk(r,y))" by blast
  then show ?thesis using Ord_rk [OF r, of y] by (blast intro: ltI Ord_succ)
qed

lemma rk_least:
  assumes r: "wf(r)" and \<alpha>: "Ord(\<alpha>)" and all: "\<And>y. \<langle>y,a\<rangle> \<in> r \<Longrightarrow> rk(r,y) < \<alpha>" shows "rk(r,a) \<le> \<alpha>"
  unfolding rk_eq [OF r, of a] using \<alpha> all by (intro UN_least_le succ_leI) auto

lemma rk_mono:
  assumes s: "wf(s)" and rs: "r \<subseteq> s" shows "rk(r,a) \<le> rk(s,a)"
proof -
  have r: "wf(r)" using s rs by (rule wf_subset)
  show ?thesis
  proof (rule wf_induct_raw [OF r, where P = "\<lambda>a. rk(r,a) \<le> rk(s,a)"])
    fix x assume IH: "\<forall>y. \<langle>y,x\<rangle> \<in> r \<longrightarrow> rk(r,y) \<le> rk(s,y)"
    show "rk(r,x) \<le> rk(s,x)"
    proof (rule rk_least [OF r Ord_rk [OF s]])
      fix y assume y: "\<langle>y,x\<rangle> \<in> r"
      then have "rk(r,y) \<le> rk(s,y)" using IH by blast
      also have "rk(s,y) < rk(s,x)" using rk_less [OF s] subsetD [OF rs y] by blast
      finally show "rk(r,y) < rk(s,x)" .
    qed
  qed
qed

section \<open>Ranks modulo bounded sets\<close>

text \<open>\<open>A \<subseteq> \<kappa>\<close> is unbounded in \<open>\<kappa>\<close>.\<close>

definition unbounded_in :: "[i,i] \<Rightarrow> o"
  where "unbounded_in(\<kappa>,A) \<equiv> A \<subseteq> \<kappa> \<and> (\<forall>j\<in>\<kappa>. \<exists>i\<in>A. j \<le> i)"

text \<open>The relation \<open>g <\<^sub>A f\<close> on functions from \<open>\<kappa>\<close> to \<open>\<theta>\<close>: \<open>g(i) < f(i)\<close> for all sufficiently large
  \<open>i \<in> A\<close>\<close>

definition less_mod :: "[i,i,i] \<Rightarrow> i"
  where "less_mod(\<kappa>,\<theta>,A) \<equiv>
    {p \<in> (\<kappa> \<rightarrow> \<theta>) \<times> (\<kappa> \<rightarrow> \<theta>). \<exists>j\<in>\<kappa>. \<forall>i\<in>A. j \<le> i \<longrightarrow> fst(p)`i < snd(p)`i}"

text \<open>The rank \<open>r\<^sub>A(f)\<close> of \<open>f\<close> in this relation\<close>

definition rank_on :: "[i,i,i,i] \<Rightarrow> i"
  where "rank_on(\<kappa>,\<theta>,A,f) \<equiv> rk(less_mod(\<kappa>,\<theta>,A), f)"

text \<open>The set \<open>E\<^sub>f\<close> of unbounded \<open>A \<subseteq> \<kappa>\<close> with \<open>r\<^sub>A(f) = r\<^sub>\<kappa>(f)\<close>\<close>

definition full_rank_sets :: "[i,i,i] \<Rightarrow> i"
  where "full_rank_sets(\<kappa>,\<theta>,f) \<equiv>
    {A \<in> Pow(\<kappa>). unbounded_in(\<kappa>,A) \<and> rank_on(\<kappa>,\<theta>,A,f) = rank_on(\<kappa>,\<theta>,\<kappa>,f)}"

lemma less_modI:
  "g \<in> \<kappa> \<rightarrow> \<theta> \<Longrightarrow> f \<in> \<kappa> \<rightarrow> \<theta> \<Longrightarrow> j \<in> \<kappa> \<Longrightarrow> (\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> g`i < f`i) \<Longrightarrow> \<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)"
  unfolding less_mod_def by simp blast

lemma less_modD:
  assumes "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)"
  shows "g \<in> \<kappa> \<rightarrow> \<theta>" "f \<in> \<kappa> \<rightarrow> \<theta>" "\<exists>j\<in>\<kappa>. \<forall>i\<in>A. j \<le> i \<longrightarrow> g`i < f`i"
  using assms by (simp_all add: less_mod_def)

text \<open>
  Assume DC. Let \<open>\<kappa>\<close> (the paper's \<open>\<mu>\<close>) be a limit ordinal in which every sequence of length \<open>\<omega>\<close> is bounded, such as
  \<open>\<omega>\<^sub>1\<close>, and let \<open>\<theta>\<close> be a nonzero ordinal.
\<close>

locale rank_setup =
  fixes \<kappa> \<theta> :: i
  assumes dc: "DC"
    and lim: "Limit(\<kappa>)"
    and bnd: "f \<in> \<omega> \<rightarrow> \<kappa> \<Longrightarrow> \<exists>k\<in>\<kappa>. \<forall>n\<in>\<omega>. f`n \<le> k"
    and Ord_\<theta>: "Ord(\<theta>)"
    and \<theta>0: "0 \<in> \<theta>"
begin

lemma Ord_\<kappa>: "Ord(\<kappa>)"
  using lim by (rule Limit_is_Ord)

lemma max_in: assumes "j \<in> \<kappa>" "k \<in> \<kappa>" shows "j \<union> k \<in> \<kappa>" "j \<le> j \<union> k" "k \<le> j \<union> k"
proof -
  have o: "Ord(j)" "Ord(k)" using Ord_in_Ord [OF Ord_\<kappa>] assms by blast+
  show "j \<union> k \<in> \<kappa>" using ltI [OF assms(1) Ord_\<kappa>] ltI [OF assms(2) Ord_\<kappa>] by (rule ltD [OF Un_least_lt])
  show "j \<le> j \<union> k" using o by (rule Un_upper1_le)
  show "k \<le> j \<union> k" using o by (rule Un_upper2_le)
qed

text \<open>Along an infinite descending sequence, countably many thresholds would have a common bound
  \<open>k\<close>. At any \<open>i \<in> A\<close> with \<open>k \<le> i\<close> the values would be an infinite descending sequence of
  ordinals.\<close>

lemma wf_less_mod: assumes A: "unbounded_in(\<kappa>,A)" shows "wf(less_mod(\<kappa>,\<theta>,A))"
proof (rule wf_from_DC [OF dc])
  fix Z f assume "f \<in> \<omega> \<rightarrow> Z" and desc: "\<forall>n\<in>\<omega>. \<langle>f`succ(n), f`n\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)"
  let ?P = "\<lambda>n j. j \<in> \<kappa> \<and> (\<forall>i\<in>A. j \<le> i \<longrightarrow> f`succ(n)`i < f`n`i)"
  let ?J = "\<lambda>n\<in>\<omega>. \<mu> j. ?P(n,j)"
  have J: "?P(n, ?J`n)" if n: "n \<in> \<omega>" for n
  proof -
    from desc n have "\<langle>f`succ(n), f`n\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)" ..
    from less_modD(3) [OF this] obtain j where j: "?P(n,j)" by blast
    then have "Ord(j)" using Ord_in_Ord [OF Ord_\<kappa>] by blast
    with j have "?P(n, \<mu> j. ?P(n,j))" by (rule LeastI [where P = "\<lambda>j. ?P(n,j)"])
    then show ?thesis using n by simp
  qed
  have "?J \<in> \<omega> \<rightarrow> \<kappa>" by (rule lam_type) (use J in simp)
  from bnd [OF this] obtain k where k: "k \<in> \<kappa>" and Jk: "\<forall>n\<in>\<omega>. ?J`n \<le> k" ..
  from A k obtain i where i: "i \<in> A" and ki: "k \<le> i" unfolding unbounded_in_def by blast
  have down: "f`succ(n)`i < f`n`i" if n: "n \<in> \<omega>" for n
  proof -
    have "?J`n \<le> i" using bspec [OF Jk n] ki by (rule le_trans)
    then show ?thesis using J [OF n] i by blast
  qed
  let ?m = "\<mu> a. \<exists>n\<in>\<omega>. a = f`n`i"
  have "\<exists>n\<in>\<omega>. f`0`i = f`n`i" using nat_0I by blast
  moreover have "Ord(f`0`i)" using down [OF nat_0I] by (rule lt_Ord2)
  ultimately have "\<exists>n\<in>\<omega>. ?m = f`n`i" by (rule LeastI [where P = "\<lambda>a. \<exists>n\<in>\<omega>. a = f`n`i"])
  then obtain n where n: "n \<in> \<omega>" and m: "?m = f`n`i" ..
  have "\<exists>k\<in>\<omega>. f`succ(n)`i = f`k`i" using n by blast
  moreover have "f`succ(n)`i < ?m" unfolding m using n by (rule down)
  ultimately show False by (rule less_LeastE [where P = "\<lambda>a. \<exists>n\<in>\<omega>. a = f`n`i"])
qed

lemma Ord_rank_on: "unbounded_in(\<kappa>,A) \<Longrightarrow> Ord(rank_on(\<kappa>,\<theta>,A,f))"
  unfolding rank_on_def by (rule Ord_rk [OF wf_less_mod])

lemma rank_on_less:
  "unbounded_in(\<kappa>,A) \<Longrightarrow> \<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A) \<Longrightarrow> rank_on(\<kappa>,\<theta>,A,g) < rank_on(\<kappa>,\<theta>,A,f)"
  unfolding rank_on_def by (rule rk_less [OF wf_less_mod])

lemma unbounded_all: "unbounded_in(\<kappa>,\<kappa>)"
  unfolding unbounded_in_def using Ord_in_Ord [OF Ord_\<kappa>] by (auto intro: le_refl)

lemma unbounded_Un: "unbounded_in(\<kappa>,A) \<Longrightarrow> unbounded_in(\<kappa>,B) \<Longrightarrow> unbounded_in(\<kappa>,A \<union> B)"
  unfolding unbounded_in_def by blast

text \<open>The rank depends only on the values of \<open>f\<close> at the large members of \<open>A\<close>, \<dots>\<close>

lemma rank_on_agree:
  assumes f: "f \<in> \<kappa> \<rightarrow> \<theta>" and g: "g \<in> \<kappa> \<rightarrow> \<theta>" and A: "unbounded_in(\<kappa>,A)"
    and j: "j \<in> \<kappa>" and same: "\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> f`i = g`i"
  shows "rank_on(\<kappa>,\<theta>,A,f) = rank_on(\<kappa>,\<theta>,A,g)"
proof -
  have *: "\<langle>h,g'\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)"
    if h: "\<langle>h,f'\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)" and g': "g' \<in> \<kappa> \<rightarrow> \<theta>"
      and same': "\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> f'`i = g'`i" for h f' g'
  proof -
    from less_modD(3) [OF h] obtain k where k: "k \<in> \<kappa>" and l: "\<forall>i\<in>A. k \<le> i \<longrightarrow> h`i < f'`i" ..
    show ?thesis
    proof (rule less_modI [OF less_modD(1) [OF h] g' max_in(1) [OF j k]])
      fix i assume i: "i \<in> A" and le: "j \<union> k \<le> i"
      have ji: "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      then have "h`i < f'`i" using l i by blast
      then show "h`i < g'`i" unfolding same' [OF i ji] .
    qed
  qed
  have "less_mod(\<kappa>,\<theta>,A)-``{f} = less_mod(\<kappa>,\<theta>,A)-``{g}"
  proof (rule equalityI; rule subsetI)
    fix h assume "h \<in> less_mod(\<kappa>,\<theta>,A)-``{f}"
    then have "\<langle>h,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)" by blast
    from * [OF this g same] show "h \<in> less_mod(\<kappa>,\<theta>,A)-``{g}" by blast
  next
    fix h assume "h \<in> less_mod(\<kappa>,\<theta>,A)-``{g}"
    then have "\<langle>h,g\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)" by blast
    from * [OF this f same [symmetric]] show "h \<in> less_mod(\<kappa>,\<theta>,A)-``{f}" by blast
  qed
  then show ?thesis unfolding rank_on_def
    by (simp add: rk_eq [OF wf_less_mod [OF A], of f] rk_eq [OF wf_less_mod [OF A], of g])
qed

text \<open>\<dots> and changing \<open>A\<close> by a bounded set has no effect.\<close>

lemma less_mod_tail:
  assumes j: "j \<in> \<kappa>" and A: "A \<subseteq> \<kappa>" and B: "B \<subseteq> \<kappa>" and same: "\<And>i. i \<in> \<kappa> \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> A \<longleftrightarrow> i \<in> B"
  shows "less_mod(\<kappa>,\<theta>,A) = less_mod(\<kappa>,\<theta>,B)"
proof -
  have *: "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,B')"
    if gf: "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A')" and B': "B' \<subseteq> \<kappa>"
      and sub: "\<And>i. i \<in> B' \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> A'" for g f A' B'
  proof -
    from less_modD(3) [OF gf] obtain k where k: "k \<in> \<kappa>" and l: "\<forall>i\<in>A'. k \<le> i \<longrightarrow> g`i < f`i" ..
    show ?thesis
    proof (rule less_modI [OF less_modD(1,2) [OF gf] max_in(1) [OF j k]])
      fix i assume i: "i \<in> B'" and le: "j \<union> k \<le> i"
      have "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      with i have "i \<in> A'" by (rule sub)
      moreover have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      ultimately show "g`i < f`i" using l by blast
    qed
  qed
  have rel: "less_mod(\<kappa>,\<theta>,C) \<subseteq> (\<kappa> \<rightarrow> \<theta>) \<times> (\<kappa> \<rightarrow> \<theta>)" for C unfolding less_mod_def by blast
  show ?thesis
  proof (rule equalityI; rule subsetI)
    fix p assume p: "p \<in> less_mod(\<kappa>,\<theta>,A)"
    then obtain g f where e: "p = \<langle>g,f\<rangle>" using rel by blast
    show "p \<in> less_mod(\<kappa>,\<theta>,B)" using p unfolding e
      by (rule *) (use B same in blast)+
  next
    fix p assume p: "p \<in> less_mod(\<kappa>,\<theta>,B)"
    then obtain g f where e: "p = \<langle>g,f\<rangle>" using rel by blast
    show "p \<in> less_mod(\<kappa>,\<theta>,A)" using p unfolding e
      by (rule *) (use A same in blast)+
  qed
qed

text \<open>Lemma 5.1. The minimum of two ordinals is their intersection.\<close>

lemma rank_on_mono:
  assumes A: "unbounded_in(\<kappa>,A)" and B: "unbounded_in(\<kappa>,B)" and AB: "A \<subseteq> B"
  shows "rank_on(\<kappa>,\<theta>,B,f) \<le> rank_on(\<kappa>,\<theta>,A,f)"
  unfolding rank_on_def
proof (rule rk_mono [OF wf_less_mod [OF A]])
  show "less_mod(\<kappa>,\<theta>,B) \<subseteq> less_mod(\<kappa>,\<theta>,A)" unfolding less_mod_def using AB by blast
qed

lemma rank_on_Un_ge:
  assumes A: "unbounded_in(\<kappa>,A)" and B: "unbounded_in(\<kappa>,B)" and dis: "A \<inter> B = 0" and \<alpha>: "Ord(\<alpha>)"
  shows "\<forall>f \<in> \<kappa> \<rightarrow> \<theta>. \<alpha> \<le> rank_on(\<kappa>,\<theta>,A,f) \<longrightarrow> \<alpha> \<le> rank_on(\<kappa>,\<theta>,B,f) \<longrightarrow> \<alpha> \<le> rank_on(\<kappa>,\<theta>,A \<union> B,f)"
  using \<alpha>
proof (induct \<alpha> rule: trans_induct)
  case (step \<alpha>)
  note AB = unbounded_Un [OF A B]
  show ?case
  proof (intro ballI impI)
    fix f assume f: "f \<in> \<kappa> \<rightarrow> \<theta>" and fA: "\<alpha> \<le> rank_on(\<kappa>,\<theta>,A,f)" and fB: "\<alpha> \<le> rank_on(\<kappa>,\<theta>,B,f)"
    show "\<alpha> \<le> rank_on(\<kappa>,\<theta>,A \<union> B,f)"
    proof (rule all_lt_imp_le [OF Ord_rank_on [OF AB] step(1)])
      fix \<beta> assume \<beta>: "\<beta> < \<alpha>"
      from \<beta> fA have "\<beta> < rank_on(\<kappa>,\<theta>,A,f)" by (rule lt_trans2)
      from rk_above [OF wf_less_mod [OF A] this [unfolded rank_on_def]]
      obtain g where g: "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A)" and g\<beta>: "\<beta> \<le> rank_on(\<kappa>,\<theta>,A,g)"
        unfolding rank_on_def by blast
      from \<beta> fB have "\<beta> < rank_on(\<kappa>,\<theta>,B,f)" by (rule lt_trans2)
      from rk_above [OF wf_less_mod [OF B] this [unfolded rank_on_def]]
      obtain h where h: "\<langle>h,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,B)" and h\<beta>: "\<beta> \<le> rank_on(\<kappa>,\<theta>,B,h)"
        unfolding rank_on_def by blast
      note gt = less_modD(1) [OF g] and ht = less_modD(1) [OF h]
      txt \<open>\<open>k\<close> is \<open>g\<close> on \<open>A\<close>, \<open>h\<close> on \<open>B\<close>, and zero elsewhere.\<close>
      let ?k = "\<lambda>i\<in>\<kappa>. if i \<in> A then g`i else if i \<in> B then h`i else 0"
      have kt: "?k \<in> \<kappa> \<rightarrow> \<theta>" using apply_type [OF gt] apply_type [OF ht] \<theta>0 by (intro lam_type) simp
      have subA: "A \<subseteq> \<kappa>" and subB: "B \<subseteq> \<kappa>" using A B by (simp_all add: unbounded_in_def)
      have j0: "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
      have kA: "?k`i = g`i" if "i \<in> A" for i using that subA by (simp add: subsetD)
      have kB: "?k`i = h`i" if i: "i \<in> B" for i
      proof -
        have "i \<notin> A" using i dis by blast
        then show ?thesis using i subB by (simp add: subsetD)
      qed
      have "\<beta> \<le> rank_on(\<kappa>,\<theta>,A,?k)" using g\<beta> rank_on_agree [OF kt gt A j0 kA] by simp
      moreover have "\<beta> \<le> rank_on(\<kappa>,\<theta>,B,?k)" using h\<beta> rank_on_agree [OF kt ht B j0 kB] by simp
      ultimately have "\<beta> \<le> rank_on(\<kappa>,\<theta>,A \<union> B,?k)" using step(2) [OF ltD [OF \<beta>]] kt by blast
      also have "rank_on(\<kappa>,\<theta>,A \<union> B,?k) < rank_on(\<kappa>,\<theta>,A \<union> B,f)"
      proof (rule rank_on_less [OF AB])
        from less_modD(3) [OF g] obtain a where a: "a \<in> \<kappa>" and la: "\<forall>i\<in>A. a \<le> i \<longrightarrow> g`i < f`i" ..
        from less_modD(3) [OF h] obtain b where b: "b \<in> \<kappa>" and lb: "\<forall>i\<in>B. b \<le> i \<longrightarrow> h`i < f`i" ..
        show "\<langle>?k,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,A \<union> B)"
        proof (rule less_modI [OF kt f max_in(1) [OF a b]])
          fix i assume i: "i \<in> A \<union> B" and le: "a \<union> b \<le> i"
          have ai: "a \<le> i" using max_in(2) [OF a b] le by (rule le_trans)
          have bi: "b \<le> i" using max_in(3) [OF a b] le by (rule le_trans)
          from i show "?k`i < f`i"
          proof
            assume "i \<in> A" then show ?thesis unfolding kA [OF \<open>i \<in> A\<close>] using la ai by blast
          next
            assume "i \<in> B" then show ?thesis unfolding kB [OF \<open>i \<in> B\<close>] using lb bi by blast
          qed
        qed
      qed
      finally show "\<beta> < rank_on(\<kappa>,\<theta>,A \<union> B,f)" .
    qed
  qed
qed

lemma Lemma_5_1:
  assumes A: "unbounded_in(\<kappa>,A)" and B: "unbounded_in(\<kappa>,B)" and dis: "A \<inter> B = 0" and f: "f \<in> \<kappa> \<rightarrow> \<theta>"
  shows "rank_on(\<kappa>,\<theta>,A \<union> B,f) = rank_on(\<kappa>,\<theta>,A,f) \<inter> rank_on(\<kappa>,\<theta>,B,f)"
proof -
  let ?a = "rank_on(\<kappa>,\<theta>,A,f)" and ?b = "rank_on(\<kappa>,\<theta>,B,f)" and ?c = "rank_on(\<kappa>,\<theta>,A \<union> B,f)"
  note AB = unbounded_Un [OF A B]
  have o: "Ord(?a)" "Ord(?b)" "Ord(?c)" using A B AB by (simp_all add: Ord_rank_on)
  have ca: "?c \<le> ?a" by (rule rank_on_mono [OF A AB]) blast
  have cb: "?c \<le> ?b" by (rule rank_on_mono [OF B AB]) blast
  have ge: "?a \<le> ?c" if "?a \<le> ?b" using rank_on_Un_ge [OF A B dis o(1)] f that o(1) by simp
  have ge': "?b \<le> ?c" if "?b \<le> ?a" using rank_on_Un_ge [OF A B dis o(2)] f that o(2) by simp
  from o(1,2) show ?thesis
  proof (rule Ord_linear_le)
    assume ab: "?a \<le> ?b"
    have "?c = ?a" using ca ge [OF ab] by (rule le_anti_sym)
    moreover have "?a \<inter> ?b = ?a" using le_imp_subset [OF ab] by blast
    ultimately show ?thesis by simp
  next
    assume ba: "?b \<le> ?a"
    have "?c = ?b" using cb ge' [OF ba] by (rule le_anti_sym)
    moreover have "?a \<inter> ?b = ?b" using le_imp_subset [OF ba] by blast
    ultimately show ?thesis by simp
  qed
qed

text \<open>Lemma 5.2. If \<open>f\<close> and \<open>g\<close> have the same rank and \<open>E\<^sub>f = E\<^sub>g\<close>, they agree on an unbounded set.\<close>

lemma Lemma_5_2:
  assumes f: "f \<in> \<kappa> \<rightarrow> \<theta>" and g: "g \<in> \<kappa> \<rightarrow> \<theta>"
    and rk: "rank_on(\<kappa>,\<theta>,\<kappa>,f) = rank_on(\<kappa>,\<theta>,\<kappa>,g)"
    and E: "full_rank_sets(\<kappa>,\<theta>,f) = full_rank_sets(\<kappa>,\<theta>,g)"
  shows "unbounded_in(\<kappa>, {i\<in>\<kappa>. f`i = g`i})"
proof (rule ccontr)
  assume "\<not> unbounded_in(\<kappa>, {i\<in>\<kappa>. f`i = g`i})"
  then obtain j where j: "j \<in> \<kappa>" and none: "\<forall>i\<in>{i\<in>\<kappa>. f`i = g`i}. \<not> j \<le> i"
    unfolding unbounded_in_def by blast
  let ?A = "{i\<in>\<kappa>. f`i < g`i}" and ?B = "{i\<in>\<kappa>. g`i < f`i}"
  have split: "i \<in> ?A \<or> i \<in> ?B" if i: "i \<in> \<kappa>" and ji: "j \<le> i" for i
  proof -
    have o: "Ord(f`i)" "Ord(g`i)" using Ord_in_Ord [OF Ord_\<theta>] apply_type [OF f i] apply_type [OF g i] by blast+
    have "f`i \<noteq> g`i" using none i ji by blast
    with o i show ?thesis by (blast elim: Ord_linear_lt)
  qed
  have fgA: "\<langle>f,g\<rangle> \<in> less_mod(\<kappa>,\<theta>,?A)" using f g j by (rule less_modI) blast
  have gfB: "\<langle>g,f\<rangle> \<in> less_mod(\<kappa>,\<theta>,?B)" using g f j by (rule less_modI) blast
  txt \<open>If \<open>A\<close> is bounded, \<open>B\<close> contains a tail of \<open>\<kappa>\<close>, and conversely.\<close>
  have tail: "unbounded_in(\<kappa>,D) \<and> less_mod(\<kappa>,\<theta>,D) = less_mod(\<kappa>,\<theta>,\<kappa>)"
    if D: "D \<subseteq> \<kappa>" and nC: "\<not> unbounded_in(\<kappa>,C)" and C: "C \<subseteq> \<kappa>"
      and CD: "\<And>i. i \<in> \<kappa> \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> C \<or> i \<in> D" for C D
  proof -
    from nC C obtain k where k: "k \<in> \<kappa>" and noC: "\<forall>i\<in>C. \<not> k \<le> i" unfolding unbounded_in_def by blast
    have inD: "i \<in> D" if i: "i \<in> \<kappa>" and le: "j \<union> k \<le> i" for i
    proof -
      have "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      moreover have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      ultimately show ?thesis using CD [OF i] noC by blast
    qed
    have "unbounded_in(\<kappa>,D)" unfolding unbounded_in_def
    proof (intro conjI ballI D)
      fix m assume m: "m \<in> \<kappa>"
      note jk = max_in(1) [OF j k]
      have "m \<union> (j \<union> k) \<in> D" using max_in(1,3) [OF m jk] by (rule inD)
      then show "\<exists>i\<in>D. m \<le> i" using max_in(2) [OF m jk] by blast
    qed
    moreover have "less_mod(\<kappa>,\<theta>,D) = less_mod(\<kappa>,\<theta>,\<kappa>)"
      by (rule less_mod_tail [OF max_in(1) [OF j k] D subset_refl]) (use inD in blast)
    ultimately show ?thesis ..
  qed
  show False
  proof (cases "unbounded_in(\<kappa>,?A)")
    case False
    then have B: "unbounded_in(\<kappa>,?B)" and e: "less_mod(\<kappa>,\<theta>,?B) = less_mod(\<kappa>,\<theta>,\<kappa>)"
      using tail [of ?B ?A] split by blast+
    from rank_on_less [OF B gfB] show False unfolding rank_on_def e using rk by (auto simp: rank_on_def)
  next
    case A: True
    show False
    proof (cases "unbounded_in(\<kappa>,?B)")
      case False
      then have e: "less_mod(\<kappa>,\<theta>,?A) = less_mod(\<kappa>,\<theta>,\<kappa>)" using tail [of ?A ?B] split by blast
      from rank_on_less [OF A fgA] show False unfolding rank_on_def e using rk by (auto simp: rank_on_def)
    next
      case B: True
      have dis: "?A \<inter> ?B = 0" by (blast elim: lt_asym)
      have "less_mod(\<kappa>,\<theta>,?A \<union> ?B) = less_mod(\<kappa>,\<theta>,\<kappa>)"
        by (rule less_mod_tail [OF j]) (use split in blast)+
      then have m: "rank_on(\<kappa>,\<theta>,\<kappa>,f) = rank_on(\<kappa>,\<theta>,?A,f) \<inter> rank_on(\<kappa>,\<theta>,?B,f)"
        using Lemma_5_1 [OF A B dis f] by (simp add: rank_on_def)
      have oA: "Ord(rank_on(\<kappa>,\<theta>,?A,f))" and oB: "Ord(rank_on(\<kappa>,\<theta>,?B,f))"
        using A B by (simp_all add: Ord_rank_on)
      from oA oB show False
      proof (rule Ord_linear_le)
        assume "rank_on(\<kappa>,\<theta>,?A,f) \<le> rank_on(\<kappa>,\<theta>,?B,f)"
        then have full: "rank_on(\<kappa>,\<theta>,?A,f) = rank_on(\<kappa>,\<theta>,\<kappa>,f)" unfolding m by (blast dest: le_imp_subset)
        then have "?A \<in> full_rank_sets(\<kappa>,\<theta>,f)" using A by (simp add: full_rank_sets_def Collect_subset)
        then have "rank_on(\<kappa>,\<theta>,?A,g) = rank_on(\<kappa>,\<theta>,\<kappa>,g)" unfolding E by (simp add: full_rank_sets_def)
        then have "rank_on(\<kappa>,\<theta>,?A,f) = rank_on(\<kappa>,\<theta>,?A,g)" using full rk by simp
        then show False using rank_on_less [OF A fgA] by (simp add: lt_not_refl)
      next
        assume "rank_on(\<kappa>,\<theta>,?B,f) \<le> rank_on(\<kappa>,\<theta>,?A,f)"
        then have full: "rank_on(\<kappa>,\<theta>,?B,f) = rank_on(\<kappa>,\<theta>,\<kappa>,f)" unfolding m by (blast dest: le_imp_subset)
        then have "?B \<in> full_rank_sets(\<kappa>,\<theta>,f)" using B by (simp add: full_rank_sets_def Collect_subset)
        then have "rank_on(\<kappa>,\<theta>,?B,g) = rank_on(\<kappa>,\<theta>,\<kappa>,g)" unfolding E by (simp add: full_rank_sets_def)
        then have "rank_on(\<kappa>,\<theta>,?B,f) = rank_on(\<kappa>,\<theta>,?B,g)" using full rk by simp
        then show False using rank_on_less [OF B gfB] by (simp add: lt_not_refl)
      qed
    qed
  qed
qed

end

section \<open>The order of first occurrence\<close>

text \<open>If \<open>W\<close> is well-ordered by \<open>s\<close>, the set \<open>{h(z). z \<in> W}\<close> is well-ordered by first occurrence.\<close>

definition first_occ :: "[i,i,i\<Rightarrow>i] \<Rightarrow> i"
  where "first_occ(W,s,h) \<equiv>
    rvimage({h(z). z \<in> W}, \<lambda>a\<in>{h(z). z \<in> W}. THE z. first(z, {z\<in>W. h(z) = a}, s), s)"

lemma first_occ_wo:
  assumes s: "well_ord(W,s)" shows "well_ord({h(z). z \<in> W}, first_occ(W,s,h))"
  unfolding first_occ_def
proof (rule well_ord_rvimage [OF _ s])
  let ?A = "{h(z). z \<in> W}"
  let ?m = "\<lambda>a\<in>?A. THE z. first(z, {z\<in>W. h(z) = a}, s)"
  have m: "?m`a \<in> W \<and> h(?m`a) = a" if a: "a \<in> ?A" for a
  proof -
    have "{z\<in>W. h(z) = a} \<noteq> 0" using a by blast
    then have "(THE z. first(z, {z\<in>W. h(z) = a}, s)) \<in> {z\<in>W. h(z) = a}"
      by (intro the_first_in [OF s]) blast+
    then show ?thesis using a by simp
  qed
  show "?m \<in> inj(?A, W)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?m \<in> ?A \<rightarrow> W" by (rule lam_type) (use m in simp)
    fix a c assume a: "a \<in> ?A" and c: "c \<in> ?A" and e: "?m`a = ?m`c"
    from m [OF a] have "h(?m`a) = a" ..
    then have "h(?m`c) = a" unfolding e .
    moreover from m [OF c] have "h(?m`c) = c" ..
    ultimately show "a = c" by (rule trans [OF sym])
  qed
qed

lemma first_occ_sub: "first_occ(W,s,h) \<subseteq> {h(z). z \<in> W} \<times> {h(z). z \<in> W}"
  unfolding first_occ_def rvimage_def by blast

section \<open>Codes and covers\<close>

text \<open>
  Assume DC. Fix \<open>\<kappa>\<close> as above, containing \<open>\<omega>\<close>, and an ordinal \<open>\<gamma> \<ge> \<kappa>\<close>. Put \<open>\<delta> = \<gamma> + \<kappa>\<close>, \<open>X = V\<^sub>(\<^sub>\<delta>\<^sub>+\<^sub>1\<^sub>)\<close> and
  \<open>Z = X \<times> (\<omega> \<rightarrow> \<omega>)\<close>.
\<close>

locale cover_construction =
  fixes \<kappa> \<gamma> :: i
  assumes dc: "DC"
    and lim: "Limit(\<kappa>)"
    and bnd: "f \<in> \<omega> \<rightarrow> \<kappa> \<Longrightarrow> \<exists>k\<in>\<kappa>. \<forall>n\<in>\<omega>. f`n \<le> k"
    and \<omega>\<kappa>: "\<omega> \<in> \<kappa>"
    and \<kappa>\<gamma>: "\<kappa> \<le> \<gamma>"
begin

abbreviation \<delta> :: i where "\<delta> \<equiv> \<gamma> ++ \<kappa>"
abbreviation X :: i where "X \<equiv> Vset(succ(\<delta>))"
abbreviation Z :: i where "Z \<equiv> X \<times> (\<omega> \<rightarrow> \<omega>)"

text \<open>\<open>\<pi>\<^sub>i(x,d) = (x \<inter> V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>i\<^sub>), d)\<close>\<close>

definition proj :: "[i,i] \<Rightarrow> i"
  where "proj(i,z) \<equiv> \<langle>fst(z) \<inter> Vset(\<gamma> ++ i), snd(z)\<rangle>"

text \<open>
  A code \<open>u\<close> assigns to each \<open>i < \<kappa>\<close> a well-ordered set \<open>L\<^sub>i\<close>, and to \<open>\<kappa>\<close> a well-ordered set \<open>L\<^sup>*\<close>.
  Each is given as a pair \<open>(field, strict order)\<close>.
\<close>

definition fld :: "[i,i] \<Rightarrow> i"
  where "fld(u,i) \<equiv> fst(u`i)"

definition rel :: "[i,i] \<Rightarrow> i"
  where "rel(u,i) \<equiv> snd(u`i)"

definition code :: "i \<Rightarrow> o"
  where "code(u) \<equiv> \<forall>i\<in>succ(\<kappa>). well_ord(fld(u,i), rel(u,i))"

text \<open>\<open>\<theta>\<close>, an ordinal above all the order types; the function \<open>f\<^sub>z\<close>, giving the position of \<open>\<pi>\<^sub>i(z)\<close> in
  \<open>L\<^sub>i\<close>; its rank \<open>\<rho>\<^sub>z\<close>; and the set \<open>E\<^sub>z\<close>\<close>

definition height :: "i \<Rightarrow> i"
  where "height(u) \<equiv> succ(\<Union>i\<in>\<kappa>. ordertype(fld(u,i), rel(u,i)))"

definition pos :: "[i,i] \<Rightarrow> i"
  where "pos(u,z) \<equiv> \<lambda>i\<in>\<kappa>. ordermap(fld(u,i), rel(u,i))`proj(i,z)"

definition rnk :: "[i,i] \<Rightarrow> i"
  where "rnk(u,z) \<equiv> rank_on(\<kappa>, height(u), \<kappa>, pos(u,z))"

definition sets :: "[i,i] \<Rightarrow> i"
  where "sets(u,z) \<equiv> full_rank_sets(\<kappa>, height(u), pos(u,z))"

text \<open>The set \<open>C\<^sub>u\<close>, ordered first by \<open>\<rho>\<^sub>z\<close> and then by the position of \<open>E\<^sub>z\<close> in \<open>L\<^sup>*\<close>\<close>

definition cov :: "i \<Rightarrow> i"
  where "cov(u) \<equiv> if code(u)
    then {z \<in> Z. (\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)) \<and> sets(u,z) \<in> fld(u,\<kappa>)} else 0"

definition bound :: "i \<Rightarrow> i"
  where "bound(u) \<equiv> \<Union>z\<in>cov(u). succ(rnk(u,z))"

definition key :: "i \<Rightarrow> i"
  where "key(u) \<equiv> \<lambda>z\<in>cov(u). \<langle>rnk(u,z), sets(u,z)\<rangle>"

definition cov_order :: "i \<Rightarrow> i"
  where "cov_order(u) \<equiv>
    rvimage(cov(u), key(u), rmult(bound(u), Memrel(bound(u)), fld(u,\<kappa>), rel(u,\<kappa>)))"

lemma ords: "Ord(\<kappa>)" "Ord(\<gamma>)" "Ord(\<delta>)"
  using Limit_is_Ord [OF lim] le_Ord2 [OF \<kappa>\<gamma>] by simp_all

lemma Limit_\<delta>: "Limit(\<delta>)"
  using ords(2) lim by (rule oadd_LimitI)

lemma X_eq: "X = Pow(Vset(\<delta>))"
  by (rule Vset_succ)

lemma \<kappa>\<delta>: "\<kappa> < \<delta>"
proof -
  have "\<gamma> < \<delta>" using ords(2) Limit_has_0 [OF lim] by (rule oadd_lt_self)
  with \<kappa>\<gamma> show ?thesis by (rule lt_trans1)
qed

lemma V_step: assumes "i \<le> j" shows "Vset(\<gamma> ++ i) \<subseteq> Vset(\<gamma> ++ j)"
proof -
  have "\<gamma> ++ i \<le> \<gamma> ++ j" using le_refl [OF ords(2)] assms by (rule oadd_le_mono)
  then have "\<gamma> ++ i \<subseteq> \<gamma> ++ j" by (rule le_imp_subset)
  with subset_refl show ?thesis by (rule Vfrom_mono)
qed

lemma V_union: assumes a: "a \<in> Vset(\<delta>)" shows "\<exists>i\<in>\<kappa>. a \<in> Vset(\<gamma> ++ i)"
proof -
  obtain \<beta> where \<beta>: "\<beta> < \<delta>" and a\<beta>: "a \<in> Vset(\<beta>)"
    by (rule Limit_VfromE [OF a Limit_\<delta>]) blast
  from lt_oadd_disj [OF \<beta>] show ?thesis
  proof
    assume "\<beta> < \<gamma>"
    then have "\<beta> \<subseteq> \<gamma> ++ 0" using ords(2) by (simp add: le_imp_subset leI)
    with subset_refl have "Vset(\<beta>) \<subseteq> Vset(\<gamma> ++ 0)" by (rule Vfrom_mono)
    moreover have "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
    ultimately show ?thesis using a\<beta> by blast
  next
    assume "\<exists>l\<in>\<kappa>. \<beta> = \<gamma> ++ l"
    then show ?thesis using a\<beta> by blast
  qed
qed

text \<open>Distinct pairs have distinct projections from some point on.\<close>

lemma proj_distinct:
  assumes z: "z \<in> Z" and w: "w \<in> Z" and zw: "z \<noteq> w"
  shows "\<exists>j\<in>\<kappa>. \<forall>i\<in>\<kappa>. j \<le> i \<longrightarrow> proj(i,z) \<noteq> proj(i,w)"
proof -
  from z obtain x d where ez: "z = \<langle>x,d\<rangle>" and x: "x \<subseteq> Vset(\<delta>)" unfolding X_eq by blast
  from w obtain y e where ew: "w = \<langle>y,e\<rangle>" and y: "y \<subseteq> Vset(\<delta>)" unfolding X_eq by blast
  show ?thesis
  proof (cases "d = e")
    case False
    have "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
    moreover have "\<forall>i\<in>\<kappa>. 0 \<le> i \<longrightarrow> proj(i,z) \<noteq> proj(i,w)" using False by (simp add: proj_def ez ew)
    ultimately show ?thesis by blast
  next
    case True
    then have "x \<noteq> y" using zw ez ew by simp
    then obtain a where a: "a \<in> (x - y) \<union> (y - x)" by blast
    then have "a \<in> Vset(\<delta>)" using x y by blast
    from V_union [OF this] obtain j where j: "j \<in> \<kappa>" and aj: "a \<in> Vset(\<gamma> ++ j)" ..
    have "\<forall>i\<in>\<kappa>. j \<le> i \<longrightarrow> proj(i,z) \<noteq> proj(i,w)"
    proof (intro ballI impI)
      fix i assume "i \<in> \<kappa>" and "j \<le> i"
      then have ai: "a \<in> Vset(\<gamma> ++ i)" using aj V_step by blast
      show "proj(i,z) \<noteq> proj(i,w)"
      proof
        assume "proj(i,z) = proj(i,w)"
        then have e: "x \<inter> Vset(\<gamma> ++ i) = y \<inter> Vset(\<gamma> ++ i)" by (simp add: proj_def ez ew)
        have "a \<in> x \<inter> Vset(\<gamma> ++ i) \<longleftrightarrow> a \<in> y \<inter> Vset(\<gamma> ++ i)" unfolding e ..
        then show False using a ai by blast
      qed
    qed
    then show ?thesis using j by blast
  qed
qed

section \<open>Each cover is well-ordered\<close>

lemma codeD: "code(u) \<Longrightarrow> i \<in> \<kappa> \<Longrightarrow> well_ord(fld(u,i), rel(u,i))" "code(u) \<Longrightarrow> well_ord(fld(u,\<kappa>), rel(u,\<kappa>))"
  by (simp_all add: code_def)

lemma Ord_height: assumes u: "code(u)" shows "Ord(height(u))" "0 \<in> height(u)"
proof -
  have o: "Ord(\<Union>i\<in>\<kappa>. ordertype(fld(u,i), rel(u,i)))" using codeD(1) [OF u] by (intro Ord_UN Ord_ordertype)
  then show "Ord(height(u))" by (simp add: height_def)
  show "0 \<in> height(u)" unfolding height_def using Ord_0_le [OF o] by (rule ltD)
qed

lemma ranks: "code(u) \<Longrightarrow> rank_setup(\<kappa>, height(u))"
  using dc lim bnd Ord_height by unfold_locales blast+

lemma pos_type:
  assumes u: "code(u)" and z: "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)" shows "pos(u,z) \<in> \<kappa> \<rightarrow> height(u)"
  unfolding pos_def
proof (rule lam_type)
  fix i assume i: "i \<in> \<kappa>"
  have "ordermap(fld(u,i), rel(u,i))`proj(i,z) \<in> ordertype(fld(u,i), rel(u,i))"
    using z i by (intro apply_type [OF ordermap_type]) blast
  then show "ordermap(fld(u,i), rel(u,i))`proj(i,z) \<in> height(u)" unfolding height_def using i by blast
qed

lemma covD:
  assumes "z \<in> cov(u)"
  shows "code(u)" "z \<in> Z" "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)" "sets(u,z) \<in> fld(u,\<kappa>)"
  using assms by (auto simp: cov_def split: split_if_asm)

text \<open>The map (3) of the paper is one-to-one on \<open>C\<^sub>u\<close>.\<close>

lemma key_injective:
  assumes z: "z \<in> cov(u)" and w: "w \<in> cov(u)"
    and r: "rnk(u,z) = rnk(u,w)" and E: "sets(u,z) = sets(u,w)"
  shows "z = w"
proof (rule ccontr)
  assume zw: "z \<noteq> w"
  note u = covD(1) [OF z]
  interpret rank_setup \<kappa> "height(u)" using u by (rule ranks)
  have "unbounded_in(\<kappa>, {i\<in>\<kappa>. pos(u,z)`i = pos(u,w)`i})"
    using pos_type [OF u covD(3) [OF z]] pos_type [OF u covD(3) [OF w]] r [unfolded rnk_def] E [unfolded sets_def]
    by (rule Lemma_5_2)
  moreover from proj_distinct [OF covD(2) [OF z] covD(2) [OF w] zw]
  obtain j where j: "j \<in> \<kappa>" and diff: "\<forall>i\<in>\<kappa>. j \<le> i \<longrightarrow> proj(i,z) \<noteq> proj(i,w)" ..
  ultimately obtain i where i: "i \<in> \<kappa>" and ji: "j \<le> i" and same: "pos(u,z)`i = pos(u,w)`i"
    unfolding unbounded_in_def by blast
  have "ordermap(fld(u,i), rel(u,i)) \<in> inj(fld(u,i), ordertype(fld(u,i), rel(u,i)))"
    using codeD(1) [OF u i] by (intro bij_is_inj ordermap_bij)
  moreover have "ordermap(fld(u,i), rel(u,i))`proj(i,z) = ordermap(fld(u,i), rel(u,i))`proj(i,w)"
    using same i by (simp add: pos_def)
  ultimately have "proj(i,z) = proj(i,w)"
    using bspec [OF covD(3) [OF z] i] bspec [OF covD(3) [OF w] i] by (rule inj_apply_equality)
  with diff i ji show False by blast
qed

lemma cov_wo: "well_ord(cov(u), cov_order(u))"
proof (cases "code(u)")
  case False
  then have "cov(u) = 0" by (simp add: cov_def)
  then show ?thesis by (simp add: well_ord_0)
next
  case u: True
  interpret rank_setup \<kappa> "height(u)" using u by (rule ranks)
  have o: "Ord(rnk(u,z))" for z unfolding rnk_def by (rule Ord_rank_on [OF unbounded_all])
  have b: "Ord(bound(u))" unfolding bound_def using o by (intro Ord_UN) simp
  have "key(u) \<in> inj(cov(u), bound(u) \<times> fld(u,\<kappa>))" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "key(u) \<in> cov(u) \<rightarrow> bound(u) \<times> fld(u,\<kappa>)" unfolding key_def
    proof (rule lam_type)
      fix z assume z: "z \<in> cov(u)"
      then have "rnk(u,z) \<in> bound(u)" unfolding bound_def by blast
      then show "\<langle>rnk(u,z), sets(u,z)\<rangle> \<in> bound(u) \<times> fld(u,\<kappa>)" using covD(4) [OF z] by blast
    qed
    fix z w assume z: "z \<in> cov(u)" and w: "w \<in> cov(u)" and "key(u)`z = key(u)`w"
    then have "rnk(u,z) = rnk(u,w)" "sets(u,z) = sets(u,w)" by (simp_all add: key_def)
    with z w show "z = w" by (rule key_injective)
  qed
  then show ?thesis unfolding cov_order_def
    using well_ord_rmult [OF well_ord_Memrel [OF b] codeD(2) [OF u]] by (rule well_ord_rvimage)
qed

section \<open>Every well-orderable set of pairs is covered\<close>

lemma V_sub: "b \<in> Vset(\<delta>) \<Longrightarrow> a \<subseteq> b \<Longrightarrow> a \<in> Vset(\<delta>)"
  using Pow_in_VLimit [OF _ Limit_\<delta> Transset_0, of b] Transset_Vset [of \<delta>] unfolding Transset_def by blast

lemma V_mem: assumes \<beta>: "\<beta> < \<delta>" shows "Vset(\<beta>) \<in> Vset(\<delta>)"
proof -
  have "Vset(\<beta>) \<in> Vset(succ(\<beta>))" unfolding Vset_succ by blast
  moreover have "Vset(succ(\<beta>)) \<subseteq> Vset(\<delta>)"
    using subset_refl le_imp_subset [OF succ_leI [OF \<beta>]] by (rule Vfrom_mono)
  ultimately show ?thesis by blast
qed

lemma V_ord: assumes \<beta>: "\<beta> < \<delta>" shows "\<beta> \<in> Vset(\<delta>)"
  by (rule VsetI) (simp add: rank_of_Ord lt_Ord [OF \<beta>] \<beta>)

text \<open>The code built from a well-ordered set \<open>W\<close> of pairs has rank at most \<open>\<delta>\<close>, so it is in \<open>X\<close>.\<close>

lemma covered:
  assumes W: "W \<subseteq> Z" and s: "well_ord(W,s)" shows "\<exists>q\<in>X. W \<subseteq> cov(q)"
proof -
  let ?L = "\<lambda>i. \<langle>{proj(i,z). z \<in> W}, first_occ(W, s, \<lambda>z. proj(i,z))\<rangle>"
  let ?q1 = "\<lambda>i\<in>\<kappa>. ?L(i)"
  let ?M = "\<langle>{sets(?q1,z). z \<in> W}, first_occ(W, s, \<lambda>z. sets(?q1,z))\<rangle>"
  let ?q = "\<lambda>i\<in>succ(\<kappa>). if i \<in> \<kappa> then ?L(i) else ?M"
  have qi: "?q`i = ?L(i)" "?q1`i = ?L(i)" if "i \<in> \<kappa>" for i using that succI2 [OF that] by simp_all
  have q\<kappa>: "?q`\<kappa> = ?M" using succI1 [of \<kappa>] by (simp add: mem_not_refl)
  have f: "fld(?q,i) = {proj(i,z). z \<in> W}" "rel(?q,i) = first_occ(W, s, \<lambda>z. proj(i,z))"
    "fld(?q1,i) = {proj(i,z). z \<in> W}" "rel(?q1,i) = first_occ(W, s, \<lambda>z. proj(i,z))" if "i \<in> \<kappa>" for i
    unfolding fld_def rel_def qi [OF that] by simp_all
  have f\<kappa>: "fld(?q,\<kappa>) = {sets(?q1,z). z \<in> W}" "rel(?q,\<kappa>) = first_occ(W, s, \<lambda>z. sets(?q1,z))"
    unfolding fld_def rel_def q\<kappa> by simp_all
  have same: "sets(?q,z) = sets(?q1,z)" for z
  proof -
    have "height(?q) = height(?q1)" unfolding height_def using f by simp
    moreover have "pos(?q,z) = pos(?q1,z)" unfolding pos_def using f by simp
    ultimately show ?thesis by (simp add: sets_def)
  qed
  have code: "code(?q)" unfolding code_def
  proof
    fix i assume "i \<in> succ(\<kappa>)"
    then consider "i \<in> \<kappa>" | "i = \<kappa>" by blast
    then show "well_ord(fld(?q,i), rel(?q,i))"
    proof cases
      case 1 then show ?thesis unfolding f(1,2) [OF 1] by (intro first_occ_wo s)
    next
      case 2 show ?thesis unfolding 2 f\<kappa> by (rule first_occ_wo [OF s])
    qed
  qed
  have "W \<subseteq> cov(?q)"
  proof
    fix z assume z: "z \<in> W"
    have "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(?q,i)"
    proof
      fix i assume i: "i \<in> \<kappa>"
      show "proj(i,z) \<in> fld(?q,i)" unfolding f(1) [OF i] using z by (rule RepFunI)
    qed
    moreover have "sets(?q,z) \<in> fld(?q,\<kappa>)" unfolding f\<kappa> same using z by (rule RepFunI)
    ultimately show "z \<in> cov(?q)" using code z W by (auto simp: cov_def)
  qed
  moreover have "?q \<in> X" unfolding X_eq
  proof (rule PowI, rule subsetI)
    have \<kappa>V: "\<kappa> \<in> Vset(\<delta>)" by (rule V_ord [OF \<kappa>\<delta>])
    have \<omega>V: "\<omega> \<in> Vset(\<delta>)" using ltI [OF \<omega>\<kappa> ords(1)] \<kappa>\<delta> by (intro V_ord) (rule lt_trans)
    have BV: "\<omega> \<rightarrow> \<omega> \<in> Vset(\<delta>)" using \<omega>V \<omega>V Limit_\<delta> Transset_0 by (rule fun_in_VLimit)
    have pr: "\<langle>a,r\<rangle> \<in> Vset(\<delta>)" if a: "a \<subseteq> b" and b: "b \<in> Vset(\<delta>)" and r: "r \<subseteq> a \<times> a" for a b r
    proof -
      have aV: "a \<in> Vset(\<delta>)" using b a by (rule V_sub)
      have "a \<times> a \<in> Vset(\<delta>)" using aV aV Limit_\<delta> Transset_0 by (rule prod_in_VLimit)
      then have "r \<in> Vset(\<delta>)" using r by (rule V_sub)
      with aV show ?thesis using Limit_\<delta> by (rule Pair_in_VLimit)
    qed
    fix c assume "c \<in> ?q"
    then obtain i where i: "i \<in> succ(\<kappa>)" and c: "c = \<langle>i, if i \<in> \<kappa> then ?L(i) else ?M\<rangle>" by (auto elim: lamE)
    have "i \<le> \<kappa>" using i ords(1) by (intro ltI) simp_all
    then have "i < \<delta>" using \<kappa>\<delta> by (rule lt_trans1)
    then have iV: "i \<in> Vset(\<delta>)" by (rule V_ord)
    have LV: "?L(i) \<in> Vset(\<delta>)" if ik: "i \<in> \<kappa>"
    proof (rule pr [OF _ _ first_occ_sub])
      show "{proj(i,z). z \<in> W} \<subseteq> Pow(Vset(\<gamma> ++ i)) \<times> (\<omega> \<rightarrow> \<omega>)" using W by (auto simp: proj_def)
      have "\<gamma> ++ i < \<delta>" using ltI [OF ik ords(1)] by (rule oadd_lt_mono2)
      then have "Pow(Vset(\<gamma> ++ i)) \<in> Vset(\<delta>)" using Limit_\<delta> Transset_0 by (intro Pow_in_VLimit V_mem)
      then show "Pow(Vset(\<gamma> ++ i)) \<times> (\<omega> \<rightarrow> \<omega>) \<in> Vset(\<delta>)" using BV Limit_\<delta> Transset_0 by (rule prod_in_VLimit)
    qed
    have MV: "?M \<in> Vset(\<delta>)"
    proof (rule pr [OF _ _ first_occ_sub])
      show "{sets(?q1,z). z \<in> W} \<subseteq> Pow(Pow(\<kappa>))" by (auto simp: sets_def full_rank_sets_def)
      show "Pow(Pow(\<kappa>)) \<in> Vset(\<delta>)" using \<kappa>V Limit_\<delta> Transset_0 by (intro Pow_in_VLimit)
    qed
    have "(if i \<in> \<kappa> then ?L(i) else ?M) \<in> Vset(\<delta>)"
    proof (cases "i \<in> \<kappa>")
      case True
      show ?thesis unfolding if_P [OF True] using True by (rule LV)
    next
      case False
      show ?thesis unfolding if_not_P [OF False] by (rule MV)
    qed
    with iV show "c \<in> Vset(\<delta>)" unfolding c using Limit_\<delta> by (rule Pair_in_VLimit)
  qed
  ultimately show ?thesis by blast
qed

text \<open>The covering function. The definitions of \<open>cov\<close> and \<open>cov_order\<close> use only \<open>\<kappa>\<close> and \<open>\<gamma>\<close>, so for
  \<open>\<kappa> = \<omega>\<^sub>1\<close> they define it from \<open>\<gamma>\<close>, as the paper says.\<close>

theorem covering: "covering_function(X, \<lambda>u\<in>X. cov(u), \<lambda>u\<in>X. cov_order(u))"
  unfolding covering_function_def
proof (intro conjI ballI allI impI)
  fix u assume u: "u \<in> X"
  show "(\<lambda>u\<in>X. cov(u))`u \<subseteq> Z" using u covD(2) by (simp add: subsetI)
  show "well_ord((\<lambda>u\<in>X. cov(u))`u, (\<lambda>u\<in>X. cov_order(u))`u)" using u cov_wo by simp
next
  fix W assume "W \<subseteq> Z \<and> (\<exists>r. well_ord(W,r))"
  then obtain r where "W \<subseteq> Z" "well_ord(W,r)" by blast
  from covered [OF this] obtain q where "q \<in> X" "W \<subseteq> cov(q)" ..
  then show "\<exists>u\<in>X. W \<subseteq> (\<lambda>u\<in>X. cov(u))`u" by (intro bexI [of _ q]) simp_all
qed

end

section \<open>Corollary 5.6\<close>

text \<open>\<open>csucc(\<omega>)\<close> is \<open>\<omega>\<^sub>1\<close>, and \<open>++\<close> is ordinal addition, so \<open>Vset(succ(\<gamma> ++ csucc(\<omega>)))\<close> is the paper's
  \<open>X = V\<^sub>(\<^sub>\<gamma>\<^sub>+\<^sub>\<mu>\<^sub>+\<^sub>1\<^sub>)\<close> with \<open>\<mu> = \<omega>\<^sub>1\<close>.\<close>

theorem Corollary_5_6:
  assumes dc: "DC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>"
  shows "\<exists>C Q. covering_function(Vset(succ(\<gamma> ++ csucc(\<omega>))), C, Q)"
proof -
  interpret cover_construction "csucc(\<omega>)" \<gamma>
  proof
    show "DC" by (rule dc)
    show "Limit(csucc(\<omega>))" using InfCard_csucc [OF InfCard_nat] by (rule InfCard_is_Limit)
    show "\<exists>k\<in>csucc(\<omega>). \<forall>n\<in>\<omega>. f`n \<le> k" if "f \<in> \<omega> \<rightarrow> csucc(\<omega>)" for f using dc that by (rule bounded_in_omega1)
    show "\<omega> \<in> csucc(\<omega>)" using csucc_basic [OF Ord_nat] by (blast intro: ltD)
    show "csucc(\<omega>) \<le> \<gamma>" by (rule \<gamma>)
  qed
  show ?thesis using covering by blast
qed

end
