theory Tests
  imports Statements Inner_Model_Axioms
begin

text \<open>
  TESTS OF THE DEFINITIONS

  Each lemma below is a case where the answer is known. A definition that did not mean what it should would
  be likely to fail here. No other file uses this one.
\<close>

section \<open>With the axiom of choice, the hypotheses hold\<close>

text \<open>The axiom of choice is written out as a hypothesis, since it is not available as an axiom here.\<close>

lemma choice_implies_WOC:
  assumes ac: "\<forall>A. \<exists>r. well_ord(A,r)"
  shows "WOC"
  unfolding meaning_of_WOC
proof (intro allI impI, elim conjE)
  fix \<eta> A assume "Ord(\<eta>)" and ne: "\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0"
  let ?U = "\<Union>\<xi>\<in>\<eta>. A`\<xi>"
  obtain r where r: "well_ord(?U,r)" using ac by blast
  have "(\<lambda>\<xi>\<in>\<eta>. THE u. first(u, A`\<xi>, r))`\<xi> \<in> A`\<xi>" if \<xi>: "\<xi> \<in> \<eta>" for \<xi>
  proof -
    have sub: "A`\<xi> \<subseteq> ?U" using \<xi> by blast
    have "A`\<xi> \<noteq> 0" using ne \<xi> ..
    with r sub have "(THE u. first(u, A`\<xi>, r)) \<in> A`\<xi>" by (rule the_first_in)
    then show ?thesis using \<xi> by simp
  qed
  then show "\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>" by blast
qed

lemma choice_implies_DC:
  assumes ac: "\<forall>A. \<exists>r. well_ord(A,r)"
  shows "DC"
  using choice_implies_WOC [OF ac] by (rule WOC_implies_DC)

lemma choice_implies_SVC:
  assumes ac: "\<forall>A. \<exists>r. well_ord(A,r)"
  shows "SVC({0})"
  unfolding SVC_def
proof (intro allI impI)
  fix a :: i assume "a \<noteq> 0"
  obtain r where r: "well_ord(a,r)" using ac by blast
  let ?\<eta> = "ordertype(a,r)" and ?g = "converse(ordermap(a,r))"
  have g: "?g \<in> bij(?\<eta>, a)" using ordermap_bij [OF r] by (rule bij_converse_bij)
  have s: "?g \<in> surj(?\<eta>, a)" using g by (rule bij_is_surj)
  let ?f = "\<lambda>z\<in>?\<eta> \<times> {0}. ?g`fst(z)"
  have "?f \<in> surj(?\<eta> \<times> {0}, a)" unfolding surj_def
  proof (intro CollectI ballI)
    show "?f \<in> ?\<eta> \<times> {0} \<rightarrow> a" using surj_is_fun [OF s] by (intro lam_type) (auto intro: apply_type)
    fix y assume "y \<in> a"
    with s obtain x where "x \<in> ?\<eta>" "?g`x = y" unfolding surj_def by blast
    then show "\<exists>z\<in>?\<eta> \<times> {0}. ?f`z = y" by (intro bexI [of _ "\<langle>x,0\<rangle>"]) simp_all
  qed
  then show "\<exists>\<eta> f. Ord(\<eta>) \<and> f \<in> surj(\<eta> \<times> {0}, a)" using Ord_ordertype [OF r] by blast
qed

text \<open>The empty set does not witness SVC.\<close>

lemma no_empty_witness: "\<not> SVC(0)"
proof
  assume "SVC(0)"
  then obtain \<eta> f where "f \<in> surj(\<eta> \<times> 0, {0})" unfolding SVC_def by blast
  then show False unfolding surj_def by auto
qed

section \<open>Unbounded families\<close>

text \<open>All functions together are unbounded. A countable family is not.\<close>

lemma all_functions_unbounded: "unbounded_family(\<omega> \<rightarrow> \<omega>)"
  unfolding unbounded_family_def
proof (intro conjI notI)
  show "\<omega> \<rightarrow> \<omega> \<subseteq> \<omega> \<rightarrow> \<omega>" by (rule subset_refl)
  assume "\<exists>g \<in> \<omega> \<rightarrow> \<omega>. \<forall>f \<in> \<omega> \<rightarrow> \<omega>. f \<le>\<^sup>* g"
  then obtain g where g: "g \<in> \<omega> \<rightarrow> \<omega>" and dom: "\<forall>f \<in> \<omega> \<rightarrow> \<omega>. f \<le>\<^sup>* g" ..
  let ?f = "\<lambda>n\<in>\<omega>. succ(g`n)"
  have "?f \<in> \<omega> \<rightarrow> \<omega>" using apply_type [OF g] by (intro lam_type) simp
  with dom have "?f \<le>\<^sup>* g" ..
  then obtain m where m: "m \<in> \<omega>" and le: "\<forall>n\<in>\<omega>. m \<le> n \<longrightarrow> ?f`n \<le> g`n" unfolding eventually_le_def ..
  have "?f`m \<le> g`m" using le m by (rule bspec [THEN mp]) (simp add: m)
  then have "succ(g`m) \<le> g`m" using m by simp
  then have "g`m < g`m" by (rule succ_leE)
  then show False by (rule lt_irrefl)
qed

lemma countable_family_bounded:
  assumes h: "h \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
  shows "\<not> unbounded_family({h`n. n\<in>\<omega>})"
proof -
  let ?g = "\<lambda>n\<in>\<omega>. \<Union>i\<in>succ(n). h`i`n"
  have sup: "(\<Union>i\<in>m. f(i)) \<in> \<omega>" if m: "m \<in> \<omega>" and f: "\<And>i. i \<in> \<omega> \<Longrightarrow> f(i) \<in> \<omega>" for m f
    using m
  proof induct
    case 0 show ?case by simp
  next
    case (succ m)
    have "(\<Union>i\<in>succ(m). f(i)) = f(m) \<union> (\<Union>i\<in>m. f(i))" by blast
    with f [OF succ(1)] succ(2) show ?case by (simp add: Un_nat_type)
  qed
  have v: "h`i`n \<in> \<omega>" if "i \<in> \<omega>" "n \<in> \<omega>" for i n
    using apply_type [OF apply_type [OF h that(1)] that(2)] .
  have g: "?g \<in> \<omega> \<rightarrow> \<omega>"
  proof (rule lam_type)
    fix n assume n: "n \<in> \<omega>"
    show "(\<Union>i\<in>succ(n). h`i`n) \<in> \<omega>" using nat_succI [OF n] v [OF _ n] by (rule sup)
  qed
  have le: "h`k \<le>\<^sup>* ?g" if k: "k \<in> \<omega>" for k
    unfolding eventually_le_def
  proof (intro bexI ballI impI)
    fix n assume n: "n \<in> \<omega>" and le: "k \<le> n"
    have "h`k`n \<le> (\<Union>i\<in>succ(n). h`i`n)"
    proof (rule UN_upper_le)
      show "k \<in> succ(n)" using le by (rule ltD)
      show "h`k`n \<le> h`k`n" using nat_into_Ord [OF v [OF k n]] by (rule le_refl)
      show "Ord(\<Union>i\<in>succ(n). h`i`n)" by (rule nat_into_Ord, rule sup [OF nat_succI [OF n] v [OF _ n]])
    qed
    then show "h`k`n \<le> ?g`n" using n by simp
  qed (rule k)
  have "\<forall>f\<in>{h`n. n\<in>\<omega>}. f \<le>\<^sup>* ?g"
  proof
    fix f assume "f \<in> {h`n. n\<in>\<omega>}"
    then obtain k where "k \<in> \<omega>" "f = h`k" ..
    then show "f \<le>\<^sup>* ?g" using le [of k] by (simp only:)
  qed
  then have "\<exists>g \<in> \<omega> \<rightarrow> \<omega>. \<forall>f\<in>{h`n. n\<in>\<omega>}. f \<le>\<^sup>* g" using g by (rule bexI)
  then show ?thesis unfolding unbounded_family_def by (intro notI) (erule conjE, erule notE)
qed

section \<open>Partition relations\<close>

text \<open>\<open>[\<Lambda>]\<^sup>\<beta>\<close> is not empty if \<open>\<beta> \<le> \<Lambda>\<close>, so the negative relations do not hold for a trivial reason.\<close>

lemma not_vacuous: assumes "\<beta> \<le> \<Lambda>" shows "\<beta> \<in> [\<Lambda>]\<^sup>\<beta>"
  using assms le_imp_subset [OF assms] lt_Ord [OF assms] by (simp add: subsets_of_type_def type_of_ordinal)

text \<open>The pigeonhole principle \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>1\<close> is true.\<close>

lemma type_one: assumes a: "a \<subseteq> \<omega>" and t: "order_type(a) = 1" shows "\<exists>n\<in>a. a = {n}"
proof -
  from omega.collapse [OF a] obtain h where "h \<in> bij(a, order_type(a))" ..
  then have h: "h \<in> bij(a, 1)" unfolding t .
  from bij_is_surj [OF h] obtain n where n: "n \<in> a" and hn: "h`n = 0" unfolding surj_def by blast
  have "m = n" if m: "m \<in> a" for m
  proof -
    have "h`m \<in> 1" using bij_is_fun [OF h] m by (rule apply_type)
    then have "h`m = 0" by blast
    then have "h`m = h`n" using hn by (rule trans [OF _ sym])
    then show ?thesis using m n by (rule inj_apply_equality [OF bij_is_inj [OF h]])
  qed
  then have "a = {n}" using n by blast
  then show ?thesis using n ..
qed

lemma pigeonhole: "\<omega> \<rightarrow> (\<omega>)\<^sup>1"
  unfolding arrow_def
proof
  fix c assume c: "c \<in> [\<omega>]\<^sup>1 \<rightarrow> 2"
  let ?A = "\<lambda>i. {n \<in> \<omega>. c`{n} = i}"
  have single: "{n} \<in> [\<omega>]\<^sup>1" if n: "n \<in> \<omega>" for n
  proof -
    have "(\<lambda>x\<in>{n}. 0) \<in> bij({n}, 1)" by (auto simp: bij_def inj_def surj_def intro: lam_type)
    then have "order_type({n}) = order_type(1)"
      by (rule same_type [OF _ well_ord_Memrel]) (auto elim: mem_irrefl)
    then show ?thesis using n by (simp add: subsets_of_type_def type_of_ordinal)
  qed
  have "\<omega> \<subseteq> ?A(0) \<union> ?A(1)"
  proof
    fix n assume n: "n \<in> \<omega>"
    have "c`{n} \<in> 2" using c single [OF n] by (rule apply_type)
    then show "n \<in> ?A(0) \<union> ?A(1)" using n by auto
  qed
  then have "\<not> Finite(?A(0)) \<or> \<not> Finite(?A(1))"
    using nat_not_Finite by (blast intro: subset_Finite Finite_Un)
  then obtain i where i: "i \<in> 2" and inf: "\<not> Finite(?A(i))" by blast
  have "?A(i) \<in> infinite_subsets(\<omega>)" using inf unfolding infinite_subsets_def by blast
  then have H: "?A(i) \<in> [\<omega>]\<^sup>\<omega>" unfolding infinite_subsets_omega [OF subset_refl] .
  have "\<forall>a \<in> [?A(i)]\<^sup>1. c`a = i"
  proof
    fix a assume "a \<in> [?A(i)]\<^sup>1"
    then have aA: "a \<subseteq> ?A(i)" and t: "order_type(a) = 1" by (simp_all add: subsets_of_type_def)
    from aA have "a \<subseteq> \<omega>" by blast
    from type_one [OF this t] obtain n where "n \<in> a" "a = {n}" ..
    with aA show "c`a = i" by blast
  qed
  with H i show "\<exists>H \<in> [\<omega>]\<^sup>\<omega>. \<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>1. c`a = i" by blast
qed

section \<open>Cofinality \<open>\<omega>\<close>\<close>

text \<open>\<open>\<omega>\<close> has cofinality \<open>\<omega>\<close>. Successor ordinals do not, and under DC \<open>\<omega>\<^sub>1\<close> does not.\<close>

lemma cofinality_of_omega: "cofinality_omega(\<omega>)"
proof -
  have "cofinal_seq(\<lambda>n\<in>\<omega>. n, \<omega>)" unfolding cofinal_seq_def
    by (intro conjI ballI impI lam_type) (auto intro: nat_into_Ord)
  then show ?thesis unfolding cofinality_omega_def ..
qed

lemma cofinality_of_successor: assumes \<zeta>: "Ord(\<zeta>)" shows "\<not> cofinality_omega(succ(\<zeta>))"
proof
  assume "cofinality_omega(succ(\<zeta>))"
  then obtain h where h: "cofinal_seq(h, succ(\<zeta>))" unfolding cofinality_omega_def ..
  then obtain n where n: "n \<in> \<omega>" and le: "\<zeta> \<le> h`n" unfolding cofinal_seq_def by blast
  have "h`n < h`succ(n)" using h n unfolding cofinal_seq_def by simp
  with le have "\<zeta> < h`succ(n)" by (rule lt_trans1)
  moreover have ht: "h \<in> \<omega> \<rightarrow> succ(\<zeta>)" using h by (simp add: cofinal_seq_def)
  have "h`succ(n) \<le> \<zeta>" by (rule ltI [OF apply_type [OF ht nat_succI [OF n]] Ord_succ [OF \<zeta>]])
  ultimately show False by (blast dest: le_imp_not_lt)
qed

lemma cofinality_of_omega_1: assumes dc: "DC" shows "\<not> cofinality_omega(\<omega>\<^sub>1)"
proof
  assume "cofinality_omega(\<omega>\<^sub>1)"
  then obtain h where h: "cofinal_seq(h, \<omega>\<^sub>1)" unfolding cofinality_omega_def ..
  then have ht: "h \<in> \<omega> \<rightarrow> \<omega>\<^sub>1" by (simp add: cofinal_seq_def)
  from bounded_in_omega1 [OF dc ht] obtain k where k: "k \<in> \<omega>\<^sub>1" and b: "\<forall>n\<in>\<omega>. h`n \<le> k" ..
  from h k obtain n where n: "n \<in> \<omega>" and "k \<le> h`n" unfolding cofinal_seq_def by blast
  moreover have "h`n < h`succ(n)" using h n unfolding cofinal_seq_def by simp
  ultimately have "k < h`succ(n)" by (blast intro: lt_trans1)
  with b n show False by (blast dest: le_imp_not_lt)
qed

section \<open>Colorings of the shift graph\<close>

lemma one_color_is_not_enough: "\<not> colorable([\<omega>]\<^sup>\<omega>, 1)"
proof
  assume "colorable([\<omega>]\<^sup>\<omega>, 1)"
  then obtain c where c: "c \<in> infinite_subsets(\<omega>) \<rightarrow> 1" and p: "\<forall>a\<in>infinite_subsets(\<omega>). c`a \<noteq> c`(S(a))"
    unfolding colorable_def omega_sets ..
  have w: "\<omega> \<in> infinite_subsets(\<omega>)" using nat_not_Finite by (simp add: infinite_subsets_def)
  have "c`\<omega> \<in> 1" using c w by (rule apply_type)
  moreover have "c`(S(\<omega>)) \<in> 1" using c omega.S_in [OF w] by (rule apply_type)
  ultimately have "c`\<omega> = c`(S(\<omega>))" by auto
  with p w show False by blast
qed

section \<open>Functions that are recursive in an oracle\<close>

text \<open>The members of \<open>Y\<close> are recursive in \<open>Y\<close>. Addition, multiplication and Cantor's pairing function are recursive.\<close>

lemma familiar_recursive_functions:
  "y \<in> Y \<Longrightarrow> y \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))"
  "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. a`0 #+ a`1)" "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. a`0 #* a`1)" "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. cantor(a`0,a`1))"
proof -
  show "y \<in> Y \<Longrightarrow> y \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))" by (rule RK_oracle1 [unfolded RK_def])
  show "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. a`0 #+ a`1)" by (rule RK_add [unfolded RK_def])
  show "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. cantor(a`0,a`1))" by (rule RK_cantor [unfolded RK_def])
  have "RK(0,2,\<lambda>a. a`0 #* a`1)"
  proof (rule RK_rec1 [where B = "\<lambda>x. 0" and H = "\<lambda>e n r. e #+ r" and F = "\<lambda>e n. e #* n"])
    show "RK(0,1,\<lambda>a. 0)" by (rule RK_zero) simp
    show "RK(0,succ(2),\<lambda>a. a`0 #+ a`2)" by (intro RK_comp2 [OF RK_add] RK_proj) simp_all
  qed simp_all
  then show "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. a`0 #* a`1)" unfolding RK_def .
qed

text \<open>Cantor's function is a recursive bijection. So the hypotheses of Lemma 4.1 can be satisfied.\<close>

lemma a_recursive_bijection:
  "cantor_map \<in> bij(\<omega> \<times> \<omega>,\<omega>)" "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. cantor_map`\<langle>a`0,a`1\<rangle>)"
  "i \<in> \<omega> \<Longrightarrow> j \<in> \<omega> \<Longrightarrow> cantor_map`\<langle>i,j\<rangle> = cantor(i,j)"
  by (rule cantor_map_bij, rule cantor_map_recursive, simp add: cantor_map_def)

text \<open>If every member of \<open>Y\<close> is recursive in \<open>Z\<close>, then every function that is recursive in \<open>Y\<close> is recursive in \<open>Z\<close>.\<close>

lemma recursive_in_is_transitive:
  assumes Y: "\<forall>y\<in>Y. recursive_in(Z,1,\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))" and f: "recursive_in(Y,k,f)" shows "recursive_in(Z,k,f)"
proof -
  have "f \<in> R" if R: "recursive_closed(Z,R)" for R
  proof -
    have "\<forall>y\<in>Y. (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R" using Y R unfolding recursive_in_def by blast
    then have "recursive_closed(Y,R)" using R unfolding recursive_closed_def by (elim conjE) (intro conjI, assumption+)
    then show ?thesis using f unfolding recursive_in_def by blast
  qed
  then show ?thesis using f unfolding recursive_in_def by blast
qed

text \<open>An example of minimization: the inverse of a recursive permutation of \<open>\<omega>\<close> is recursive.\<close>

lemma inverse_is_recursive:
  assumes p: "p \<in> bij(\<omega>,\<omega>)" and r: "recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. p`(a`0))"
  shows "recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))"
  unfolding RK_def [symmetric]
proof (rule RK_I)
  have pt: "p \<in> \<omega> \<rightarrow> \<omega>" and qt: "converse(p) \<in> \<omega> \<rightarrow> \<omega>" using p by (blast intro: bij_is_fun bij_converse_bij)+
  have a0: "a`0 \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using that by (rule apply_type) simp
  show "converse(p)`(a`0) \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using qt a0 [OF that] by (rule apply_type)
  let ?G = "\<lambda>a. 1 #- (1 #- ((p`(a`1) #- a`0) #+ (a`0 #- p`(a`1))))"
  have G: "RK(Y,2,?G)"
    by (intro RK_comp2 [OF RK_diff] RK_comp2 [OF RK_add] RK_comp1 [OF r [folded RK_def]] RK_proj RK_const) simp_all
  have zero: "?G(snoc(1,a,n)) = 0 \<longleftrightarrow> p`n = a`0" if a: "a \<in> 1 \<rightarrow> \<omega>" and n: "n \<in> \<omega>" for a n
  proof -
    have v: "snoc(1,a,n)`0 = a`0" "snoc(1,a,n)`1 = n" using snoc_old [OF a] snoc_last [OF a] by simp_all
    show ?thesis unfolding v equal_number [OF apply_type [OF pt n] a0 [OF a]] by simp
  qed
  fix R assume R: "recursive_closed(Y,R)"
  show "(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0)) \<in> R"
  proof (rule closedD(7) [OF R _ RK_D [OF G R]])
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0)) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" using apply_type [OF qt a0] by (rule lam_type)
    show "\<forall>a\<in>1\<rightarrow>\<omega>. (\<lambda>a\<in>2\<rightarrow>\<omega>. ?G(a))`snoc(1,a,(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))`a) = 0 \<and>
        (\<forall>n\<in>(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))`a. (\<lambda>a\<in>2\<rightarrow>\<omega>. ?G(a))`snoc(1,a,n) \<noteq> 0)"
    proof (intro ballI conjI)
      fix a assume a: "a \<in> 1 \<rightarrow> \<omega>"
      let ?q = "converse(p)`(a`0)"
      have q: "?q \<in> \<omega>" using qt a0 [OF a] by (rule apply_type)
      have pq: "p`?q = a`0" by (rule right_inverse_bij [OF p a0 [OF a]])
      have e: "(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))`a = ?q" using a by simp
      show "(\<lambda>a\<in>2\<rightarrow>\<omega>. ?G(a))`snoc(1,a,(\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))`a) = 0"
        unfolding e using zero [OF a q] pq snoc_type [OF a q] by simp
      fix n assume "n \<in> (\<lambda>a\<in>1\<rightarrow>\<omega>. converse(p)`(a`0))`a"
      then have nq: "n \<in> ?q" unfolding e .
      then have n: "n \<in> \<omega>" using q by (rule Ord_trans [OF _ _ Ord_nat])
      have "p`n \<noteq> a`0"
      proof
        assume "p`n = a`0"
        then have "p`n = p`?q" unfolding pq .
        then have "n = ?q" using n q by (rule inj_apply_equality [OF bij_is_inj [OF p]])
        with nq show False by (blast elim: mem_irrefl)
      qed
      then have "?G(snoc(1,a,n)) \<noteq> 0" using zero [OF a n] by blast
      then show "(\<lambda>a\<in>2\<rightarrow>\<omega>. ?G(a))`snoc(1,a,n) \<noteq> 0" using snoc_type [OF a n] by simp
    qed
  qed simp
qed simp

text \<open>The codes of the finite sequences are all the natural numbers, different sequences have different codes, and the length and
  the entries of a sequence are recursive functions of its code.\<close>

lemma codes_of_sequences:
  "(\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s)) \<in> bij(\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>, \<omega>)"
  "k \<in> \<omega> \<Longrightarrow> s \<in> k \<rightarrow> \<omega> \<Longrightarrow> code_len(seq_code(s)) = k \<and> (\<forall>i\<in>k. code_ent(seq_code(s),i) = s`i)"
  "recursive_in(0,1,\<lambda>a\<in>1\<rightarrow>\<omega>. code_len(a`0))" "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. code_ent(a`0,a`1))"
proof -
  have c: "code_len(seq_code(s)) = k \<and> (\<forall>i\<in>k. code_ent(seq_code(s),i) = s`i)" if k: "k \<in> \<omega>" and s: "s \<in> k \<rightarrow> \<omega>" for k s
  proof -
    have t: "\<forall>i\<in>k. s`i \<in> \<omega>" using apply_type [OF s] by blast
    show ?thesis unfolding seq_code [OF s] using code_len_bar [OF k t] code_ent_bar [OF k t] by blast
  qed
  then show "k \<in> \<omega> \<Longrightarrow> s \<in> k \<rightarrow> \<omega> \<Longrightarrow> code_len(seq_code(s)) = k \<and> (\<forall>i\<in>k. code_ent(seq_code(s),i) = s`i)" .
  show "(\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s)) \<in> bij(\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>, \<omega>)" unfolding bij_def inj_def surj_def
  proof (intro IntI CollectI ballI impI)
    show t: "(\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s)) \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>) \<rightarrow> \<omega>"
    proof (rule lam_type)
      fix s assume "s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)"
      then obtain k where "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" by blast
      then show "seq_code(s) \<in> \<omega>" using seq_code by simp
    qed
    then show "(\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s)) \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>) \<rightarrow> \<omega>" .
    fix s t assume s: "s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)" and t: "t \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)"
      and "(\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s))`s = (\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s))`t"
    then have e: "seq_code(s) = seq_code(t)" by simp
    from s t obtain k m where k: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" and m: "m \<in> \<omega>" "t \<in> m \<rightarrow> \<omega>" by blast
    show "s = t" by (rule seq_code_inj [OF k m e])
  next
    fix n assume "n \<in> \<omega>"
    from decode [OF this] obtain k s where s: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" "n = bar(s,k)" by blast
    show "\<exists>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). (\<lambda>s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). seq_code(s))`s = n"
      using s seq_code [OF s(2)] by (intro bexI [of _ s]) auto
  qed
  have "RK(0,1,\<lambda>a. code_len(a`0))" using REC_code_len [OF REC_id] unfolding REC_def .
  then show "recursive_in(0,1,\<lambda>a\<in>1\<rightarrow>\<omega>. code_len(a`0))" unfolding RK_def .
  have "REC(0,\<lambda>d. code_ent(cfst(d),csnd(d)))" by (intro recs)
  from RK_comp1 [OF this [unfolded REC_def] RK_cantor]
  have "RK(0,2,\<lambda>a. code_ent(cfst(cantor(a`0,a`1)),csnd(cantor(a`0,a`1))))" .
  then have "RK(0,2,\<lambda>a. code_ent(a`0,a`1))"
  proof (rule RK_cong [rotated])
    fix a assume a: "a \<in> 2 \<rightarrow> \<omega>"
    have "a`0 \<in> \<omega>" "a`1 \<in> \<omega>" by (simp_all add: apply_type [OF a])
    then show "code_ent(cfst(cantor(a`0,a`1)),csnd(cantor(a`0,a`1))) = code_ent(a`0,a`1)" by simp
  qed
  then show "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. code_ent(a`0,a`1))" unfolding RK_def .
qed

text \<open>As the paper remarks, in ZF a tree on \<open>\<omega>\<close> is ill-founded if and only if it has an infinite branch.\<close>

lemma ill_founded_means_branch:
  "tree_on_omega(T) \<Longrightarrow> ill_founded(T) \<longleftrightarrow> (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T)"
  by (rule ill_founded_iff_branch)

text \<open>
  For every \<open>y\<close> there is a function from \<open>\<omega>\<close> to \<open>\<omega>\<close> that is not recursive in \<open>y\<close>. To see this, the functions that are recursive in
  \<open>y\<close> are listed as \<open>prog(y,0), prog(y,1), \<dots>\<close>, together with other sets.
\<close>

definition prog_step :: "[i,i,i] \<Rightarrow> i"
  where "prog_step(y,e,f) \<equiv>
    if cfst(e) = 0 then \<lambda>a\<in>csnd(e)\<rightarrow>\<omega>. 0
    else if cfst(e) = 1 then \<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)
    else if cfst(e) = 2 then \<lambda>a\<in>cfst(csnd(e))\<rightarrow>\<omega>. a`csnd(csnd(e))
    else if cfst(e) = succ(2) then \<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)
    else if cfst(e) = succ(succ(2)) then
      \<lambda>a\<in>cfst(csnd(e))\<rightarrow>\<omega>. (f`cfst(csnd(csnd(csnd(e)))))`(\<lambda>i\<in>cfst(csnd(csnd(e))). (f`code_ent(csnd(csnd(csnd(csnd(e)))),i))`a)
    else if cfst(e) = succ(succ(succ(2))) then
      \<lambda>b\<in>succ(cfst(csnd(e)))\<rightarrow>\<omega>. nat_rec(b`cfst(csnd(e)), (f`cfst(csnd(csnd(e))))`(\<lambda>i\<in>cfst(csnd(e)). b`i),
        \<lambda>n r. (f`csnd(csnd(csnd(e))))`snoc(succ(cfst(csnd(e))),snoc(cfst(csnd(e)),\<lambda>i\<in>cfst(csnd(e)). b`i,n),r))
    else \<lambda>a\<in>cfst(csnd(e))\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> (f`csnd(csnd(e)))`snoc(cfst(csnd(e)),a,n) = 0"

definition prog :: "[i,i] \<Rightarrow> i"
  where "prog(y,e) \<equiv> transrec(e, prog_step(y))"

lemma prog_eq: "prog(y,e) = prog_step(y, e, \<lambda>x\<in>e. prog(y,x))"
  by (rule prog_def [THEN def_transrec])

lemma cantor_tag: assumes "t \<in> \<omega>" "t \<noteq> 0" "x \<in> \<omega>" shows "x \<in> cantor(t,x)"
proof (rule ltD)
  have "x < t #+ x" using assms Ord_0_lt [OF nat_into_Ord [OF assms(1)] assms(2)] add_lt_mono1 [of 0 t x] by simp
  also have "t #+ x \<le> tri(t #+ x)" by (rule tri_upper) simp
  also have "tri(t #+ x) \<le> tri(t #+ x) #+ t" by (rule add_le_self) simp
  finally show "x < cantor(t,x)" unfolding cantor_def .
qed

lemma bar_entry: "k \<in> \<omega> \<Longrightarrow> \<forall>i\<in>k. b`i \<in> \<omega> \<Longrightarrow> i \<in> k \<Longrightarrow> b`i \<le> bar(b,k)"
proof (induct k rule: nat_induct)
  case 0 then show ?case by simp
next
  case (succ k)
  have "b`i \<le> cantor(bar(b,k),b`k)"
  proof (cases "i = k")
    case True
    have "b`k \<in> \<omega>" using succ(3) by blast
    then show ?thesis unfolding True by (rule cantor_upper2)
  next
    case False
    then have "b`i \<le> bar(b,k)" using succ(3,4) by (intro succ(2)) blast+
    also have "bar(b,k) \<le> cantor(bar(b,k),b`k)" by (rule cantor_upper1) (simp add: succ(1))
    finally show ?thesis .
  qed
  then show ?case unfolding bar_succ [OF succ(1)] by (rule leI)
qed

lemma prog_values:
  assumes k: "k \<in> \<omega>"
  shows "prog(y,cantor(0,k)) = (\<lambda>a\<in>k\<rightarrow>\<omega>. 0)" "prog(y,cantor(1,0)) = (\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0))"
    "i \<in> \<omega> \<Longrightarrow> prog(y,cantor(2,cantor(k,i))) = (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i)" "prog(y,cantor(succ(2),0)) = (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))"
  by (subst prog_eq, simp add: prog_step_def k)+

lemma prog_comp:
  assumes w: "k \<in> \<omega>" "m \<in> \<omega>" "q \<in> \<omega>" "c \<in> \<omega>" and c: "\<And>i. i \<in> m \<Longrightarrow> code_ent(c,i) \<le> c"
  shows "prog(y,cantor(succ(succ(2)),cantor(k,cantor(m,cantor(q,c))))) =
    (\<lambda>a\<in>k\<rightarrow>\<omega>. prog(y,q)`(\<lambda>i\<in>m. prog(y,code_ent(c,i))`a))"
proof -
  let ?x = "cantor(k,cantor(m,cantor(q,c)))" and ?t = "succ(succ(2))"
  have e: "?x \<in> cantor(?t,?x)" by (rule cantor_tag) simp_all
  have "cantor(q,c) \<le> cantor(m,cantor(q,c))" by (rule cantor_upper2) simp
  also have "cantor(m,cantor(q,c)) \<le> ?x" by (rule cantor_upper2) simp
  finally have x: "cantor(q,c) \<le> ?x" .
  have small: "z \<in> cantor(?t,?x)" if "z \<le> cantor(q,c)" for z
    by (rule ltD [OF lt_trans1 [OF le_trans [OF that x]]]) (rule ltI [OF e], simp add: nat_into_Ord)
  have q: "q \<in> cantor(?t,?x)" using w(3) by (intro small cantor_upper1)
  have ci: "code_ent(c,i) \<in> cantor(?t,?x)" if "i \<in> m" for i using c [OF that] cantor_upper2 [OF w(4), of q] by (intro small) (rule le_trans)
  have "(\<lambda>i\<in>m. (\<lambda>x\<in>cantor(?t,?x). prog(y,x))`code_ent(c,i)`a) = (\<lambda>i\<in>m. prog(y,code_ent(c,i))`a)" for a
    by (rule lam_cong [OF refl]) (simp add: ci)
  then show ?thesis by (subst prog_eq) (simp add: prog_step_def w q)
qed

lemma prog_rec:
  assumes w: "k \<in> \<omega>" "q \<in> \<omega>" "s \<in> \<omega>"
  shows "prog(y,cantor(succ(succ(succ(2))),cantor(k,cantor(q,s)))) =
    (\<lambda>b\<in>succ(k)\<rightarrow>\<omega>. nat_rec(b`k, prog(y,q)`(\<lambda>i\<in>k. b`i), \<lambda>n r. prog(y,s)`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r)))"
proof -
  let ?x = "cantor(k,cantor(q,s))" and ?t = "succ(succ(succ(2)))"
  have e: "?x \<in> cantor(?t,?x)" by (rule cantor_tag) simp_all
  have x: "cantor(q,s) \<le> ?x" by (rule cantor_upper2) simp
  have small: "z \<in> cantor(?t,?x)" if "z \<le> cantor(q,s)" for z
    by (rule ltD [OF lt_trans1 [OF le_trans [OF that x]]]) (rule ltI [OF e], simp add: nat_into_Ord)
  have q: "q \<in> cantor(?t,?x)" "s \<in> cantor(?t,?x)" by (rule small [OF cantor_upper1 [OF w(2)]], rule small [OF cantor_upper2 [OF w(3)]])
  show ?thesis by (subst prog_eq) (simp add: prog_step_def w q)
qed

lemma prog_min:
  assumes w: "k \<in> \<omega>" "q \<in> \<omega>"
  shows "prog(y,cantor(succ(succ(succ(succ(2)))),cantor(k,q))) = (\<lambda>a\<in>k\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> prog(y,q)`snoc(k,a,n) = 0)"
proof -
  let ?x = "cantor(k,q)" and ?t = "succ(succ(succ(succ(2))))"
  have e: "?x \<in> cantor(?t,?x)" by (rule cantor_tag) simp_all
  have q: "q \<in> cantor(?t,?x)"
    by (rule ltD [OF lt_trans1 [OF cantor_upper2 [OF w(2)]]]) (rule ltI [OF e], simp add: nat_into_Ord)
  show ?thesis by (subst prog_eq) (simp add: prog_step_def w q)
qed

lemma progs_closed: "recursive_closed({y},{prog(y,e). e \<in> \<omega>})"
proof -
  let ?R = "{prog(y,e). e \<in> \<omega>}"
  have in_R: "f \<in> ?R" if "prog(y,e) = f" "e \<in> \<omega>" for f e using that by blast
  have comp: "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> ?R"
    if k: "k \<in> \<omega>" and m: "m \<in> \<omega>" and g: "g \<in> ?R" and h: "h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" for k m g h
  proof -
    from g obtain q where q: "q \<in> \<omega>" "g = prog(y,q)" by blast
    let ?b = "\<lambda>i\<in>m. \<mu> e. e \<in> \<omega> \<and> prog(y,e) = h`i"
    have b: "?b`i \<in> \<omega> \<and> prog(y,?b`i) = h`i" if i: "i \<in> m" for i
    proof -
      have "h`i \<in> ?R" using apply_type [OF h i] by blast
      then obtain e where e: "e \<in> \<omega> \<and> prog(y,e) = h`i" by auto
      have "(\<mu> e. e \<in> \<omega> \<and> prog(y,e) = h`i) \<in> \<omega> \<and> prog(y,\<mu> e. e \<in> \<omega> \<and> prog(y,e) = h`i) = h`i"
        using e nat_into_Ord [OF conjunct1 [OF e]] by (rule LeastI [where P = "\<lambda>e. e \<in> \<omega> \<and> prog(y,e) = h`i"])
      then show ?thesis using i by simp
    qed
    then have bw: "\<forall>i\<in>m. ?b`i \<in> \<omega>" by blast
    let ?c = "bar(?b,m)"
    have ce: "code_ent(?c,i) = ?b`i" if "i \<in> m" for i by (rule code_ent_bar [OF m bw that])
    have cs: "code_ent(?c,i) \<le> ?c" if "i \<in> m" for i unfolding ce [OF that] by (rule bar_entry [OF m bw that])
    have eq: "(\<lambda>i\<in>m. prog(y,code_ent(?c,i))`a) = (\<lambda>i\<in>m. h`i`a)" for a
    proof (rule lam_cong [OF refl])
      fix i assume i: "i \<in> m"
      show "prog(y,code_ent(?c,i))`a = h`i`a" unfolding ce [OF i] conjunct2 [OF b [OF i]] ..
    qed
    show ?thesis
    proof (rule in_R)
      show "prog(y,cantor(succ(succ(2)),cantor(k,cantor(m,cantor(q,?c))))) = (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a))"
      proof (rule trans [OF prog_comp [OF k m q(1) bar_type [OF m]]])
        show "code_ent(?c,i) \<le> ?c" if "i \<in> m" for i by (rule cs [OF that])
        show "(\<lambda>a\<in>k\<rightarrow>\<omega>. prog(y,q)`(\<lambda>i\<in>m. prog(y,code_ent(?c,i))`a)) = (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a))" unfolding eq q(2) ..
      qed
    qed simp
  qed
  have rec: "f \<in> ?R"
    if k: "k \<in> \<omega>" and g: "g \<in> ?R" and h: "h \<in> ?R" and f: "f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>"
      and e: "\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))" for k g h f
  proof -
    from g h obtain q s where q: "q \<in> \<omega>" "g = prog(y,q)" and s: "s \<in> \<omega>" "h = prog(y,s)" by blast
    note rec_explicit [OF f e, symmetric]
    then show ?thesis unfolding q(2) s(2) by (intro in_R [OF trans [OF prog_rec [OF k q(1) s(1)]]]) simp_all
  qed
  have min: "f \<in> ?R"
    if k: "k \<in> \<omega>" and g: "g \<in> ?R" and f: "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>"
      and e: "\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)" for k g f
  proof -
    from g obtain q where q: "q \<in> \<omega>" "g = prog(y,q)" by blast
    note min_explicit [OF f e, symmetric]
    then show ?thesis unfolding q(2) by (intro in_R [OF trans [OF prog_min [OF k q(1)]]]) simp_all
  qed
  show ?thesis unfolding recursive_closed_def
  proof (intro conjI ballI allI impI)
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> ?R" if "k \<in> \<omega>" for k by (rule in_R [OF prog_values(1) [OF that]]) simp
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> ?R" by (rule in_R [OF prog_values(2) [OF nat_0I]]) simp
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> ?R" if "k \<in> \<omega>" "i \<in> k" for k i
      by (rule in_R [OF prog_values(3) [OF that(1) subsetD [OF nat_subset_omega [OF that(1)] that(2)]]]) simp
    have "(\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> ?R" by (rule in_R [OF prog_values(4) [OF nat_0I]]) simp
    then show "(\<lambda>a\<in>1\<rightarrow>\<omega>. z`(a`0)) \<in> ?R" if z: "z \<in> {y}" for z using z by (elim singletonE) (simp only:)
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> ?R"
      if "k \<in> \<omega>" "m \<in> \<omega>" "g \<in> ?R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" for k m g h using that by (intro comp) blast+
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> ?R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n))))" for k g h f
    proof (rule rec [OF k])
      show "g \<in> ?R" by (rule IntD1 [OF conjunct1 [OF c]])
      show "h \<in> ?R" by (rule IntD1 [OF conjunct1 [OF conjunct2 [OF c]]])
      show "f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF conjunct2 [OF c]]])
      show "\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))"
        by (rule conjunct2 [OF conjunct2 [OF conjunct2 [OF c]]])
    qed
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0))" for k g f
    proof (rule min [OF k])
      show "g \<in> ?R" by (rule IntD1 [OF conjunct1 [OF c]])
      show "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF c]])
      show "\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)" by (rule conjunct2 [OF conjunct2 [OF c]])
    qed
  qed
qed

lemma not_everything_is_recursive: "\<exists>f \<in> \<omega> \<rightarrow> \<omega>. \<not> recursive_in({y},1,\<lambda>a\<in>1\<rightarrow>\<omega>. f`(a`0))"
proof
  let ?f = "\<lambda>e\<in>\<omega>. if prog(y,e) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega> then succ(prog(y,e)`(\<lambda>i\<in>1. e)) else 0"
  have t: "(\<lambda>i\<in>1. e) \<in> 1 \<rightarrow> \<omega>" if "e \<in> \<omega>" for e using that by (intro lam_type)
  show f: "?f \<in> \<omega> \<rightarrow> \<omega>"
  proof (rule lam_type)
    fix e assume "e \<in> \<omega>"
    then show "(if prog(y,e) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega> then succ(prog(y,e)`(\<lambda>i\<in>1. e)) else 0) \<in> \<omega>" using apply_type [OF _ t] by simp
  qed
  show "\<not> recursive_in({y},1,\<lambda>a\<in>1\<rightarrow>\<omega>. ?f`(a`0))"
  proof
    let ?g = "\<lambda>a\<in>1\<rightarrow>\<omega>. ?f`(a`0)"
    assume r: "recursive_in({y},1,?g)"
    then have gt: "?g \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" and "?g \<in> {prog(y,e). e \<in> \<omega>}" using progs_closed unfolding recursive_in_def by blast+
    then obtain e where e: "e \<in> \<omega>" "?g = prog(y,e)" by blast
    have "?g`(\<lambda>i\<in>1. e) = ?f`e" using t [OF e(1)] by simp
    also have "?f`e = succ(prog(y,e)`(\<lambda>i\<in>1. e))" using e(1) gt unfolding e(2) by simp
    finally have "prog(y,e)`(\<lambda>i\<in>1. e) = succ(prog(y,e)`(\<lambda>i\<in>1. e))" unfolding e(2) .
    then have "prog(y,e)`(\<lambda>i\<in>1. e) \<in> prog(y,e)`(\<lambda>i\<in>1. e)" by (rule ssubst) (rule succI1)
    then show False by (rule mem_irrefl)
  qed
qed

section \<open>Ordinal definability\<close>

text \<open>Familiar sets are ordinal definable. A set that cannot be well-ordered has a member that is not
  definable from ordinals and the parameters \<open>ps\<close>.\<close>

lemma familiar_sets_OD: "OD([],\<omega>)" "OD([],Pow(\<omega>))" "OD([],\<omega>\<^sub>1)" "OD([],Vset(\<omega> ++ \<omega>))" "OD([],\<omega> \<rightarrow> \<omega>)"
proof -
  have n: "OD([],\<omega>)" by (rule OD0_ordinal) simp
  then show "OD([],\<omega>)" .
  show "OD([],Pow(\<omega>))" by (rule OD0_closed1 [OF _ n], intro defn)
  show "OD([],\<omega>\<^sub>1)" by (rule OD0_closed1 [OF _ n], intro defn)
  show "OD([],Vset(\<omega> ++ \<omega>))" by (rule OD0_closed1 [OF _ n], intro defn)
  show "OD([],\<omega> \<rightarrow> \<omega>)" by (rule OD0_closed1 [OF _ n], intro defn)
qed

lemma not_everything_OD: assumes "\<not> (\<exists>r. well_ord(A,r))" shows "\<exists>y\<in>A. \<not> OD(ps,y)"
  using OD_order_wo [of A ps] assms by blast

text \<open>A function or a tree that is recursive in \<open>y\<close> is ordinal definable from \<open>y\<close>.\<close>

lemma recursive_implies_OD:
  "y \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> recursive_in({y},k,f) \<Longrightarrow> OD([y],f)" "y \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> recursive_tree(y,T) \<Longrightarrow> OD([y],T)"
  by (rule recursive_in_OD, assumption+, rule recursive_tree_OD, assumption+)

section \<open>Names and their values\<close>

lemma value_of_empty_name: "val(G,0) = 0"
  using val_mem [of _ G 0] by blast

lemma value_of_one_pair: "val(G,{\<langle>0,p\<rangle>}) = (if p \<in> G then {0} else 0)"
  by (rule equalityI) (auto simp: val_mem value_of_empty_name)

lemma name_with_one_pair: "P_name(P,{\<langle>0,p\<rangle>}) \<longleftrightarrow> p \<in> P"
proof
  assume "P_name(P,{\<langle>0,p\<rangle>})"
  from P_name_mem [OF this, of "\<langle>0,p\<rangle>"] show "p \<in> P" by simp
next
  assume "p \<in> P"
  moreover have "P_name(P,0)" by (rule P_name_I) simp
  ultimately show "P_name(P,{\<langle>0,p\<rangle>})" by (intro P_name_I) simp
qed

lemma not_a_name: "\<not> P_name(P,{0})"
proof
  assume "P_name(P,{0})"
  from P_name_mem [OF this, of 0] show False by (auto dest: sym)
qed

section \<open>Inner models\<close>

text \<open>V is an inner model, and in V the statements restricted to a class are the statements themselves.\<close>

lemma V_is_an_inner_model: "inner_model(\<lambda>x. True)"
proof (rule inner_model_I)
  fix A
  have "Transset(eclose(A))" "A \<subseteq> eclose(A)" by (rule Transset_eclose, rule arg_subset_eclose)
  then show "\<exists>Y. True \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). True)" by blast
qed simp

lemma restricted_to_V:
  "WOC_in(\<lambda>x. True) \<longleftrightarrow> WOC" "SVC_in(\<lambda>x. True,T) \<longleftrightarrow> SVC(T)" "AC_in(\<lambda>x. True) \<longleftrightarrow> (\<forall>A. \<exists>r. well_ord(A,r))"
  unfolding WOC_in_def meaning_of_WOC SVC_in_def SVC_def AC_in_def by simp_all

text \<open>A class whose members are the members of a set is not an inner model.\<close>

lemma no_set_is_an_inner_model: "\<not> inner_model(\<lambda>x. x \<in> T)"
proof
  assume "inner_model(\<lambda>x. x \<in> T)"
  from inner_model_ordinals [OF this Ord_rank] have "rank(T) \<in> T" .
  then have "rank(rank(T)) < rank(T)" by (rule rank_lt)
  then show False unfolding rank_of_Ord [OF Ord_rank] by (rule lt_irrefl)
qed

text \<open>\<open>L(0)\<close> is Goedel's class L as Isabelle's library defines it.\<close>

lemma L_of_0: "L_from(0,x) \<longleftrightarrow> L(x)"
proof
  have L: "inner_model(L)"
  proof (rule inner_model_I)
    show "L(y)" if "L(x)" "y \<in> x" for x y using that(2,1) by (rule transL)
    fix A assume A: "\<And>x. x \<in> A \<Longrightarrow> L(x)"
    let ?b = "\<lambda>x. \<mu> i. x \<in> Lset(i)"
    let ?\<beta> = "\<Union>x\<in>A. ?b(x)"
    have \<beta>: "Ord(?\<beta>)" by (intro Ord_UN Ord_Least)
    have "x \<in> Lset(?\<beta>)" if x: "x \<in> A" for x
    proof -
      from A [OF x] obtain i where "Ord(i)" "x \<in> Lset(i)" unfolding L_def by blast
      then have 1: "x \<in> Lset(?b(x))" by (rule LeastI [rotated])
      have "?b(x) \<subseteq> ?\<beta>" using x by blast
      from subsetD [OF Lset_mono [OF this] 1] show ?thesis .
    qed
    then have "A \<subseteq> Lset(?\<beta>)" by blast
    moreover have "Lset(?\<beta>) - 0 \<in> DPow(Lset(?\<beta>))" by (rule Compl_in_DPow [OF empty_in_DPow])
    then have "Lset(?\<beta>) \<in> Lset(succ(?\<beta>))" unfolding Lset_succ by simp
    then have "L(Lset(?\<beta>))" using \<beta> unfolding L_def by blast
    moreover have "L(Z)" if "Z \<in> DPow'(Lset(?\<beta>))" for Z
      using that \<beta> unfolding DPow_eq_DPow' [OF Transset_Lset, symmetric] Lset_succ [symmetric] L_def by blast
    ultimately show "\<exists>Y. L(Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). L(Z))" using Transset_Lset by blast
  qed
  show "L(x)" if "L_from(0,x)" using L transL [OF nat_0I L_nat] that by (rule L_from_least)
  show "L_from(0,x)" if x: "L(x)"
  proof -
    interpret inner "L_from(0)" by unfold_locales (rule L_from_inner_model)
    from x obtain i where i: "Ord(i)" "x \<in> Lset(i)" unfolding L_def by blast
    have "FN(L_from(0), \<lambda>d. (\<lambda>x e. Lset(x))(fst(d),snd(d)))"
    proof (rule eps_recursion [of "\<lambda>x f e. \<Union>y\<in>x. DPow'(f`y)" "\<lambda>x e. Lset(x)"])
      show "FN(L_from(0), \<lambda>d. \<Union>y\<in>fst(d). DPow'(fst(snd(d))`y))" by (intro closure)
      show "Lset(x) = (\<Union>y\<in>x. DPow'((\<lambda>y\<in>x. Lset(y))`y))" for x
        by (subst Lset) (simp add: DPow_eq_DPow' [OF Transset_Lset])
    qed
    from FN_N [OF this N_pair [OF N_Ord [OF i(1)] N_0]] have "L_from(0,Lset(i))" by simp
    with i(2) show ?thesis by (rule mem_N)
  qed
qed

text \<open>Adjoining a set that is already in \<open>M\<close> gives \<open>M\<close> again.\<close>

lemma adjoin_nothing: assumes M: "inner_model(M)" and X: "M(X)" shows "Adjoin(M,X,x) \<longleftrightarrow> M(x)"
  using Adjoin_least [OF M M _ X, of x] Adjoin_extends [of M x X] by blast

text \<open>Choice in \<open>M\<close> implies WOC in \<open>M\<close>. So HOD satisfies WOC, whether or not V does.\<close>

lemma choice_in_M_implies_WOC_in_M: assumes M: "inner_model(M)" and ac: "AC_in(M)" shows "WOC_in(M)"
  unfolding WOC_in_def
proof (intro allI impI, elim conjE)
  interpret inner M using M by unfold_locales
  fix \<eta> A assume \<eta>: "Ord(\<eta>)" and A: "M(A)" and ne: "\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0"
  have "M(\<Union>\<xi>\<in>\<eta>. A`\<xi>)" by (rule N_by, intro closure FN_const [OF A] FN_const [OF N_Ord [OF \<eta>]])
  with ac obtain r where r: "M(r)" "well_ord(\<Union>\<xi>\<in>\<eta>. A`\<xi>, r)" unfolding AC_in_def by blast
  have "M(\<lambda>\<xi>\<in>\<eta>. least_in(A`\<xi>,r))" by (rule N_by, intro closure FN_const [OF A] FN_const [OF N_Ord [OF \<eta>]] FN_const [OF r(1)])
  moreover have "\<forall>\<xi>\<in>\<eta>. (\<lambda>\<xi>\<in>\<eta>. least_in(A`\<xi>,r))`\<xi> \<in> A`\<xi>"
  proof
    fix \<xi> assume \<xi>: "\<xi> \<in> \<eta>"
    have "least_in(A`\<xi>,r) \<in> A`\<xi>" using \<xi> ne by (intro least_in_mem [OF r(2)]) blast+
    then show "(\<lambda>\<xi>\<in>\<eta>. least_in(A`\<xi>,r))`\<xi> \<in> A`\<xi>" using \<xi> by simp
  qed
  ultimately show "\<exists>g. M(g) \<and> (\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> A`\<xi>)" by blast
qed

lemma HOD_satisfies_WOC: "WOC_in(HOD([]))"
  using HOD_model by (rule choice_in_M_implies_WOC_in_M)

text \<open>\<open>SEP(N,P)\<close> is the instance of Separation in \<open>N\<close> for the property \<open>P\<close>. \<open>FN(N,F)\<close> says that \<open>F\<close> takes members of \<open>N\<close> to
  members of \<open>N\<close> and that Separation holds in \<open>N\<close> for the relation \<open>x = F(e)\<close>.\<close>

lemma SEP_and_FN:
  "SEP(N,P) \<longleftrightarrow> (\<forall>A. N(A) \<longrightarrow> N({x \<in> A. P(x)}))"
  "FN(N,F) \<longleftrightarrow> (\<forall>e. N(e) \<longrightarrow> N(F(e))) \<and> SEP(N, \<lambda>d. fst(d) = F(snd(d)))"
  unfolding SEP_def FNK_def by (rule iff_refl)+

text \<open>The axioms of ZF hold in every inner model. The predicates \<open>extensionality\<close>, \<open>foundation_ax\<close>, \<open>upair_ax\<close>,
  \<open>Union_ax\<close>, \<open>power_ax\<close>, \<open>separation\<close> and \<open>strong_replacement\<close> are the library's versions of the axioms, with all
  quantifiers restricted to the class. Infinity follows from \<open>\<omega>\<close> being in the class.\<close>

lemma inner_models_satisfy_ZF:
  assumes "inner_model(N)"
  shows "Ord(\<alpha>) \<Longrightarrow> N(\<alpha>)"
    and "extensionality(N) \<and> foundation_ax(N) \<and> upair_ax(N) \<and> Union_ax(N) \<and> power_ax(N) \<and> N(\<omega>)"
    and "SEP(N,P) \<Longrightarrow> separation(N,P)"
    and "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> strong_replacement(N,R)"
proof -
  show "Ord(\<alpha>) \<Longrightarrow> N(\<alpha>)" by (rule inner_model_ordinals [OF assms])
  show "extensionality(N) \<and> foundation_ax(N) \<and> upair_ax(N) \<and> Union_ax(N) \<and> power_ax(N) \<and> N(\<omega>)"
    by (intro conjI inner_model_axioms [OF assms])
  show "SEP(N,P) \<Longrightarrow> separation(N,P)" by (rule inner_model_separation(1) [OF assms, THEN iffD1])
  show "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> strong_replacement(N,R)" by (rule inner_model_replacement [OF assms])
qed

text \<open>Separation and Replacement are schemes. The preceding lemma proves the instances for every property with \<open>SEP(N,\<sqdot>)\<close>.
  The next one says that every formula has that property: atomic formulas do, and the property is preserved by negation,
  conjunction and quantification over \<open>N\<close>. Several variables are given as one variable \<open>e\<close>, and are obtained from it
  by \<open>fst\<close> and \<open>snd\<close>. Parameters from \<open>N\<close> are allowed.\<close>

lemma every_formula_has_SEP:
  assumes "inner_model(N)"
  shows "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) \<in> G(e))"
    and "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) = G(e))"
    and "SEP(N,P) \<Longrightarrow> SEP(N, \<lambda>e. \<not> P(e))"
    and "SEP(N,P) \<Longrightarrow> SEP(N,Q) \<Longrightarrow> SEP(N, \<lambda>e. P(e) \<and> Q(e))"
    and "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> SEP(N, \<lambda>e. \<exists>x. N(x) \<and> R(x,e))"
    and "FN(N, \<lambda>e. e)" "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. fst(F(e)))" "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. snd(F(e)))"
    and "N(c) \<Longrightarrow> FN(N, \<lambda>e. c)"
proof -
  note r = inner_model_separation(2-) [OF assms]
  show "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) \<in> G(e))" by (rule r(1))
  show "FN(N,F) \<Longrightarrow> FN(N,G) \<Longrightarrow> SEP(N, \<lambda>e. F(e) = G(e))" by (rule r(2))
  show "SEP(N,P) \<Longrightarrow> SEP(N, \<lambda>e. \<not> P(e))" by (rule r(3))
  show "SEP(N,P) \<Longrightarrow> SEP(N,Q) \<Longrightarrow> SEP(N, \<lambda>e. P(e) \<and> Q(e))" by (rule r(4))
  show "SEP(N, \<lambda>d. R(fst(d),snd(d))) \<Longrightarrow> SEP(N, \<lambda>e. \<exists>x. N(x) \<and> R(x,e))" by (rule r(5))
  show "FN(N, \<lambda>e. e)" by (rule r(6))
  show "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. fst(F(e)))" by (rule r(7))
  show "FN(N,F) \<Longrightarrow> FN(N, \<lambda>e. snd(F(e)))" by (rule r(8))
  show "N(c) \<Longrightarrow> FN(N, \<lambda>e. c)" by (rule r(9))
qed

section \<open>The model V as an inner model of a larger universe\<close>

text \<open>If V is the whole universe, then \<open>OD_in(V,\<sqdot>)\<close> and \<open>HOD_in(V,\<sqdot>)\<close> are OD and HOD, \<open>Seg(V,\<alpha>)\<close> is \<open>V_\<alpha>\<close>, and a filter is generic
  over HOD in the sense of \<open>generic_over\<close> if and only if it is so in the sense of \<open>generic_over_HOD\<close>.\<close>

lemma V_is_the_universe:
  "Seg(\<lambda>x. True, \<alpha>) = Vset(\<alpha>)" "OD_in(\<lambda>x. True, y) \<longleftrightarrow> OD([],y)" "HOD_in(\<lambda>x. True, x) \<longleftrightarrow> HOD([],x)"
  "generic_over(HOD([]),P,leq,G) \<longleftrightarrow> generic_over_HOD(P,leq,G)"
  by (rule Seg_universe, rule OD_universe, rule HOD_universe) (unfold generic_over_def generic_over_HOD_def, rule iff_refl)

section \<open>Finite conditions and generic filters\<close>

text \<open>\<open>Fn(X)\<close> is the library's set of finite partial functions from \<open>\<omega>\<close> to \<open>X\<close>.\<close>

lemma Fn_is_the_library_notion: "Fn(X) = \<omega> -||> X"
proof (rule equalityI)
  show "\<omega> -||> X \<subseteq> Fn(X)"
  proof
    fix p assume "p \<in> \<omega> -||> X"
    then show "p \<in> Fn(X)"
    proof induct
      case emptyI show ?case by (rule Fn_0)
    next
      case (consI i x p) then show ?case by (intro Fn_extend)
    qed
  qed
  have "p \<in> Fin(\<omega> \<times> X) \<Longrightarrow> function(p) \<longrightarrow> p \<in> \<omega> -||> X" for p
  proof (induct rule: Fin_induct)
    case 0 show ?case by (intro impI FiniteFun.emptyI)
  next
    case (cons z p)
    show ?case
    proof
      assume f: "function(cons(z,p))"
      then have "function(p)" unfolding function_def by blast
      with cons(4) have p: "p \<in> \<omega> -||> X" by blast
      from cons(1) obtain i x where z: "z = \<langle>i,x\<rangle>" "i \<in> \<omega>" "x \<in> X" by blast
      have "i \<notin> domain(p)"
      proof
        assume "i \<in> domain(p)"
        then obtain y where y: "\<langle>i,y\<rangle> \<in> p" by blast
        then have "x = y" using f unfolding function_def z(1) by blast
        then show False using y cons(3) z(1) by blast
      qed
      then show "cons(z,p) \<in> \<omega> -||> X" unfolding z(1) using z p by (intro FiniteFun.consI)
    qed
  qed
  then show "Fn(X) \<subseteq> \<omega> -||> X" unfolding Fn_def by blast
qed

text \<open>If \<open>X\<close> has two members, then no member of \<open>M\<close> is a filter that is generic over \<open>M\<close> for \<open>Fn(X)\<close>. This is why V is
  not the whole universe in Theorem D.\<close>

lemma generic_filters_are_new:
  assumes M: "inner_model(M)" and X: "M(X)" "a \<in> X" "b \<in> X" "a \<noteq> b" and G: "generic_over(M,Fn(X),Fn_order(X),G)"
  shows "\<not> M(G)"
proof
  assume m: "M(G)"
  interpret inner M using M by unfold_locales
  let ?D = "Fn(X) - G"
  have "M(?D)" by (rule N_by, intro closure FN_const [OF X(1)] FN_const [OF m])
  moreover have "dense_in(Fn(X),Fn_order(X),?D)" unfolding dense_in_def
  proof (intro conjI ballI)
    show "?D \<subseteq> Fn(X)" by blast
    fix p assume p: "p \<in> Fn(X)"
    from Fn_bounded [OF p] obtain n where n: "n \<in> \<omega>" "domain(p) \<subseteq> n" by blast
    then have i: "n \<notin> domain(p)" by (blast dest: mem_irrefl)
    let ?q = "\<lambda>x. cons(\<langle>n,x\<rangle>,p)"
    have q: "?q(x) \<in> Fn(X)" if "x \<in> X" for x by (rule Fn_extend [OF p n(1) i that])
    have "\<not> (?q(a) \<in> G \<and> ?q(b) \<in> G)"
    proof
      assume "?q(a) \<in> G \<and> ?q(b) \<in> G"
      then obtain s where s: "s \<in> G" "\<langle>s,?q(a)\<rangle> \<in> Fn_order(X)" "\<langle>s,?q(b)\<rangle> \<in> Fn_order(X)"
        using G unfolding generic_over_def filter_on_def by blast
      then have "\<langle>n,a\<rangle> \<in> s" "\<langle>n,b\<rangle> \<in> s" "s \<in> Fn(X)" unfolding Fn_order_iff by blast+
      then have "a = b" using function_eq [OF FnD(2)] by blast
      with X(4) show False ..
    qed
    then have "?q(a) \<in> ?D \<or> ?q(b) \<in> ?D" using q X by blast
    moreover have "\<langle>?q(x),p\<rangle> \<in> Fn_order(X)" if "x \<in> X" for x unfolding Fn_order_iff using q [OF that] p by blast
    ultimately show "\<exists>d\<in>?D. \<langle>d,p\<rangle> \<in> Fn_order(X)" using X by blast
  qed
  ultimately have "?D \<inter> G \<noteq> 0" using G unfolding generic_over_def by blast
  then show False by blast
qed

text \<open>If the set of all subsets of \<open>P\<close> that are in \<open>M\<close> is countable in the universe, then every \<open>p \<in> P\<close> belongs to a filter that
  is generic over \<open>M\<close>. In this case the statements about generic filters are not empty.\<close>

lemma generic_filters_exist:
  assumes M: "inner_model(M)" and P: "M(P)" "forcing_notion(P,leq,top)" and p: "p \<in> P"
    and h: "h \<in> inj({D \<in> Pow(P). M(D)}, \<omega>)"
  shows "\<exists>G. generic_over(M,P,leq,G) \<and> p \<in> G"
proof -
  interpret inner M using M by unfold_locales
  let ?W = "{D \<in> Pow(P). M(D)}"
  have refl: "\<langle>q,q\<rangle> \<in> leq" if "q \<in> P" for q using P(2) that unfolding forcing_notion_def by blast
  have trans: "\<langle>q,r\<rangle> \<in> leq \<Longrightarrow> \<langle>r,s\<rangle> \<in> leq \<Longrightarrow> \<langle>q,s\<rangle> \<in> leq" for q r s using P(2) unfolding forcing_notion_def by blast
  have sing: "{q} \<in> ?W" if q: "q \<in> P" for q
  proof -
    have m: "M(q)" using q P(1) by (rule mem_N)
    have "M({q})" by (rule N_by, intro closure FN_const [OF m])
    then show ?thesis using q by blast
  qed
  let ?w = "\<lambda>q. h`{q}"
  have w: "?w(q) \<in> \<omega>" if "q \<in> P" for q using inj_is_fun [OF h] sing [OF that] by (rule apply_type)
  have w1: "q = r" if "q \<in> P" "r \<in> P" "?w(q) = ?w(r)" for q r
    using inj_apply_equality [OF h that(3) sing [OF that(1)] sing [OF that(2)]] by blast
  let ?A = "\<lambda>q n. {r \<in> P. \<langle>r,q\<rangle> \<in> leq \<and> (\<forall>D\<in>?W. h`D = n \<and> dense_in(P,leq,D) \<longrightarrow> r \<in> D)}"
  let ?c = "\<lambda>q n. THE r. r \<in> ?A(q,n) \<and> (\<forall>s\<in>?A(q,n). ?w(r) \<le> ?w(s))"
  have A: "?A(q,n) \<noteq> 0" if q: "q \<in> P" for q n
  proof (cases "\<exists>D\<in>?W. h`D = n \<and> dense_in(P,leq,D)")
    case True
    then obtain D where D: "D \<in> ?W" "h`D = n" "dense_in(P,leq,D)" by blast
    from D(3) q obtain r where r: "r \<in> D" "\<langle>r,q\<rangle> \<in> leq" unfolding dense_in_def by blast
    have "r \<in> E" if "E \<in> ?W" "h`E = n" for E
      using inj_apply_equality [OF h _ that(1) D(1)] that(2) D(2) r(1) by simp
    then have "r \<in> ?A(q,n)" using r D(1) by blast
    then show ?thesis by blast
  next
    case False
    then have "q \<in> ?A(q,n)" using q refl by blast
    then show ?thesis by blast
  qed
  have c: "?c(q,n) \<in> ?A(q,n)" if q: "q \<in> P" for q n
  proof -
    let ?m = "\<mu> k. \<exists>r\<in>?A(q,n). k = ?w(r)"
    from A [OF q, of n] obtain r where r: "r \<in> ?A(q,n)" by blast
    then have "?w(r) \<in> \<omega>" using w by blast
    then have o: "Ord(?w(r))" by (rule nat_into_Ord)
    have "\<exists>r\<in>?A(q,n). ?m = ?w(r)" by (rule LeastI [OF _ o]) (use r in blast)
    then obtain s where s: "s \<in> ?A(q,n)" "?m = ?w(s)" by blast
    have l: "?w(s) \<le> ?w(t)" if t: "t \<in> ?A(q,n)" for t
    proof -
      have "Ord(?w(t))" using t w by (blast intro: nat_into_Ord)
      then have "?m \<le> ?w(t)" by (rule Least_le [rotated]) (use t in blast)
      then show ?thesis unfolding s(2) .
    qed
    have "\<exists>!r. r \<in> ?A(q,n) \<and> (\<forall>s\<in>?A(q,n). ?w(r) \<le> ?w(s))"
    proof (rule ex1I [of _ s])
      show "s \<in> ?A(q,n) \<and> (\<forall>t\<in>?A(q,n). ?w(s) \<le> ?w(t))" using s(1) l by blast
      show "r = s" if r: "r \<in> ?A(q,n) \<and> (\<forall>t\<in>?A(q,n). ?w(r) \<le> ?w(t))" for r
      proof (rule w1)
        show "?w(r) = ?w(s)" by (rule le_anti_sym [OF bspec [OF conjunct2 [OF r] s(1)] l [OF conjunct1 [OF r]]])
        show "r \<in> P" "s \<in> P" using r s(1) by blast+
      qed
    qed
    from theI [OF this] show ?thesis by (rule conjunct1)
  qed
  have "\<exists>f. f`0 = p \<and> (\<forall>n\<in>\<omega>. f`succ(n) = ?c(f`n,n))"
  proof (intro exI conjI ballI)
    let ?f = "\<lambda>n\<in>\<omega>. nat_rec(n, p, \<lambda>k r. ?c(r,k))"
    show "?f`0 = p" by (simp only: beta nat_0I nat_rec_0)
    show "?f`succ(n) = ?c(?f`n,n)" if "n \<in> \<omega>" for n using that by (simp only: beta nat_succI nat_rec_succ)
  qed
  then obtain f where f: "f`0 = p" "\<forall>n\<in>\<omega>. f`succ(n) = ?c(f`n,n)" by blast
  have next_one: "f`succ(n) \<in> ?A(f`n,n)" if n: "n \<in> \<omega>" "f`n \<in> P" for n
    unfolding bspec [OF f(2) n(1)] using n(2) by (rule c)
  have fP: "f`n \<in> P" if "n \<in> \<omega>" for n using that
  proof induct
    case 0 show ?case unfolding f(1) by (rule p)
  next
    case (succ n) show ?case using next_one [OF succ] by blast
  qed
  have dec: "\<langle>f`(m #+ n),f`n\<rangle> \<in> leq" if n: "n \<in> \<omega>" and m: "m \<in> \<omega>" for m n using m
  proof induct
    case 0 show ?case using n refl [OF fP [OF n]] by simp
  next
    case (succ m)
    have mn: "m #+ n \<in> \<omega>" by simp
    have "\<langle>f`succ(m #+ n),f`(m #+ n)\<rangle> \<in> leq" using next_one [OF mn fP [OF mn]] by blast
    from trans [OF this succ(2)] show ?case by simp
  qed
  have low: "\<langle>f`n,f`m\<rangle> \<in> leq" if "m \<in> \<omega>" "n \<in> \<omega>" "m \<le> n" for m n
    using dec [OF that(1), of "n #- m"] add_diff_inverse2 [OF that(3,2)] by simp
  let ?G = "{r \<in> P. \<exists>n\<in>\<omega>. \<langle>f`n,r\<rangle> \<in> leq}"
  have mem: "f`n \<in> ?G" if "n \<in> \<omega>" for n using fP [OF that] refl [OF fP [OF that]] that by blast
  have "filter_on(P,leq,?G)" unfolding filter_on_def
  proof (intro conjI ballI impI)
    show "?G \<subseteq> P" by blast
    show "?G \<noteq> 0" using mem [OF nat_0I] by blast
    show "s \<in> ?G" if "r \<in> ?G" "s \<in> P" "\<langle>r,s\<rangle> \<in> leq" for r s using that trans by blast
    fix r s assume "r \<in> ?G" "s \<in> ?G"
    then obtain m n where mn: "m \<in> \<omega>" "\<langle>f`m,r\<rangle> \<in> leq" "n \<in> \<omega>" "\<langle>f`n,s\<rangle> \<in> leq" by blast
    let ?k = "m \<union> n"
    have k: "?k \<in> \<omega>" "m \<le> ?k" "n \<le> ?k" using nat_max [OF mn(1,3)] by blast+
    have "\<langle>f`?k,r\<rangle> \<in> leq" by (rule trans [OF low [OF mn(1) k(1,2)] mn(2)])
    moreover have "\<langle>f`?k,s\<rangle> \<in> leq" by (rule trans [OF low [OF mn(3) k(1,3)] mn(4)])
    ultimately show "\<exists>t\<in>?G. \<langle>t,r\<rangle> \<in> leq \<and> \<langle>t,s\<rangle> \<in> leq" using mem [OF k(1)] by blast
  qed
  moreover have "D \<inter> ?G \<noteq> 0" if D: "M(D)" "dense_in(P,leq,D)" for D
  proof -
    have W: "D \<in> ?W" using D unfolding dense_in_def by blast
    have n: "h`D \<in> \<omega>" using inj_is_fun [OF h] W by (rule apply_type)
    have "f`succ(h`D) \<in> D" using next_one [OF n fP [OF n]] W D(2) by blast
    then show ?thesis using mem [OF nat_succI [OF n]] by blast
  qed
  moreover have "p \<in> ?G" using mem [OF nat_0I] unfolding f(1) .
  ultimately show ?thesis unfolding generic_over_def by blast
qed

section \<open>Names, symmetric systems and forcing\<close>

text \<open>The canonical name of \<open>x\<close> has the value \<open>x\<close>, automorphisms do not move it, and its name rank is the rank of \<open>x\<close>.\<close>

lemma canonical_names:
  "top \<in> G \<Longrightarrow> val(G,check(top,x)) = x" "top \<in> P \<Longrightarrow> P_name(P,check(top,x))"
  "a`top = top \<Longrightarrow> act(a,check(top,x)) = check(top,x)" "name_rank(check(top,x)) = rank(x)"
proof -
  show "top \<in> G \<Longrightarrow> val(G,check(top,x)) = x" by (rule check_val)
  show "top \<in> P \<Longrightarrow> P_name(P,check(top,x))" by (rule check_name)
  show "a`top = top \<Longrightarrow> act(a,check(top,x)) = check(top,x)" by (rule check_act)
  show "name_rank(check(top,x)) = rank(x)"
  proof (rule eps_induct [of _ x])
    fix x assume IH: "\<forall>y\<in>x. name_rank(check(top,y)) = rank(y)"
    have "name_rank(check(top,x)) = (\<Union>y\<in>x. succ(name_rank(check(top,y))))"
      by (subst name_rank_eq, subst check_eq) simp
    also have "\<dots> = (\<Union>y\<in>x. succ(rank(y)))" by (rule UN_cong [OF refl]) (use IH in simp)
    also have "\<dots> = rank(x)" by (rule rank [symmetric])
    finally show "name_rank(check(top,x)) = rank(x)" .
  qed
qed

text \<open>The group whose only member is the identity gives a symmetric system. All names are hereditarily symmetric for it,
  and the symmetric extension is the full extension \<open>M[G]\<close>.\<close>

lemma trivial_symmetric_system:
  assumes "inner_model(M)" "M(P)" "M(leq)" "forcing_notion(P,leq,top)"
  shows "symmetric_system_in(M,P,leq,top,{id(P)},{{id(P)}})"
    and "HS_name(P,{id(P)},{{id(P)}},\<tau>) \<longleftrightarrow> P_name(P,\<tau>)"
    and "Symmetric_extension(M,P,{id(P)},{{id(P)}},G,x) \<longleftrightarrow> Extension(M,P,G,x)"
  by (rule trivial_system [OF assms], rule HS_trivial, rule iff_sym [OF Extension_symmetric])

text \<open>The names \<open>\<tau>\<close> and \<open>\<sigma>\<close> have the same value at a generic filter \<open>G\<close> if and only if some \<open>p \<in> G\<close> forces \<open>\<tau> = \<sigma>\<close>.\<close>

lemma forced_equality_is_truth:
  assumes "inner_model(M)" "M(P)" "M(leq)" "forcing_notion(P,leq,top)" "generic_over(M,P,leq,G)"
    and "M(\<tau>)" "M(\<sigma>)" "P_name(P,\<tau>)" "P_name(P,\<sigma>)"
  shows "(\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)) \<longleftrightarrow> val(G,\<tau>) = val(G,\<sigma>)"
proof -
  interpret generic M P leq top G using assms(1-5) by unfold_locales
  show ?thesis using assms(6-9) by (rule truth_equal)
qed

text \<open>The name \<open>{\<langle>0,p\<rangle>}\<close> with \<open>p = {\<langle>0,a\<rangle>}\<close> is supported by \<open>{0}\<close> but not by the empty set.\<close>

lemma a_name_with_support:
  assumes a: "a \<in> X"
  shows "supports(X,{0},{\<langle>0,{\<langle>0,a\<rangle>}\<rangle>})" "\<not> supports(X,0,{\<langle>0,{\<langle>0,a\<rangle>}\<rangle>})" "hereditarily_supported(X,{\<langle>0,{\<langle>0,a\<rangle>}\<rangle>})"
proof -
  let ?p = "{\<langle>0,a\<rangle>}"
  let ?\<rho> = "{\<langle>0,?p\<rangle>}"
  have p: "?p \<in> Fn(X)" using Fn_extend [OF Fn_0 nat_0I _ a] by simp
  have act: "act(Fn_auto(X,f),?\<rho>) = {\<langle>0,{\<langle>f`0,a\<rangle>}\<rangle>}" if f: "f \<in> Perms" for f
  proof -
    have "act(Fn_auto(X,f),?\<rho>) = {\<langle>act(Fn_auto(X,f),0),Fn_auto(X,f)`?p\<rangle>}" by (subst act_eq) simp
    then show ?thesis unfolding act_0 Fn_auto_def using p by (simp add: shift_def)
  qed
  show s: "supports(X,{0},?\<rho>)" unfolding supports_def using act by simp
  show "\<not> supports(X,0,?\<rho>)"
  proof
    assume "supports(X,0,?\<rho>)"
    moreover have w: "swap(0,1) \<in> Perms" by (rule swap_Perms) simp_all
    ultimately have "act(Fn_auto(X,swap(0,1)),?\<rho>) = ?\<rho>" unfolding supports_def by blast
    then have "{\<langle>swap(0,1)`0,a\<rangle>} = {\<langle>0,a\<rangle>}" unfolding act [OF w] by blast
    then have "swap(0,1)`0 = 0" by blast
    then show False using swap_values(1) [of 0 1] by simp
  qed
  have z: "{0} \<in> Fin(\<omega>)" by (intro Fin.intros) simp
  have "supports(X,0,0)" unfolding supports_def using act_0 by simp
  then have "hereditarily_supported(X,0)" by (subst hereditarily_supported_iff) (use Fin.emptyI in blast)
  then show "hereditarily_supported(X,?\<rho>)"
    by (subst hereditarily_supported_iff) (use s z p in blast)
qed

section \<open>Boolean algebras\<close>

text \<open>The power set of a nonempty set is a complete Boolean algebra. The power set of \<open>\<omega>\<close> is countably generated. A chain with
  three elements is not a Boolean algebra.\<close>

lemma power_set_algebra:
  defines "sub \<equiv> \<lambda>A. {d \<in> Pow(A) \<times> Pow(A). fst(d) \<subseteq> snd(d)}"
  shows "A \<noteq> 0 \<Longrightarrow> Boolean_algebra(Pow(A),sub(A),0,A)"
    and "complete_in(M,Pow(A),sub(A))"
    and "countably_generated_in(\<lambda>x. True, Pow(\<omega>),sub(\<omega>),0,\<omega>)"
proof -
  have le: "\<langle>x,y\<rangle> \<in> sub(A) \<longleftrightarrow> x \<subseteq> A \<and> y \<subseteq> A \<and> x \<subseteq> y" for x y A unfolding sub_def by auto
  have sup: "is_sup(Pow(A),sub(A),B,x) \<longleftrightarrow> x = \<Union>(B)" if B: "B \<subseteq> Pow(A)" for A B x
  proof
    assume s: "is_sup(Pow(A),sub(A),B,x)"
    have U: "\<Union>(B) \<in> Pow(A)" using B by blast
    from s have 1: "\<forall>a\<in>B. \<langle>a,x\<rangle> \<in> sub(A)" "\<forall>y\<in>Pow(A). (\<forall>a\<in>B. \<langle>a,y\<rangle> \<in> sub(A)) \<longrightarrow> \<langle>x,y\<rangle> \<in> sub(A)" unfolding is_sup_def by blast+
    have "\<forall>a\<in>B. \<langle>a,\<Union>(B)\<rangle> \<in> sub(A)" unfolding le using B by blast
    with bspec [OF 1(2) U] have "\<langle>x,\<Union>(B)\<rangle> \<in> sub(A)" by (rule mp)
    then have "x \<subseteq> \<Union>(B)" unfolding le by blast
    moreover have "\<Union>(B) \<subseteq> x" using 1(1) unfolding le by blast
    ultimately show "x = \<Union>(B)" by (rule equalityI)
  next
    assume x: "x = \<Union>(B)"
    show "is_sup(Pow(A),sub(A),B,x)" unfolding is_sup_def le x using B by blast
  qed
  have inf: "is_inf(Pow(A),sub(A),{x,y},z) \<longleftrightarrow> z = x \<inter> y" if B: "x \<subseteq> A" "y \<subseteq> A" for A x y z
  proof
    assume s: "is_inf(Pow(A),sub(A),{x,y},z)"
    from s have 1: "\<langle>z,x\<rangle> \<in> sub(A)" "\<langle>z,y\<rangle> \<in> sub(A)" "\<forall>w\<in>Pow(A). (\<forall>a\<in>{x,y}. \<langle>w,a\<rangle> \<in> sub(A)) \<longrightarrow> \<langle>w,z\<rangle> \<in> sub(A)"
      unfolding is_inf_def by blast+
    have "x \<inter> y \<in> Pow(A)" using B by blast
    moreover have "\<forall>a\<in>{x,y}. \<langle>x \<inter> y,a\<rangle> \<in> sub(A)" unfolding le using B by blast
    ultimately have "\<langle>x \<inter> y,z\<rangle> \<in> sub(A)" by (rule bspec [OF 1(3), THEN mp])
    then have "x \<inter> y \<subseteq> z" unfolding le by blast
    moreover have "z \<subseteq> x \<inter> y" using 1(1,2) unfolding le by blast
    ultimately show "z = x \<inter> y" by (intro equalityI)
  next
    assume z: "z = x \<inter> y"
    show "is_inf(Pow(A),sub(A),{x,y},z)" unfolding is_inf_def le z using B by blast
  qed
  have sup2: "is_sup(Pow(A),sub(A),{x,y},z) \<longleftrightarrow> z = x \<union> y" if "x \<subseteq> A" "y \<subseteq> A" for A x y z
  proof -
    have "{x,y} \<subseteq> Pow(A)" using that by blast
    from sup [OF this] show ?thesis unfolding Union_cons by simp
  qed
  have co: "complement_of(Pow(A),sub(A),0,A,x,y) \<longleftrightarrow> y = A - x" if x: "x \<subseteq> A" for A x y
  proof
    assume "complement_of(Pow(A),sub(A),0,A,x,y)"
    then have "y \<subseteq> A" "0 = x \<inter> y" "A = x \<union> y" unfolding complement_of_def using inf [OF x] sup2 [OF x] by blast+
    then show "y = A - x" by blast
  next
    assume y: "y = A - x"
    have "0 = x \<inter> y" "A = x \<union> y" "y \<subseteq> A" unfolding y using x by blast+
    then show "complement_of(Pow(A),sub(A),0,A,x,y)" unfolding complement_of_def using inf [OF x] sup2 [OF x] by blast
  qed
  show "Boolean_algebra(Pow(A),sub(A),0,A)" if A: "A \<noteq> 0" for A
    unfolding Boolean_algebra_def is_partial_order_def
  proof (intro conjI ballI allI impI)
    show "sub(A) \<subseteq> Pow(A) \<times> Pow(A)" unfolding sub_def by blast
    show "x = y" if "\<langle>x,y\<rangle> \<in> sub(A) \<and> \<langle>y,x\<rangle> \<in> sub(A)" for x y using that unfolding le by blast
    show "0 \<noteq> A" using A by blast
    fix x y assume x: "x \<in> Pow(A)" and y: "y \<in> Pow(A)"
    show "\<exists>z. is_sup(Pow(A),sub(A),{x,y},z)" using sup2 x y by blast
    show "\<exists>z. is_inf(Pow(A),sub(A),{x,y},z)" using inf x y by blast
    fix z s t u v assume z: "z \<in> Pow(A)" and h: "is_sup(Pow(A),sub(A),{y,z},s) \<and> is_inf(Pow(A),sub(A),{x,s},t) \<and>
      is_inf(Pow(A),sub(A),{x,y},u) \<and> is_inf(Pow(A),sub(A),{x,z},v)"
    have s: "s = y \<union> z" using h sup2 [of y A z s] y z by blast
    then have sA: "s \<subseteq> A" using y z by blast
    have t: "t = x \<inter> (y \<union> z)" using h inf [of x A s t] x sA s by blast
    have uv: "u = x \<inter> y" "v = x \<inter> z" using h inf [of x A y u] inf [of x A z v] x y z by blast+
    have "t = u \<union> v" unfolding t uv by blast
    moreover have "u \<subseteq> A" "v \<subseteq> A" unfolding uv using x by blast+
    ultimately show "is_sup(Pow(A),sub(A),{u,v},t)" using sup2 [of u A v t] by blast
  next
    show "\<exists>y. complement_of(Pow(A),sub(A),0,A,x,y)" if "x \<in> Pow(A)" for x using co [of x A] that by blast
  qed (unfold le, blast+)
  show "complete_in(M,Pow(A),sub(A))" unfolding complete_in_def
  proof (intro allI impI)
    fix B assume "M(B) \<and> B \<subseteq> Pow(A)"
    then have "is_sup(Pow(A),sub(A),B,\<Union>(B))" by (intro iffD2 [OF sup refl]) (rule conjunct2)
    then show "\<exists>x. is_sup(Pow(A),sub(A),B,x)" ..
  qed
  show "countably_generated_in(\<lambda>x. True, Pow(\<omega>),sub(\<omega>),0,\<omega>)" unfolding countably_generated_in_def
  proof (intro exI [of _ "{{n}. n \<in> \<omega>}"] conjI allI impI)
    show "{{n}. n \<in> \<omega>} \<subseteq> Pow(\<omega>)" by blast
    have "(\<lambda>x\<in>{{n}. n \<in> \<omega>}. \<Union>(x)) \<in> inj({{n}. n \<in> \<omega>}, \<omega>)" unfolding inj_def by (auto intro: lam_type)
    then show "countable_in(\<lambda>x. True, {{n}. n \<in> \<omega>})" unfolding countable_in_def by blast
    fix B assume h: "True \<and> {{n}. n \<in> \<omega>} \<subseteq> B \<and> B \<subseteq> Pow(\<omega>) \<and> (\<forall>x\<in>B. \<forall>y. complement_of(Pow(\<omega>),sub(\<omega>),0,\<omega>,x,y) \<longrightarrow> y \<in> B) \<and>
        (\<forall>A x. True \<and> A \<subseteq> B \<and> is_sup(Pow(\<omega>),sub(\<omega>),A,x) \<longrightarrow> x \<in> B)"
    have h1: "{{n}. n \<in> \<omega>} \<subseteq> B" by (rule conjunct1 [OF conjunct2 [OF h]])
    have h2: "B \<subseteq> Pow(\<omega>)" by (rule conjunct1 [OF conjunct2 [OF conjunct2 [OF h]]])
    have h3: "\<forall>A x. True \<and> A \<subseteq> B \<and> is_sup(Pow(\<omega>),sub(\<omega>),A,x) \<longrightarrow> x \<in> B" by (rule conjunct2 [OF conjunct2 [OF conjunct2 [OF conjunct2 [OF h]]]])
    have "x \<in> B" if x: "x \<in> Pow(\<omega>)" for x
    proof -
      let ?S = "{{n}. n \<in> x}"
      have S1: "?S \<subseteq> B" using h1 x by blast
      have S2: "?S \<subseteq> Pow(\<omega>)" using x by blast
      have "x = \<Union>(?S)" by blast
      then have "is_sup(Pow(\<omega>),sub(\<omega>),?S,x)" by (rule iffD2 [OF sup [OF S2]])
      then show ?thesis by (rule h3 [THEN spec, THEN spec, THEN mp, OF conjI [OF TrueI conjI [OF S1]]])
    qed
    then have "Pow(\<omega>) \<subseteq> B" by blast
    with h2 show "B = Pow(\<omega>)" by (rule equalityI)
  qed blast+
qed

lemma three_element_chain: "\<not> Boolean_algebra({0,1,2},{d \<in> {0,1,2} \<times> {0,1,2}. fst(d) \<subseteq> snd(d)},0,2)"
proof
  let ?C = "{0,1,2}"
  let ?R = "{d \<in> ?C \<times> ?C. fst(d) \<subseteq> snd(d)}"
  have le: "\<langle>x,y\<rangle> \<in> ?R \<longleftrightarrow> x \<in> ?C \<and> y \<in> ?C \<and> x \<subseteq> y" for x y by auto
  have one: "1 \<in> ?C" by blast
  assume "Boolean_algebra(?C,?R,0,2)"
  then have "\<forall>x\<in>?C. \<exists>y. complement_of(?C,?R,0,2,x,y)" unfolding Boolean_algebra_def by (elim conjE)
  from bspec [OF this, of 1] obtain y where "complement_of(?C,?R,0,2,1,y)" by blast
  then have c: "y \<in> ?C \<and> is_inf(?C,?R,{1,y},0) \<and> is_sup(?C,?R,{1,y},2)" unfolding complement_of_def .
  have y: "y \<in> ?C" and i: "is_inf(?C,?R,{1,y},0)" and s: "is_sup(?C,?R,{1,y},2)"
    by (rule conjunct1 [OF c], rule conjunct1 [OF conjunct2 [OF c]], rule conjunct2 [OF conjunct2 [OF c]])
  have s1: "\<forall>z\<in>?C. (\<forall>a\<in>{1,y}. \<langle>a,z\<rangle> \<in> ?R) \<longrightarrow> \<langle>2,z\<rangle> \<in> ?R" using s unfolding is_sup_def by (elim conjE)
  have i1: "\<forall>z\<in>?C. (\<forall>a\<in>{1,y}. \<langle>z,a\<rangle> \<in> ?R) \<longrightarrow> \<langle>z,0\<rangle> \<in> ?R" using i unfolding is_inf_def by (elim conjE)
  from y have "y = 0 \<or> y = 1 \<or> y = 2" by blast
  moreover have "y \<noteq> 0"
  proof
    assume "y = 0"
    then have "\<forall>a\<in>{1,y}. \<langle>a,1\<rangle> \<in> ?R" unfolding le by blast
    with bspec [OF s1 one] have "\<langle>2,1\<rangle> \<in> ?R" by (rule mp)
    then have "2 \<subseteq> 1" unfolding le by blast
    then show False by blast
  qed
  moreover have "\<not> (y = 1 \<or> y = 2)"
  proof
    assume "y = 1 \<or> y = 2"
    then have "\<forall>a\<in>{1,y}. \<langle>1,a\<rangle> \<in> ?R" unfolding le by blast
    with bspec [OF i1 one] have "\<langle>1,0\<rangle> \<in> ?R" by (rule mp)
    then have "1 \<subseteq> 0" unfolding le by blast
    then show False by blast
  qed
  ultimately show False by blast
qed

end
