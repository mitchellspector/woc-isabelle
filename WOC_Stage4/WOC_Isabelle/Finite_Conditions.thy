theory Finite_Conditions
  imports Symmetric_Models
begin

text \<open>
  The forcing notion of finite partial functions from \<open>\<omega>\<close> to a set \<open>X\<close>, and the finitary permutations of \<open>\<omega>\<close>.

  This is the forcing notion \<open>P_X\<close> of the paper. Stronger conditions are larger functions. A generic filter is the set of
  all finite restrictions of a function \<open>g\<close> from \<open>\<omega>\<close> onto \<open>X\<close>. The group of permutations of \<open>\<omega>\<close> that move only finitely many
  points acts on the conditions.
\<close>

section \<open>Finite sets in inner models\<close>

lemma Fin_iterates: "Fin(A) = \<Union>(range(\<lambda>n\<in>nat. (\<lambda>x. x \<union> (\<Union>a\<in>A. {cons(a,b). b \<in> x}))^n ({0})))" (is "_ = \<Union>(range(?f))")
proof -
  let ?F = "\<lambda>x. x \<union> (\<Union>a\<in>A. {cons(a,b). b \<in> x})"
  have f: "?f`n = ?F^n ({0})" if "n \<in> nat" for n using that by simp
  have r: "x \<in> \<Union>(range(?f)) \<longleftrightarrow> (\<exists>n\<in>nat. x \<in> ?F^n ({0}))" for x
    unfolding lam_def by blast
  show ?thesis
  proof (rule equality_iffI)
    fix x
    show "x \<in> Fin(A) \<longleftrightarrow> x \<in> \<Union>(range(?f))" unfolding r
    proof
      assume "x \<in> Fin(A)"
      then show "\<exists>n\<in>nat. x \<in> ?F^n ({0})"
      proof (induct set: Fin)
        case 0 show ?case by (rule bexI [of _ 0]) simp_all
      next
        case (cons a b)
        then obtain n where n: "n \<in> nat" "b \<in> ?F^n ({0})" by blast
        have "cons(a,b) \<in> ?F^succ(n) ({0})" using n cons(1) by auto
        then show ?case using n(1) by blast
      qed
    next
      assume "\<exists>n\<in>nat. x \<in> ?F^n ({0})"
      then obtain n where n: "n \<in> nat" "x \<in> ?F^n ({0})" by blast
      from n(1) have "\<forall>x\<in>?F^n ({0}). x \<in> Fin(A)"
      proof (induct set: nat)
        case 0 show ?case by simp
      next
        case (succ n) then show ?case by auto
      qed
      with n(2) show "x \<in> Fin(A)" by blast
    qed
  qed
qed

context amenable
begin

lemma FN_Fin [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. Fin(A(e)))"
  unfolding Fin_iterates
  by (intro closure FN_iterates [of "\<lambda>x e. x \<union> (\<Union>a\<in>A(e). {cons(a,b). b \<in> x})"] FN_app1 [OF a])

lemma Fin_K: assumes A: "\<And>a. a \<in> A \<Longrightarrow> K(a)" and x: "x \<in> Fin(A)" shows "K(x)"
  using x by (induct set: Fin) (use A K_0 K_cons in blast)+

end

section \<open>The conditions\<close>

definition Fn :: "i \<Rightarrow> i"
  where "Fn(X) \<equiv> {p \<in> Fin(nat \<times> X). function(p)}"

definition Fn_order :: "i \<Rightarrow> i"
  where "Fn_order(X) \<equiv> {d \<in> Fn(X) \<times> Fn(X). snd(d) \<subseteq> fst(d)}"

lemma Fn_order_iff: "\<langle>q,p\<rangle> \<in> Fn_order(X) \<longleftrightarrow> q \<in> Fn(X) \<and> p \<in> Fn(X) \<and> p \<subseteq> q"
  unfolding Fn_order_def by auto

lemma Fn_0: "0 \<in> Fn(X)"
  unfolding Fn_def function_def by simp

lemma Fn_notion: "forcing_notion(Fn(X),Fn_order(X),0)"
  unfolding forcing_notion_def using Fn_0 by (auto simp: Fn_order_iff) (auto simp: Fn_order_def)

lemma FnD: assumes "p \<in> Fn(X)" shows "p \<subseteq> nat \<times> X" "function(p)" "p \<in> Fin(nat \<times> X)"
  using assms FinD unfolding Fn_def by blast+

lemma Fn_pair: "p \<in> Fn(X) \<Longrightarrow> \<langle>i,x\<rangle> \<in> p \<Longrightarrow> i \<in> nat \<and> x \<in> X"
  using FnD(1) by blast

lemma function_eq: "function(p) \<Longrightarrow> \<langle>i,x\<rangle> \<in> p \<Longrightarrow> \<langle>i,y\<rangle> \<in> p \<Longrightarrow> x = y"
  unfolding function_def by blast

lemma Fn_subset: assumes p: "p \<in> Fn(X)" and q: "q \<subseteq> p" shows "q \<in> Fn(X)"
  unfolding Fn_def
proof (rule CollectI)
  show "q \<in> Fin(nat \<times> X)" using q FnD(3) [OF p] by (rule Fin_subset)
  show "function(q)" using FnD(2) [OF p] q unfolding function_def by blast
qed

lemma Fn_extend: assumes p: "p \<in> Fn(X)" and i: "i \<in> nat" "i \<notin> domain(p)" and x: "x \<in> X" shows "cons(\<langle>i,x\<rangle>,p) \<in> Fn(X)"
  unfolding Fn_def
proof (rule CollectI)
  show "cons(\<langle>i,x\<rangle>,p) \<in> Fin(nat \<times> X)" using FnD(3) [OF p] i(1) x by (intro Fin.consI) simp_all
  show "function(cons(\<langle>i,x\<rangle>,p))" using FnD(2) [OF p] i(2) unfolding function_def by blast
qed

lemma Fn_mono: assumes "X \<subseteq> Y" shows "Fn(X) \<subseteq> Fn(Y)"
proof -
  have "nat \<times> X \<subseteq> nat \<times> Y" using assms by blast
  from Fin_mono [OF this] show ?thesis unfolding Fn_def by blast
qed

text \<open>The domain of a condition is bounded.\<close>

lemma Fin_bounded: "s \<in> Fin(nat) \<Longrightarrow> \<exists>n\<in>nat. s \<subseteq> n"
proof (induct set: Fin)
  case 0 show ?case by (rule bexI [of _ 0]) simp_all
next
  case (cons a b)
  then obtain n where n: "n \<in> nat" "b \<subseteq> n" by blast
  have m: "succ(a) \<union> n \<in> nat" using cons(1) n(1) by simp
  show ?case by (rule bexI [OF _ m]) (use n(2) in blast)
qed

lemma Fn_domain: "p \<in> Fn(X) \<Longrightarrow> domain(p) \<in> Fin(nat)"
proof -
  have "r \<in> Fin(nat \<times> X) \<Longrightarrow> domain(r) \<in> Fin(nat)" for r
    by (induct set: Fin) auto
  then show "p \<in> Fn(X) \<Longrightarrow> domain(p) \<in> Fin(nat)" using FnD(3) by blast
qed

lemma Fn_bounded: "p \<in> Fn(X) \<Longrightarrow> \<exists>n\<in>nat. domain(p) \<subseteq> n"
  using Fin_bounded [OF Fn_domain] .

context amenable
begin

lemma FN_Fn [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. Fn(A(e)))"
  by (rule FN_app1 [of Fn], unfold Fn_def, intro closure)

lemma FN_Fn_order [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. Fn_order(A(e)))"
  by (rule FN_app1 [of Fn_order], unfold Fn_order_def, intro closure)

end

section \<open>The generic function\<close>

locale generic_function = generic N "Fn(X)" "Fn_order(X)" 0 G for N X G +
  assumes XN: "N(X)" and X0: "X \<noteq> 0"
begin

definition gen :: i
  where "gen \<equiv> \<Union>(G)"

lemma gen_iff: "\<langle>i,x\<rangle> \<in> gen \<longleftrightarrow> (\<exists>p\<in>G. \<langle>i,x\<rangle> \<in> p)"
  unfolding gen_def by blast

lemma gen_function: "function(gen)"
  unfolding function_def
proof (intro allI impI)
  fix i x y assume "\<langle>i,x\<rangle> \<in> gen" "\<langle>i,y\<rangle> \<in> gen"
  then obtain p q where p: "p \<in> G" "\<langle>i,x\<rangle> \<in> p" and q: "q \<in> G" "\<langle>i,y\<rangle> \<in> q" unfolding gen_iff by blast
  from G_common [OF p(1) q(1)] obtain r where r: "r \<in> G" "p \<subseteq> r" "q \<subseteq> r" unfolding Fn_order_iff by blast
  show "x = y" using FnD(2) [OF G_P [OF r(1)]] by (rule function_eq [of r i]) (use p q r in blast)+
qed

lemma gen_sub: "gen \<subseteq> nat \<times> X"
  using FnD(1) [OF G_P] unfolding gen_def by blast

text \<open>Every value is taken at arbitrarily large arguments.\<close>

lemma gen_value: assumes x: "x \<in> X" and n: "n \<in> nat" shows "\<exists>i\<in>nat. n \<le> i \<and> \<langle>i,x\<rangle> \<in> gen"
proof -
  let ?D = "{p\<in>Fn(X). \<exists>i\<in>nat-n. \<langle>i,x\<rangle> \<in> p}"
  have "N(?D)" by (rule N_by, intro closure FN_const [OF XN] FN_const [OF nat_K [OF n]] FN_const [OF mem_N [OF x XN]])
  moreover have "dense_in(Fn(X),Fn_order(X),?D)" unfolding dense_in_def
  proof (intro conjI ballI)
    fix p assume p: "p \<in> Fn(X)"
    from Fn_bounded [OF p] obtain m where m: "m \<in> nat" "domain(p) \<subseteq> m" by blast
    let ?i = "m \<union> n"
    have i: "?i \<in> nat" using m(1) n by simp
    have o: "Ord(?i)" "Ord(n)" "Ord(m)" using i n m(1) by (auto intro: nat_into_Ord)
    have "?i \<notin> n"
    proof
      assume "?i \<in> n" then have "?i \<in> ?i" by blast
      then show False by (rule mem_irrefl)
    qed
    moreover have "?i \<notin> domain(p)"
    proof
      assume "?i \<in> domain(p)" then have "?i \<in> ?i" using m(2) by blast
      then show False by (rule mem_irrefl)
    qed
    ultimately have "cons(\<langle>?i,x\<rangle>,p) \<in> ?D" using Fn_extend [OF p i _ x] i by blast
    moreover have "\<langle>cons(\<langle>?i,x\<rangle>,p),p\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using Fn_extend [OF p i \<open>?i \<notin> domain(p)\<close> x] p by blast
    ultimately show "\<exists>d\<in>?D. \<langle>d,p\<rangle> \<in> Fn_order(X)" by blast
  qed blast
  ultimately obtain p where p: "p \<in> G" "p \<in> ?D" using G_dense by blast
  then obtain i where i: "i \<in> nat" "i \<notin> n" "\<langle>i,x\<rangle> \<in> p" by blast
  have "\<not> i < n" using i(2) by (blast dest: ltD)
  then have "n \<le> i" using not_lt_iff_le [OF nat_into_Ord [OF i(1)] nat_into_Ord [OF n]] by blast
  then show ?thesis unfolding gen_iff using p(1) i by blast
qed

lemma gen_domain: assumes i: "i \<in> nat" shows "\<exists>x\<in>X. \<langle>i,x\<rangle> \<in> gen"
proof -
  let ?D = "{p\<in>Fn(X). i \<in> domain(p)}"
  have "N(?D)" by (rule N_by, intro closure FN_const [OF XN] FN_const [OF nat_K [OF i]])
  moreover have "dense_in(Fn(X),Fn_order(X),?D)" unfolding dense_in_def
  proof (intro conjI ballI)
    fix p assume p: "p \<in> Fn(X)"
    show "\<exists>d\<in>?D. \<langle>d,p\<rangle> \<in> Fn_order(X)"
    proof (cases "i \<in> domain(p)")
      case True then show ?thesis using p unfolding Fn_order_iff by blast
    next
      case False
      from X0 obtain x where x: "x \<in> X" by blast
      note e = Fn_extend [OF p i False x]
      show ?thesis unfolding Fn_order_iff by (rule bexI [of _ "cons(\<langle>i,x\<rangle>,p)"]) (use e p in blast)+
    qed
  qed blast
  ultimately obtain p where p: "p \<in> G" "i \<in> domain(p)" using G_dense by blast
  then obtain x where "\<langle>i,x\<rangle> \<in> p" by blast
  then show ?thesis unfolding gen_iff using p(1) Fn_pair [OF G_P [OF p(1)]] by blast
qed

lemma gen_type: "gen \<in> nat \<rightarrow> X"
  unfolding Pi_iff_old using gen_domain gen_function gen_sub unfolding function_def by blast

lemma gen_surj: "gen \<in> surj(nat,X)"
  unfolding surj_def
proof (intro CollectI ballI)
  show "gen \<in> nat \<rightarrow> X" by (rule gen_type)
  fix x assume "x \<in> X"
  from gen_value [OF this nat_0I] obtain i where i: "i \<in> nat" "\<langle>i,x\<rangle> \<in> gen" by blast
  have "gen`i = x" using i(2) gen_type by (rule apply_equality)
  then show "\<exists>i\<in>nat. gen`i = x" using i(1) by blast
qed

lemma gen_apply: assumes i: "i \<in> nat" shows "\<langle>i,x\<rangle> \<in> gen \<longleftrightarrow> gen`i = x"
proof
  assume "\<langle>i,x\<rangle> \<in> gen" then show "gen`i = x" using gen_type by (rule apply_equality)
next
  assume "gen`i = x" then show "\<langle>i,x\<rangle> \<in> gen" using apply_Pair [OF gen_type i] by simp
qed

text \<open>The generic filter is the set of all finite restrictions of \<open>g\<close>.\<close>

lemma G_iff: "p \<in> G \<longleftrightarrow> p \<in> Fn(X) \<and> p \<subseteq> gen"
proof
  assume "p \<in> G" then show "p \<in> Fn(X) \<and> p \<subseteq> gen" using G_P unfolding gen_def by blast
next
  assume "p \<in> Fn(X) \<and> p \<subseteq> gen"
  then have p: "p \<in> Fin(nat \<times> X)" "p \<subseteq> gen" using FnD(3) by blast+
  from p(1) have "p \<subseteq> gen \<longrightarrow> (\<exists>q\<in>G. p \<subseteq> q)"
  proof (induct set: Fin)
    case 0 show ?case using G_top by blast
  next
    case (cons a b)
    show ?case
    proof
      assume s: "cons(a,b) \<subseteq> gen"
      then obtain q where q: "q \<in> G" "b \<subseteq> q" using cons(4) by blast
      from s obtain r where r: "r \<in> G" "a \<in> r" unfolding gen_def by blast
      from G_common [OF q(1) r(1)] obtain t where "t \<in> G" "q \<subseteq> t" "r \<subseteq> t" unfolding Fn_order_iff by blast
      then show "\<exists>q\<in>G. cons(a,b) \<subseteq> q" using q(2) r(2) by blast
    qed
  qed
  then obtain q where q: "q \<in> G" "p \<subseteq> q" using p(2) by blast
  have "p \<in> Fn(X)" using G_P [OF q(1)] q(2) by (rule Fn_subset)
  then show "p \<in> G" using q G_P [OF q(1)] by (intro G_up [OF q(1)]) (simp_all add: Fn_order_iff)
qed

text \<open>Conditions in \<open>G\<close> have arbitrarily large finite domains.\<close>

lemma G_covers: assumes s: "s \<in> Fin(nat)" shows "\<exists>p\<in>G. s \<subseteq> domain(p)"
  using s
proof (induct set: Fin)
  case 0 show ?case using G_top by blast
next
  case (cons a b)
  then obtain p where p: "p \<in> G" "b \<subseteq> domain(p)" by blast
  from gen_domain [OF cons(1)] obtain x q where q: "q \<in> G" "\<langle>a,x\<rangle> \<in> q" unfolding gen_iff by blast
  from G_common [OF p(1) q(1)] obtain t where t: "t \<in> G" "p \<subseteq> t" "q \<subseteq> t" unfolding Fn_order_iff by blast
  have "b \<subseteq> domain(t)" using p(2) domain_mono [OF t(2)] by (rule subset_trans)
  moreover have "a \<in> domain(t)" using subsetD [OF t(3) q(2)] by (rule domainI)
  ultimately show ?case using t(1) by blast
qed

end

section \<open>Finitary permutations of \<open>\<omega>\<close>\<close>

definition Perms :: i
  where "Perms \<equiv> {f \<in> bij(nat,nat). \<exists>n\<in>nat. \<forall>k\<in>nat. n \<le> k \<longrightarrow> f`k = k}"

lemma PermsD: "f \<in> Perms \<Longrightarrow> f \<in> bij(nat,nat)" "f \<in> Perms \<Longrightarrow> f \<in> nat \<rightarrow> nat"
    "f \<in> Perms \<Longrightarrow> i \<in> nat \<Longrightarrow> j \<in> nat \<Longrightarrow> f`i = f`j \<Longrightarrow> i = j" "f \<in> Perms \<Longrightarrow> i \<in> nat \<Longrightarrow> f`i \<in> nat"
proof -
  show b: "f \<in> Perms \<Longrightarrow> f \<in> bij(nat,nat)" for f unfolding Perms_def by blast
  then show t: "f \<in> Perms \<Longrightarrow> f \<in> nat \<rightarrow> nat" for f using bij_is_fun by blast
  show "f \<in> Perms \<Longrightarrow> i \<in> nat \<Longrightarrow> j \<in> nat \<Longrightarrow> f`i = f`j \<Longrightarrow> i = j" using bij_is_inj [OF b] unfolding inj_def by blast
  show "f \<in> Perms \<Longrightarrow> i \<in> nat \<Longrightarrow> f`i \<in> nat" by (rule apply_type [OF t])
qed

lemma Perms_id: "id(nat) \<in> Perms"
  unfolding Perms_def using id_bij by auto

lemma nat_max: assumes "m \<in> nat" "n \<in> nat" shows "m \<union> n \<in> nat" "m \<le> m \<union> n" "n \<le> m \<union> n"
proof -
  show u: "m \<union> n \<in> nat" using assms by simp
  note o = nat_into_Ord [OF u] nat_into_Ord [OF assms(1)] nat_into_Ord [OF assms(2)]
  show "m \<le> m \<union> n" using Un_upper1 o(1,2) by (rule subset_imp_le)
  show "n \<le> m \<union> n" using Un_upper2 o(1,3) by (rule subset_imp_le)
qed

lemma Perms_comp: assumes f: "f \<in> Perms" and g: "g \<in> Perms" shows "f O g \<in> Perms"
proof -
  from f obtain m where m: "m \<in> nat" "\<forall>k\<in>nat. m \<le> k \<longrightarrow> f`k = k" unfolding Perms_def by blast
  from g obtain n where n: "n \<in> nat" "\<forall>k\<in>nat. n \<le> k \<longrightarrow> g`k = k" unfolding Perms_def by blast
  have "(f O g)`k = k" if k: "k \<in> nat" "m \<union> n \<le> k" for k
  proof -
    have "g`k = k" "f`k = k" using m(2) n(2) k(1) le_trans [OF nat_max(2) [OF m(1) n(1)] k(2)] le_trans [OF nat_max(3) [OF m(1) n(1)] k(2)]
      by blast+
    then show ?thesis using comp_fun_apply [OF PermsD(2) [OF g] k(1)] by simp
  qed
  moreover have "f O g \<in> bij(nat,nat)" using PermsD(1) [OF g] PermsD(1) [OF f] by (rule comp_bij)
  ultimately show ?thesis unfolding Perms_def using nat_max(1) [OF m(1) n(1)] by blast
qed

lemma Perms_converse: assumes f: "f \<in> Perms" shows "converse(f) \<in> Perms"
proof -
  from f obtain m where m: "m \<in> nat" "\<forall>k\<in>nat. m \<le> k \<longrightarrow> f`k = k" unfolding Perms_def by blast
  have "converse(f)`k = k" if k: "k \<in> nat" "m \<le> k" for k
    using left_inverse_bij [OF PermsD(1) [OF f] k(1)] m(2) k by simp
  then show ?thesis unfolding Perms_def using bij_converse_bij [OF PermsD(1) [OF f]] m(1) by blast
qed

lemma Perms_inverse: assumes f: "f \<in> Perms" and i: "i \<in> nat" shows "converse(f)`(f`i) = i" "f`(converse(f)`i) = i"
  using left_inverse_bij [OF PermsD(1) [OF f] i] right_inverse_bij [OF PermsD(1) [OF f] i] by simp_all

text \<open>The permutation that interchanges two numbers\<close>

definition swap :: "[i,i] \<Rightarrow> i"
  where "swap(m,n) \<equiv> \<lambda>k\<in>nat. if k = m then n else if k = n then m else k"

lemma swap_values: "m \<in> nat \<Longrightarrow> swap(m,n)`m = n" "n \<in> nat \<Longrightarrow> swap(m,n)`n = m"
    "k \<in> nat \<Longrightarrow> k \<noteq> m \<Longrightarrow> k \<noteq> n \<Longrightarrow> swap(m,n)`k = k"
  unfolding swap_def by simp_all

lemma swap_Perms: assumes m: "m \<in> nat" and n: "n \<in> nat" shows "swap(m,n) \<in> Perms"
proof -
  have "swap(m,n) \<in> bij(nat,nat)" unfolding swap_def
    by (rule lam_bijective [of _ _ _ "\<lambda>k. if k = m then n else if k = n then m else k"]) (use m n in auto)
  moreover have "swap(m,n)`k = k" if k: "k \<in> nat" "succ(m \<union> n) \<le> k" for k
  proof (rule swap_values(3) [OF k(1)])
    have "m \<union> n < k" using k(2) by (rule succ_leE)
    then have "m < k" "n < k" using nat_max [OF m n] by (blast intro: lt_trans1)+
    then show "k \<noteq> m" "k \<noteq> n" by auto
  qed
  moreover have "succ(m \<union> n) \<in> nat" using nat_max(1) [OF m n] by simp
  ultimately show ?thesis unfolding Perms_def by blast
qed

text \<open>The action of a permutation on conditions: \<open>(f p)(f i) = p(i)\<close>\<close>

definition shift :: "[i,i] \<Rightarrow> i"
  where "shift(f,p) \<equiv> {\<langle>f`fst(z),snd(z)\<rangle>. z \<in> p}"

lemma shift_iff: assumes p: "p \<subseteq> nat \<times> X" shows "\<langle>j,x\<rangle> \<in> shift(f,p) \<longleftrightarrow> (\<exists>i. \<langle>i,x\<rangle> \<in> p \<and> j = f`i)"
proof
  assume "\<langle>j,x\<rangle> \<in> shift(f,p)"
  then obtain z where z: "z \<in> p" "j = f`fst(z)" "x = snd(z)" unfolding shift_def by blast
  from z(1) p obtain i y where "z = \<langle>i,y\<rangle>" by blast
  with z show "\<exists>i. \<langle>i,x\<rangle> \<in> p \<and> j = f`i" by auto
next
  assume "\<exists>i. \<langle>i,x\<rangle> \<in> p \<and> j = f`i"
  then obtain i where i: "\<langle>i,x\<rangle> \<in> p" "j = f`i" by blast
  show "\<langle>j,x\<rangle> \<in> shift(f,p)" unfolding shift_def by (rule RepFun_eqI [of _ _ "\<langle>i,x\<rangle>"]) (use i in simp_all)
qed

lemma shift_comp: assumes p: "p \<subseteq> nat \<times> X" and g: "g \<in> nat \<rightarrow> nat" shows "shift(f O g,p) = shift(f,shift(g,p))"
proof -
  have "shift(f,shift(g,p)) = {\<langle>f`(g`fst(z)),snd(z)\<rangle>. z \<in> p}" unfolding shift_def RepFun_twice by simp
  also have "\<dots> = shift(f O g,p)" unfolding shift_def
    by (rule RepFun_cong [OF refl]) (use p comp_fun_apply [OF g, of _ f] in auto)
  finally show ?thesis ..
qed

lemma shift_id: assumes p: "p \<subseteq> nat \<times> X" shows "shift(id(nat),p) = p"
proof -
  have "shift(id(nat),p) = {z. z \<in> p}" unfolding shift_def by (rule RepFun_cong [OF refl]) (use p in auto)
  then show ?thesis by simp
qed

lemma shift_mono: "p \<subseteq> q \<Longrightarrow> shift(f,p) \<subseteq> shift(f,q)"
  unfolding shift_def by blast

lemma shift_cons: "shift(f,cons(\<langle>n,x\<rangle>,p)) = cons(\<langle>f`n,x\<rangle>,shift(f,p))"
  unfolding shift_def by simp

lemma shift_Fn: assumes f: "f \<in> Perms" and p: "p \<in> Fn(X)" shows "shift(f,p) \<in> Fn(X)"
  unfolding Fn_def
proof (rule CollectI)
  have "r \<in> Fin(nat \<times> X) \<Longrightarrow> shift(f,r) \<in> Fin(nat \<times> X)" for r
  proof (induct set: Fin)
    case 0 show ?case unfolding shift_def by simp
  next
    case (cons a b)
    have "shift(f,cons(a,b)) = cons(\<langle>f`fst(a),snd(a)\<rangle>,shift(f,b))" unfolding shift_def by blast
    moreover have "\<langle>f`fst(a),snd(a)\<rangle> \<in> nat \<times> X" using cons(1) PermsD(4) [OF f] by auto
    ultimately show ?case using cons(4) by simp
  qed
  then show "shift(f,p) \<in> Fin(nat \<times> X)" using FnD(3) [OF p] .
  note s = shift_iff [OF FnD(1) [OF p], of _ _ f]
  show "function(shift(f,p))" unfolding function_def
  proof (intro allI impI)
    fix j x y assume "\<langle>j,x\<rangle> \<in> shift(f,p)" "\<langle>j,y\<rangle> \<in> shift(f,p)"
    then obtain i k where i: "\<langle>i,x\<rangle> \<in> p" "j = f`i" and k: "\<langle>k,y\<rangle> \<in> p" "j = f`k" unfolding s by blast
    have "i = k" using PermsD(3) [OF f] Fn_pair [OF p i(1)] Fn_pair [OF p k(1)] i(2) k(2) by blast
    then show "x = y" using function_eq [OF FnD(2) [OF p] i(1)] k(1) by blast
  qed
qed

lemma shift_domain: assumes p: "p \<subseteq> nat \<times> X" shows "domain(shift(f,p)) = {f`i. i \<in> domain(p)}"
proof (rule equality_iffI)
  fix j
  have "j \<in> domain(shift(f,p)) \<longleftrightarrow> (\<exists>x i. \<langle>i,x\<rangle> \<in> p \<and> j = f`i)" unfolding domain_iff shift_iff [OF p] ..
  also have "\<dots> \<longleftrightarrow> j \<in> {f`i. i \<in> domain(p)}" by blast
  finally show "j \<in> domain(shift(f,p)) \<longleftrightarrow> j \<in> {f`i. i \<in> domain(p)}" .
qed

lemma shift_inverse: assumes f: "f \<in> Perms" and p: "p \<in> Fn(X)"
  shows "shift(converse(f),shift(f,p)) = p" "shift(f,shift(converse(f),p)) = p"
proof -
  note b = PermsD(1) [OF f] and c = PermsD(2) [OF Perms_converse [OF f]]
  have "shift(converse(f) O f,p) = p"
    unfolding left_comp_inverse [OF bij_is_inj [OF b]] by (rule shift_id [OF FnD(1) [OF p]])
  then show "shift(converse(f),shift(f,p)) = p" using shift_comp [OF FnD(1) [OF p] PermsD(2) [OF f]] by simp
  have "shift(f O converse(f),p) = p"
    unfolding right_comp_inverse [OF bij_is_surj [OF b]] by (rule shift_id [OF FnD(1) [OF p]])
  then show "shift(f,shift(converse(f),p)) = p" using shift_comp [OF FnD(1) [OF p] c] by simp
qed

text \<open>The automorphism of the forcing notion that is given by a permutation\<close>

definition Fn_auto :: "[i,i] \<Rightarrow> i"
  where "Fn_auto(X,f) \<equiv> \<lambda>p\<in>Fn(X). shift(f,p)"

lemma Fn_auto: assumes f: "f \<in> Perms" shows "automorphism(Fn(X),Fn_order(X),0,Fn_auto(X,f))"
  unfolding automorphism_def
proof (intro conjI ballI)
  note c = Perms_converse [OF f]
  show "Fn_auto(X,f) \<in> bij(Fn(X),Fn(X))" unfolding Fn_auto_def
    by (rule lam_bijective [of _ _ _ "shift(converse(f))"]) (use shift_Fn [OF f] shift_Fn [OF c] shift_inverse [OF f] in blast)+
  show "Fn_auto(X,f)`0 = 0" unfolding Fn_auto_def using Fn_0 by (simp add: shift_def)
  fix p q assume p: "p \<in> Fn(X)" and q: "q \<in> Fn(X)"
  have "q \<subseteq> p \<longleftrightarrow> shift(f,q) \<subseteq> shift(f,p)"
  proof
    assume "q \<subseteq> p" then show "shift(f,q) \<subseteq> shift(f,p)" by (rule shift_mono)
  next
    assume "shift(f,q) \<subseteq> shift(f,p)"
    then have "shift(converse(f),shift(f,q)) \<subseteq> shift(converse(f),shift(f,p))" by (rule shift_mono)
    then show "q \<subseteq> p" unfolding shift_inverse(1) [OF f p] shift_inverse(1) [OF f q] .
  qed
  then show "\<langle>p,q\<rangle> \<in> Fn_order(X) \<longleftrightarrow> \<langle>Fn_auto(X,f)`p,Fn_auto(X,f)`q\<rangle> \<in> Fn_order(X)"
    unfolding Fn_order_iff Fn_auto_def using p q shift_Fn [OF f] by simp
qed

text \<open>
  Homogeneity. Let \<open>A\<close> be a set of conditions such that every member of \<open>A\<close> and every \<open>x \<in> X\<close> have an extension in \<open>A\<close> that takes
  the value \<open>x\<close> at a new place. If \<open>p \<in> A\<close> and \<open>q\<close> extends \<open>p\<close>, then some permutation that fixes the domain of \<open>p\<close> pointwise
  moves \<open>q\<close> into \<open>A\<close>.
\<close>

lemma move_into:
  assumes A: "A \<subseteq> Fn(X)" "\<And>q x. q \<in> A \<Longrightarrow> x \<in> X \<Longrightarrow> \<exists>m\<in>nat. m \<notin> domain(q) \<and> cons(\<langle>m,x\<rangle>,q) \<in> A"
    and p: "p \<in> A" and r: "r \<in> Fin(nat \<times> X)"
  shows "p \<union> r \<in> Fn(X) \<longrightarrow> (\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,p \<union> r) \<in> A)"
  using r
proof (induct set: Fin)
  case 0
  have pX: "p \<subseteq> nat \<times> X" using A(1) p FnD(1) by blast
  have "shift(id(nat),p \<union> 0) = p" using shift_id [OF pX] by simp
  moreover have "\<forall>i\<in>domain(p). id(nat)`i = i" using pX by auto
  ultimately show ?case using Perms_id p by (intro impI bexI [of _ "id(nat)"]) simp_all
next
  case (cons a b)
  show ?case
  proof
    assume q: "p \<union> cons(a,b) \<in> Fn(X)"
    have q': "p \<union> b \<in> Fn(X)" using q by (rule Fn_subset) blast
    then obtain f where f: "f \<in> Perms" "\<forall>i\<in>domain(p). f`i = i" "shift(f,p \<union> b) \<in> A" using cons(4) by blast
    show "\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,p \<union> cons(a,b)) \<in> A"
    proof (cases "a \<in> p \<union> b")
      case True
      then have "p \<union> cons(a,b) = p \<union> b" by blast
      then show ?thesis using f by auto
    next
      case False
      from cons(1) obtain n x where a: "a = \<langle>n,x\<rangle>" "n \<in> nat" "x \<in> X" by blast
      have nd: "n \<notin> domain(p \<union> b)"
      proof
        assume "n \<in> domain(p \<union> b)"
        then obtain y where y: "\<langle>n,y\<rangle> \<in> p \<union> b" by blast
        then have "y = x" using function_eq [OF FnD(2) [OF q], of n y x] a(1) by blast
        then show False using y False a(1) by blast
      qed
      let ?p = "shift(f,p \<union> b)" let ?n = "f`n"
      have pP: "?p \<in> Fn(X)" using A(1) f(3) by blast
      have dp: "domain(?p) = {f`i. i \<in> domain(p \<union> b)}" by (rule shift_domain [OF FnD(1) [OF q']])
      have dn: "domain(p \<union> b) \<subseteq> nat" using FnD(1) [OF q'] by blast
      have n: "?n \<in> nat" using f(1) a(2) by (rule PermsD(4))
      have nd': "?n \<notin> domain(?p)"
      proof
        assume "?n \<in> domain(?p)"
        then obtain i where i: "i \<in> domain(p \<union> b)" "f`n = f`i" unfolding dp by blast
        have "n = i" using f(1) a(2) subsetD [OF dn i(1)] i(2) by (rule PermsD(3))
        then show False using i(1) nd by blast
      qed
      from A(2) [OF f(3) a(3)] obtain m where m: "m \<in> nat" and md: "m \<notin> domain(?p)" and mA: "cons(\<langle>m,x\<rangle>,?p) \<in> A" by blast
      let ?s = "swap(?n,m)" let ?f = "?s O f"
      have s: "?s \<in> Perms" using n m by (rule swap_Perms)
      have fP: "?f \<in> Perms" using s f(1) by (rule Perms_comp)
      have sp: "shift(?s,?p) = ?p"
      proof -
        have "shift(?s,?p) = {z. z \<in> ?p}" unfolding shift_def [of ?s]
        proof (rule RepFun_cong [OF refl])
          fix z assume z: "z \<in> ?p"
          then obtain i y where iy: "z = \<langle>i,y\<rangle>" "i \<in> nat" using FnD(1) [OF pP] by blast
          have "i \<in> domain(?p)" using z iy(1) by blast
          then have "i \<noteq> ?n" "i \<noteq> m" using nd' md by blast+
          then show "\<langle>?s`fst(z),snd(z)\<rangle> = z" using iy swap_values(3) by simp
        qed
        then show ?thesis by simp
      qed
      have pe: "p \<union> cons(a,b) = cons(\<langle>n,x\<rangle>,p \<union> b)" unfolding a(1) by blast
      have "shift(?f,p \<union> cons(a,b)) = shift(?s,shift(f,p \<union> cons(a,b)))" by (rule shift_comp [OF FnD(1) [OF q] PermsD(2) [OF f(1)]])
      also have "\<dots> = shift(?s,cons(\<langle>?n,x\<rangle>,?p))" unfolding pe shift_cons ..
      also have "\<dots> = cons(\<langle>m,x\<rangle>,?p)" unfolding shift_cons sp swap_values(1) [OF n] ..
      finally have e: "shift(?f,p \<union> cons(a,b)) = cons(\<langle>m,x\<rangle>,?p)" .
      have "\<forall>i\<in>domain(p). ?f`i = i"
      proof
        fix i assume i: "i \<in> domain(p)"
        have iN: "i \<in> nat" using i dn by blast
        have fi: "f`i = i" using f(2) i by blast
        have "i \<in> domain(?p)" unfolding dp using i fi by (intro RepFun_eqI [of _ _ i]) auto
        then have "i \<noteq> ?n" "i \<noteq> m" using nd' md by blast+
        then show "?f`i = i" using comp_fun_apply [OF PermsD(2) [OF f(1)] iN] fi swap_values(3) [OF iN] by simp
      qed
      then show ?thesis using mA unfolding e [symmetric] using fP by blast
    qed
  qed
qed

lemma move_condition:
  assumes A: "A \<subseteq> Fn(X)" "\<And>q x. q \<in> A \<Longrightarrow> x \<in> X \<Longrightarrow> \<exists>m\<in>nat. m \<notin> domain(q) \<and> cons(\<langle>m,x\<rangle>,q) \<in> A"
    and p: "p \<in> A" and q: "q \<in> Fn(X)" "p \<subseteq> q"
  shows "\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,q) \<in> A"
proof -
  have "p \<union> q = q" using q(2) by blast
  then show ?thesis using move_into [OF A p FnD(3) [OF q(1)]] q(1) by simp
qed

context generic_function
begin

lemma homogeneous:
  assumes p: "p \<in> G" and q: "q \<in> Fn(X)" "p \<subseteq> q"
  shows "\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,q) \<in> G"
proof (rule move_condition [OF _ _ p q])
  show "G \<subseteq> Fn(X)" using G_P by blast
  fix q x assume q: "q \<in> G" and x: "x \<in> X"
  note qF = G_P [OF q]
  from Fn_bounded [OF qF] obtain k where k: "k \<in> nat" "domain(q) \<subseteq> k" by blast
  from gen_value [OF x k(1)] obtain m where m: "m \<in> nat" "k \<le> m" "\<langle>m,x\<rangle> \<in> gen" by blast
  have md: "m \<notin> domain(q)"
  proof
    assume "m \<in> domain(q)"
    then have "m \<in> k" using k(2) by blast
    then have "m \<in> m" using le_imp_subset [OF m(2)] by blast
    then show False by (rule mem_irrefl)
  qed
  have "cons(\<langle>m,x\<rangle>,q) \<in> G" unfolding G_iff
    using Fn_extend [OF qF m(1) md x] m(3) q unfolding G_iff by blast
  then show "\<exists>m\<in>nat. m \<notin> domain(q) \<and> cons(\<langle>m,x\<rangle>,q) \<in> G" using m(1) md by blast
qed

end

section \<open>Permutations and countable sets in inner models\<close>

lemma csquare_nat:
  "csquare_rel(nat) = {d\<in>(nat \<times> nat) \<times> (nat \<times> nat).
    fst(fst(d)) \<union> snd(fst(d)) \<in> fst(snd(d)) \<union> snd(snd(d)) \<or>
    (fst(fst(d)) \<union> snd(fst(d)) = fst(snd(d)) \<union> snd(snd(d)) \<and>
      (fst(fst(d)) \<in> fst(snd(d)) \<or> (fst(fst(d)) = fst(snd(d)) \<and> snd(fst(d)) \<in> snd(snd(d)))))}"
proof (rule equality_iffI)
  fix d
  have u: "a \<union> b \<in> nat" if "a \<in> nat" "b \<in> nat" for a b using that by simp
  have s: "csquare_rel(nat) \<subseteq> (nat \<times> nat) \<times> (nat \<times> nat)" unfolding csquare_rel_def by (rule rvimage_type)
  have m: "\<langle>\<langle>a,b\<rangle>,\<langle>c,e\<rangle>\<rangle> \<in> csquare_rel(nat) \<longleftrightarrow> a \<in> nat \<and> b \<in> nat \<and> c \<in> nat \<and> e \<in> nat \<and>
      (a \<union> b \<in> c \<union> e \<or> (a \<union> b = c \<union> e \<and> (a \<in> c \<or> (a = c \<and> b \<in> e))))" for a b c e
    unfolding csquare_rel_def rvimage_iff using u by auto
  show "d \<in> csquare_rel(nat) \<longleftrightarrow> d \<in> {d\<in>(nat \<times> nat) \<times> (nat \<times> nat).
    fst(fst(d)) \<union> snd(fst(d)) \<in> fst(snd(d)) \<union> snd(snd(d)) \<or>
    (fst(fst(d)) \<union> snd(fst(d)) = fst(snd(d)) \<union> snd(snd(d)) \<and>
      (fst(fst(d)) \<in> fst(snd(d)) \<or> (fst(fst(d)) = fst(snd(d)) \<and> snd(fst(d)) \<in> snd(snd(d)))))}"
  proof (cases "d \<in> (nat \<times> nat) \<times> (nat \<times> nat)")
    case True
    then obtain a b c e where "d = \<langle>\<langle>a,b\<rangle>,\<langle>c,e\<rangle>\<rangle>" "a \<in> nat" "b \<in> nat" "c \<in> nat" "e \<in> nat" by blast
    then show ?thesis by (simp add: m)
  next
    case False then show ?thesis using s by blast
  qed
qed

definition nat_pairing :: i
  where "nat_pairing \<equiv> ordermap(nat \<times> nat, csquare_rel(nat))"

lemma nat_pairing_inj: "nat_pairing \<in> inj(nat \<times> nat, nat)"
proof -
  have w: "well_ord(nat \<times> nat, csquare_rel(nat))" by (rule well_ord_csquare [OF Ord_nat])
  have "nat_pairing \<in> inj(nat \<times> nat, ordertype(nat \<times> nat, csquare_rel(nat)))"
    unfolding nat_pairing_def by (rule bij_is_inj [OF ordermap_bij [OF w]])
  moreover have "ordertype(nat \<times> nat, csquare_rel(nat)) \<subseteq> nat"
  proof (rule le_imp_subset, rule ordertype_csquare_le [OF InfCard_nat])
    fix y assume "y \<in> nat" "InfCard(y)"
    then have "y < nat" "nat \<le> y" using ltI [OF _ Ord_nat] unfolding InfCard_def by blast+
    then have "nat < nat" by (rule lt_trans1 [rotated])
    then show "y \<otimes> y = y" by (rule lt_irrefl)
  qed
  ultimately show ?thesis by (rule inj_weaken_type)
qed

context amenable
begin

lemma FN_shift [closure]: "FNK(N,K,F) \<Longrightarrow> FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. shift(F(e),A(e)))"
  by (rule FN_app2 [of shift], unfold shift_def, intro closure)

lemma nat_pairing_K: "K(nat_pairing)"
proof -
  have r: "K(csquare_rel(nat))" unfolding csquare_nat by (rule N_by, intro closure)
  have "FNK(N,K, \<lambda>e. ordermap(nat \<times> nat, csquare_rel(nat)))"
    by (rule FN_ordermap, intro closure, rule FN_const [OF r], rule well_ord_csquare [OF Ord_nat])
  then show ?thesis unfolding nat_pairing_def by (rule N_by)
qed

lemma pair_K: "K(a) \<Longrightarrow> K(b) \<Longrightarrow> K(\<langle>a,b\<rangle>)"
  by (rule N_by, intro closure FN_const)

text \<open>Every finitary permutation is in \<open>K\<close>, and so is the set of all finitary permutations.\<close>

lemma Perm_K: assumes f: "f \<in> Perms" shows "K(f)"
proof -
  from f obtain n where n: "n \<in> nat" "\<forall>k\<in>nat. n \<le> k \<longrightarrow> f`k = k" unfolding Perms_def by blast
  have "n \<subseteq> nat" using n(1) naturals_subset_nat by blast
  then have "restrict(f,n) \<in> n \<rightarrow> nat" using PermsD(2) [OF f] by (rule restrict_type2 [rotated])
  then have "restrict(f,n) \<in> Fin(nat \<times> nat)" using nat_fun_subset_Fin [OF n(1), of nat] by blast
  moreover have "K(z)" if "z \<in> nat \<times> nat" for z using that nat_K by (blast intro: pair_K)
  ultimately have r: "K(restrict(f,n))" by (rule Fin_K [rotated])
  have "f = (\<lambda>k\<in>nat. f`k)" by (rule eta [OF PermsD(2) [OF f], symmetric])
  also have "\<dots> = (\<lambda>k\<in>nat. if k \<in> n then restrict(f,n)`k else k)"
  proof (rule lam_cong [OF refl])
    fix k assume k: "k \<in> nat"
    show "f`k = (if k \<in> n then restrict(f,n)`k else k)"
    proof (cases "k \<in> n")
      case True then show ?thesis by simp
    next
      case False
      then have "\<not> k < n" by (blast dest: ltD)
      then have "n \<le> k" using not_lt_iff_le [OF nat_into_Ord [OF k] nat_into_Ord [OF n(1)]] by blast
      then show ?thesis using n(2) k False by simp
    qed
  qed
  also have "K(\<dots>)" by (rule N_by, intro closure FN_const [OF nat_K [OF n(1)]] FN_const [OF r])
  finally show ?thesis .
qed

lemma Perms_set: "Perms = {f\<in>{f\<in>Pow(nat \<times> nat). N(f)}. f \<in> nat \<rightarrow> nat \<and> (\<forall>i\<in>nat. \<forall>j\<in>nat. f`i = f`j \<longrightarrow> i = j) \<and>
    (\<forall>j\<in>nat. \<exists>i\<in>nat. f`i = j) \<and> (\<exists>n\<in>nat. \<forall>k\<in>nat. (n \<subseteq> k) \<longrightarrow> f`k = k)}"
proof (rule equality_iffI)
  fix f
  have le: "n \<le> k \<longleftrightarrow> n \<subseteq> k" if "n \<in> nat" "k \<in> nat" for n k
    using le_imp_subset [of n k] subset_imp_le [OF _ nat_into_Ord [OF that(2)] nat_into_Ord [OF that(1)]] by blast
  have "f \<in> Perms \<longleftrightarrow> f \<in> nat \<rightarrow> nat \<and> (\<forall>i\<in>nat. \<forall>j\<in>nat. f`i = f`j \<longrightarrow> i = j) \<and>
      (\<forall>j\<in>nat. \<exists>i\<in>nat. f`i = j) \<and> (\<exists>n\<in>nat. \<forall>k\<in>nat. n \<le> k \<longrightarrow> f`k = k)"
    unfolding Perms_def bij_def inj_def surj_def by blast
  also have "\<dots> \<longleftrightarrow> f \<in> nat \<rightarrow> nat \<and> (\<forall>i\<in>nat. \<forall>j\<in>nat. f`i = f`j \<longrightarrow> i = j) \<and>
      (\<forall>j\<in>nat. \<exists>i\<in>nat. f`i = j) \<and> (\<exists>n\<in>nat. \<forall>k\<in>nat. n \<subseteq> k \<longrightarrow> f`k = k)"
    using le by (simp cong: ball_cong bex_cong)
  finally have e: "f \<in> Perms \<longleftrightarrow> f \<in> nat \<rightarrow> nat \<and> (\<forall>i\<in>nat. \<forall>j\<in>nat. f`i = f`j \<longrightarrow> i = j) \<and>
      (\<forall>j\<in>nat. \<exists>i\<in>nat. f`i = j) \<and> (\<exists>n\<in>nat. \<forall>k\<in>nat. n \<subseteq> k \<longrightarrow> f`k = k)" .
  have s: "f \<in> Pow(nat \<times> nat)" "N(f)" if "f \<in> Perms" using K_N [OF Perm_K [OF that]] fun_is_rel [OF PermsD(2) [OF that]] by blast+
  show "f \<in> Perms \<longleftrightarrow> f \<in> {f\<in>{f\<in>Pow(nat \<times> nat). N(f)}. f \<in> nat \<rightarrow> nat \<and> (\<forall>i\<in>nat. \<forall>j\<in>nat. f`i = f`j \<longrightarrow> i = j) \<and>
      (\<forall>j\<in>nat. \<exists>i\<in>nat. f`i = j) \<and> (\<exists>n\<in>nat. \<forall>k\<in>nat. (n \<subseteq> k) \<longrightarrow> f`k = k)}" (is "_ \<longleftrightarrow> f \<in> ?R")
  proof
    assume "f \<in> Perms" then show "f \<in> ?R" by (intro CollectI s e [THEN iffD1])
  next
    assume "f \<in> ?R" from CollectD2 [OF this] show "f \<in> Perms" by (rule e [THEN iffD2])
  qed
qed

lemma FN_Perms [closure]: "FNK(N,K, \<lambda>e. Perms)"
  unfolding Perms_set by (intro closure)

end

text \<open>The group of finitary permutations is countable in every inner model.\<close>

definition perm_code :: "[i,i] \<Rightarrow> i"
  where "perm_code(n,f) \<equiv> if n \<in> nat then nat_rec(n, 0, \<lambda>k r. succ(nat_pairing`\<langle>f`k,r\<rangle>)) else 0"

lemma perm_code_0: "perm_code(0,f) = 0"
  unfolding perm_code_def by (simp add: nat_rec_0)

lemma perm_code_succ: "n \<in> nat \<Longrightarrow> perm_code(succ(n),f) = succ(nat_pairing`\<langle>f`n,perm_code(n,f)\<rangle>)"
  unfolding perm_code_def by (simp add: nat_rec_succ)

lemma perm_code_type: assumes f: "f \<in> nat \<rightarrow> nat" shows "n \<in> nat \<Longrightarrow> perm_code(n,f) \<in> nat"
proof (induct set: nat)
  case 0 show ?case unfolding perm_code_0 by simp
next
  case (succ n)
  have "nat_pairing`\<langle>f`n,perm_code(n,f)\<rangle> \<in> nat"
    using inj_is_fun [OF nat_pairing_inj] by (rule apply_type) (use succ apply_type [OF f] in blast)
  then show ?case unfolding perm_code_succ [OF succ(1)] by simp
qed

lemma nat_pairing_eq:
  assumes "a \<in> nat" "b \<in> nat" "c \<in> nat" "d \<in> nat" "nat_pairing`\<langle>a,b\<rangle> = nat_pairing`\<langle>c,d\<rangle>" shows "a = c" "b = d"
proof -
  have "\<langle>a,b\<rangle> = \<langle>c,d\<rangle>" by (rule inj_apply_equality [OF nat_pairing_inj assms(5)]) (use assms in blast)+
  then show "a = c" "b = d" by blast+
qed

lemma perm_code_eq:
  assumes f: "f \<in> nat \<rightarrow> nat" and g: "g \<in> nat \<rightarrow> nat"
  shows "n \<in> nat \<Longrightarrow> perm_code(n,f) = perm_code(n,g) \<longrightarrow> (\<forall>k\<in>n. f`k = g`k)"
proof (induct set: nat)
  case 0 show ?case by simp
next
  case (succ n)
  show ?case
  proof
    assume "perm_code(succ(n),f) = perm_code(succ(n),g)"
    then have e: "nat_pairing`\<langle>f`n,perm_code(n,f)\<rangle> = nat_pairing`\<langle>g`n,perm_code(n,g)\<rangle>"
      unfolding perm_code_succ [OF succ(1)] by simp
    note e2 = nat_pairing_eq [OF apply_type [OF f succ(1)] perm_code_type [OF f succ(1)]
      apply_type [OF g succ(1)] perm_code_type [OF g succ(1)] e]
    show "\<forall>k\<in>succ(n). f`k = g`k" using e2(1) e2(2) succ(2) by blast
  qed
qed

definition perm_bound :: "i \<Rightarrow> i"
  where "perm_bound(f) \<equiv> \<mu> n. n \<in> nat \<and> (\<forall>k\<in>nat. n \<subseteq> k \<longrightarrow> f`k = k)"

lemma perm_bound: assumes f: "f \<in> Perms" shows "perm_bound(f) \<in> nat" "k \<in> nat \<Longrightarrow> perm_bound(f) \<subseteq> k \<Longrightarrow> f`k = k"
proof -
  from f obtain n where n: "n \<in> nat" "\<forall>k\<in>nat. n \<le> k \<longrightarrow> f`k = k" unfolding Perms_def by blast
  have "n \<in> nat \<and> (\<forall>k\<in>nat. n \<subseteq> k \<longrightarrow> f`k = k)"
    using n subset_imp_le [OF _ nat_into_Ord nat_into_Ord [OF n(1)]] by blast
  then have "perm_bound(f) \<in> nat \<and> (\<forall>k\<in>nat. perm_bound(f) \<subseteq> k \<longrightarrow> f`k = k)"
    unfolding perm_bound_def using nat_into_Ord [OF n(1)] by (rule LeastI)
  then show "perm_bound(f) \<in> nat" "k \<in> nat \<Longrightarrow> perm_bound(f) \<subseteq> k \<Longrightarrow> f`k = k" by blast+
qed

lemma perm_number_inj: "(\<lambda>f\<in>Perms. nat_pairing`\<langle>perm_bound(f),perm_code(perm_bound(f),f)\<rangle>) \<in> inj(Perms,nat)"
proof (rule lam_injective [where d = "\<lambda>n. THE f. f \<in> Perms \<and> nat_pairing`\<langle>perm_bound(f),perm_code(perm_bound(f),f)\<rangle> = n"])
  fix f assume f: "f \<in> Perms"
  let ?c = "\<lambda>f. nat_pairing`\<langle>perm_bound(f),perm_code(perm_bound(f),f)\<rangle>"
  have c: "perm_code(perm_bound(g),g) \<in> nat" if "g \<in> Perms" for g
    by (rule perm_code_type [OF PermsD(2) [OF that] perm_bound(1) [OF that]])
  show "?c(f) \<in> nat" using inj_is_fun [OF nat_pairing_inj] by (rule apply_type) (use perm_bound(1) [OF f] c [OF f] in blast)
  show "(THE g. g \<in> Perms \<and> ?c(g) = ?c(f)) = f"
  proof (rule the_equality)
    show "f \<in> Perms \<and> ?c(f) = ?c(f)" using f by blast
    fix g assume g: "g \<in> Perms \<and> ?c(g) = ?c(f)"
    then have gP: "g \<in> Perms" by blast
    note e = nat_pairing_eq [OF perm_bound(1) [OF gP] c [OF gP] perm_bound(1) [OF f] c [OF f]]
    have e1: "perm_bound(g) = perm_bound(f)" and e2: "perm_code(perm_bound(g),g) = perm_code(perm_bound(f),f)"
      using e g by blast+
    let ?n = "perm_bound(f)"
    have a: "\<forall>k\<in>?n. g`k = f`k"
      using perm_code_eq [OF PermsD(2) [OF gP] PermsD(2) [OF f] perm_bound(1) [OF f]] e2 unfolding e1 by blast
    show "g = f"
    proof (rule fun_extension [OF PermsD(2) [OF gP] PermsD(2) [OF f]])
      fix k assume k: "k \<in> nat"
      show "g`k = f`k"
      proof (cases "k \<in> ?n")
        case True then show ?thesis using a by blast
      next
        case False
        have "\<not> k < ?n" using False by (blast dest: ltD)
        then have "?n \<subseteq> k" using not_lt_iff_le [OF nat_into_Ord [OF k] nat_into_Ord [OF perm_bound(1) [OF f]]]
          by (blast dest: le_imp_subset)
        then show ?thesis using perm_bound(2) [OF f k] perm_bound(2) [OF gP k] unfolding e1 by simp
      qed
    qed
  qed
qed

context amenable
begin

lemma FN_perm_code [closure]: assumes n: "FNK(N,K,A)" and f: "FNK(N,K,F)" shows "FNK(N,K, \<lambda>e. perm_code(A(e),F(e)))"
proof (rule FN_app2 [of perm_code, OF _ n f])
  show "FNK(N,K, \<lambda>d. perm_code(fst(d),snd(d)))"
  proof (rule eps_recursion [of "\<lambda>n h f. if n \<in> nat then (if n = 0 then 0 else succ(nat_pairing`\<langle>f`(\<Union>(n)),h`(\<Union>(n))\<rangle>)) else 0"])
    show "FNK(N,K, \<lambda>d. if fst(d) \<in> nat then (if fst(d) = 0 then 0
        else succ(nat_pairing`\<langle>snd(snd(d))`(\<Union>(fst(d))),fst(snd(d))`(\<Union>(fst(d)))\<rangle>)) else 0)"
      by (intro closure FN_const [OF nat_pairing_K])
    fix n f
    show "perm_code(n,f) = (if n \<in> nat then (if n = 0 then 0
        else succ(nat_pairing`\<langle>f`(\<Union>(n)),(\<lambda>k\<in>n. perm_code(k,f))`(\<Union>(n))\<rangle>)) else 0)"
    proof (cases "n \<in> nat")
      case True
      then show ?thesis
      proof (cases rule: natE)
        case 0 then show ?thesis by (simp add: perm_code_0)
      next
        case (succ m)
        then have "\<Union>(succ(m)) = m" by (intro Ord_Union_succ_eq) simp
        then show ?thesis using succ by (simp add: perm_code_succ)
      qed
    next
      case False then show ?thesis unfolding perm_code_def by simp
    qed
  qed
qed

lemma FN_perm_bound [closure]: "FNK(N,K,F) \<Longrightarrow> FNK(N,K, \<lambda>e. perm_bound(F(e)))"
  by (rule FN_app1 [of perm_bound], unfold perm_bound_def, intro closure)

lemma Perms_countable: "\<exists>c. K(c) \<and> c \<in> inj(Perms,nat)"
proof (intro exI conjI)
  show "K(\<lambda>f\<in>Perms. nat_pairing`\<langle>perm_bound(f),perm_code(perm_bound(f),f)\<rangle>)"
    by (rule N_by, intro closure FN_const [OF nat_pairing_K])
qed (rule perm_number_inj)

lemma pairs_countable: "\<exists>c. K(c) \<and> c \<in> inj(nat \<times> nat,nat)"
  using nat_pairing_K nat_pairing_inj by blast

text \<open>The image of a countable set is countable.\<close>

lemma countable_image:
  assumes A: "K(A)" and c: "K(c)" "c \<in> inj(A,nat)" and F: "FNK(N,K,F)"
  shows "\<exists>d. K(d) \<and> d \<in> inj({F(a). a \<in> A},nat)"
proof (intro exI conjI)
  let ?m = "\<lambda>b. \<mu> n. \<exists>a\<in>A. F(a) = b \<and> c`a = n"
  let ?B = "{F(a). a \<in> A}"
  have m: "\<exists>a\<in>A. F(a) = b \<and> c`a = ?m(b)" "?m(b) \<in> nat" if b: "b \<in> ?B" for b
  proof -
    from b obtain a where a: "a \<in> A" "F(a) = b" by blast
    have "c`a \<in> nat" using inj_is_fun [OF c(2)] a(1) by (rule apply_type)
    then have "Ord(c`a)" by (rule nat_into_Ord)
    then show e: "\<exists>a\<in>A. F(a) = b \<and> c`a = ?m(b)" using a by (intro LeastI [of "\<lambda>n. \<exists>a\<in>A. F(a) = b \<and> c`a = n" "c`a"]) blast+
    then obtain a' where "a' \<in> A" "c`a' = ?m(b)" by blast
    then show "?m(b) \<in> nat" using apply_type [OF inj_is_fun [OF c(2)], of a'] by simp
  qed
  show "K(\<lambda>b\<in>?B. ?m(b))" by (rule N_by, intro closure FN_const [OF A] FN_const [OF c(1)] FN_app1 [OF F])
  show "(\<lambda>b\<in>?B. ?m(b)) \<in> inj(?B,nat)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "(\<lambda>b\<in>?B. ?m(b)) \<in> ?B \<rightarrow> nat" using m(2) by (rule lam_type)
    fix b b' assume b: "b \<in> ?B" "b' \<in> ?B" and e: "(\<lambda>b\<in>?B. ?m(b))`b = (\<lambda>b\<in>?B. ?m(b))`b'"
    then have e': "?m(b) = ?m(b')" by simp
    from m(1) [OF b(1)] obtain a where a: "a \<in> A" "F(a) = b" "c`a = ?m(b)" by blast
    from m(1) [OF b(2)] obtain a' where a': "a' \<in> A" "F(a') = b'" "c`a' = ?m(b')" by blast
    have "c`a = c`a'" using a(3) a'(3) e' by simp
    from inj_apply_equality [OF c(2) this a(1) a'(1)] have "a = a'" .
    then show "b = b'" using a(2) a'(2) by simp
  qed
qed

end

end
