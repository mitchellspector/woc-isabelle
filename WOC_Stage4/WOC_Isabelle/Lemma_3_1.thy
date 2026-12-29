theory Lemma_3_1
  imports ZF
begin

text \<open>
  Lemma 3.1 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433), for \<lambda> = \<omega>:

    In ZF, a well-orderable unbounded family of functions from \<omega> to \<omega> gives a function d from the
    infinite subsets of \<omega> to \<omega> that counts down along every forward orbit. The parity of d is a
    two-coloring of the infinite subsets of \<omega> with no infinite homogeneous set.

  The two results are the theorems \<open>Lemma_3_1\<close> and \<open>Lemma_3_1_coloring\<close> at the end of the file.
  Every step is proved. The theory ZF imported above does not include the axiom of choice.

  The proof follows the paper. For \<lambda> = \<omega> the paper takes b_i = i, so the intervals of the
  partition are [f(j), f(j+1)). The paper's clause that d depends only on the first \<omega> members of
  its argument says nothing when \<lambda> = \<omega>, because infinite subsets of \<omega> have order type \<omega>.
\<close>

section \<open>The notions in the statement\<close>

notation nat (\<open>\<omega>\<close>)

text \<open>
  \<open>[X]\<^sup>\<omega>\<close> is the set of infinite subsets of \<open>X\<close>. It is used only for \<open>X \<subseteq> \<omega>\<close>, where these are the
  subsets of order type \<open>\<omega>\<close>, as in the paper.
\<close>

definition infinite_subsets :: "i \<Rightarrow> i"  (\<open>[_]\<^sup>\<omega>\<close>)
  where "[X]\<^sup>\<omega> \<equiv> {a \<in> Pow(X). \<not> Finite(a)}"

text \<open>
  The partition relation \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>\<close>: for every coloring \<open>c : [\<omega>]\<^sup>\<omega> \<rightarrow> 2\<close> there is an infinite
  \<open>H \<subseteq> \<omega>\<close> such that \<open>c\<close> is constant on \<open>[H]\<^sup>\<omega>\<close>.
\<close>

definition omega_arrow :: o  (\<open>\<omega> \<rightarrow> '(\<omega>')\<^sup>\<omega>\<close>)
  where "\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega> \<equiv> \<forall>c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> 2. \<exists>H \<in> [\<omega>]\<^sup>\<omega>. \<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>\<omega>. c`a = i"

text \<open>\<open>f \<le>\<^sup>* g\<close> means that \<open>f(n) \<le> g(n)\<close> for all sufficiently large \<open>n\<close>.\<close>

definition eventually_le :: "[i,i] \<Rightarrow> o"  (infixl \<open>\<le>\<^sup>*\<close> 50)
  where "f \<le>\<^sup>* g \<equiv> \<exists>m\<in>\<omega>. \<forall>n\<in>\<omega>. m \<le> n \<longrightarrow> f`n \<le> g`n"

text \<open>A family of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> is unbounded if no single \<open>g\<close> satisfies \<open>f \<le>\<^sup>* g\<close> for
  every \<open>f\<close> in the family.\<close>

definition unbounded_family :: "i \<Rightarrow> o"
  where "unbounded_family(F) \<equiv> F \<subseteq> \<omega> \<rightarrow> \<omega> \<and> \<not> (\<exists>g \<in> \<omega> \<rightarrow> \<omega>. \<forall>f\<in>F. f \<le>\<^sup>* g)"

text \<open>\<open>S(a)\<close> is \<open>a\<close> without its least member. The forward orbit of \<open>a\<close> consists of the sets
  \<open>S^j (a)\<close> for \<open>j \<in> \<omega>\<close>, beginning with \<open>a\<close> itself. (\<open>\<mu> n\<close> means "the least n such that".)\<close>

definition minimum :: "i \<Rightarrow> i"
  where "minimum(a) \<equiv> \<mu> n. n \<in> a"

definition S :: "i \<Rightarrow> i"
  where "S(a) \<equiv> a - {minimum(a)}"

section \<open>Preliminaries\<close>

lemmas [trans] = le_trans lt_trans1 lt_trans2

subsection \<open>Infinite subsets of \<omega>\<close>

lemma infD: "a \<in> [\<omega>]\<^sup>\<omega> \<Longrightarrow> a \<subseteq> \<omega>" "a \<in> [\<omega>]\<^sup>\<omega> \<Longrightarrow> \<not> Finite(a)"
  by (auto simp: infinite_subsets_def)

lemma infI: "a \<subseteq> \<omega> \<Longrightarrow> \<not> Finite(a) \<Longrightarrow> a \<in> [\<omega>]\<^sup>\<omega>"
  by (simp add: infinite_subsets_def)

lemma inf_nat: "a \<in> [\<omega>]\<^sup>\<omega> \<Longrightarrow> n \<in> a \<Longrightarrow> n \<in> \<omega>"
  using infD(1) by blast

lemma inf_beyond:
  assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" and m: "m \<in> \<omega>" shows "\<exists>n\<in>a. m \<le> n"
proof (rule ccontr)
  assume no: "\<not> (\<exists>n\<in>a. m \<le> n)"
  have "a \<subseteq> m"
  proof
    fix n assume n: "n \<in> a"
    with no have "\<not> m \<le> n" by blast
    then have "n < m" using m inf_nat [OF a n] by (simp add: not_le_iff_lt nat_into_Ord)
    then show "n \<in> m" by (rule ltD)
  qed
  then have "Finite(a)" using nat_into_Finite [OF m] by (rule subset_Finite)
  with infD(2) [OF a] show False ..
qed

lemma minimum_in: assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" shows "minimum(a) \<in> a"
proof -
  from inf_beyond [OF a nat_0I] obtain n where n: "n \<in> a" by blast
  show ?thesis unfolding minimum_def
    using n nat_into_Ord [OF inf_nat [OF a n]] by (rule LeastI [where P = "\<lambda>n. n \<in> a"])
qed

lemma minimum_le: assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" and n: "n \<in> a" shows "minimum(a) \<le> n"
  unfolding minimum_def
  using n nat_into_Ord [OF inf_nat [OF a n]] by (rule Least_le [where P = "\<lambda>n. n \<in> a"])

lemma S_subset: "S(a) \<subseteq> a"
  by (auto simp: S_def)

lemma S_inf [TC]: assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" shows "S(a) \<in> [\<omega>]\<^sup>\<omega>"
proof (rule infI)
  show "S(a) \<subseteq> \<omega>" using S_subset infD(1) [OF a] by blast
  show "\<not> Finite(S(a))"
  proof
    assume "Finite(S(a))"
    then have "Finite(a)" unfolding S_def by (rule Diff_sing_Finite)
    with infD(2) [OF a] show False ..
  qed
qed

lemma iter_inf: "n \<in> \<omega> \<Longrightarrow> a \<in> [\<omega>]\<^sup>\<omega> \<Longrightarrow> S^n (a) \<in> [\<omega>]\<^sup>\<omega>"
  by (induct n rule: nat_induct) (simp_all add: S_inf)

lemma iter_subset: "n \<in> \<omega> \<Longrightarrow> S^n (a) \<subseteq> a"
proof (induct n rule: nat_induct)
  case 0 show ?case by simp
next
  case (succ n) then show ?case using S_subset [of "S^n (a)"] by auto
qed

text \<open>Every tail \<open>a - n = {k \<in> a. n \<le> k}\<close> lies on the forward orbit of \<open>a\<close>.\<close>

lemma tail_on_orbit:
  assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" and n: "n \<in> \<omega>" shows "\<exists>p\<in>\<omega>. S^p (a) = a - n"
  using n
proof (induct n rule: nat_induct)
  case 0 show ?case by (rule bexI [of _ 0]) simp_all
next
  case (succ n)
  then obtain p where p: "p \<in> \<omega>" and e: "S^p (a) = a - n" by blast
  show ?case
  proof (cases "n \<in> a")
    case True
    have "minimum(a - n) = n" unfolding minimum_def
    proof (rule Least_equality)
      show "n \<in> a - n" using True by (blast elim: mem_irrefl)
      show "Ord(n)" using succ by (simp add: nat_into_Ord)
      show "\<And>x. x < n \<Longrightarrow> x \<notin> a - n" by (blast dest: ltD)
    qed
    then have "S^(succ(p)) (a) = a - succ(n)" using e by (auto simp: S_def)
    then show ?thesis using p by (blast intro: nat_succI)
  next
    case False
    then have "a - succ(n) = a - n" by blast
    then show ?thesis using p e by auto
  qed
qed

subsection \<open>Counting finite sets\<close>

lemma card_mono: assumes "A \<subseteq> B" "Finite(B)" shows "|A| \<le> |B|"
proof -
  from Finite_imp_well_ord [OF \<open>Finite(B)\<close>] obtain r where "well_ord(B,r)" ..
  then show ?thesis using subset_imp_lepoll [OF \<open>A \<subseteq> B\<close>] by (rule well_ord_lepoll_imp_cardinal_le)
qed

lemma card_Un_le: assumes A: "Finite(A)" and B: "Finite(B)" shows "|A \<union> B| \<le> |A| #+ |B|"
  using A
proof (induct rule: Finite_induct)
  case 0 show ?case using B by simp
next
  case (cons x A)
  then have fin: "Finite(A \<union> B)" using B by simp
  then have t: "|A \<union> B| \<in> \<omega>" by simp
  have "|cons(x,A) \<union> B| \<le> succ(|A \<union> B|)"
  proof (cases "x \<in> A \<union> B")
    case True
    then have e: "cons(x,A) \<union> B = A \<union> B" by blast
    have "|A \<union> B| < succ(|A \<union> B|)" using t by simp
    then show ?thesis unfolding e by (rule leI)
  next
    case False
    then have "|cons(x, A \<union> B)| = succ(|A \<union> B|)" using fin by simp
    then show ?thesis using fin by (simp add: Un_cons)
  qed
  also have "succ(|A \<union> B|) \<le> succ(|A| #+ |B|)" using cons by simp
  finally show ?case using cons by simp
qed

lemma card_Diff_sing: assumes "Finite(A)" "x \<in> A" shows "|A - {x}| = |A| #- 1"
proof -
  have "succ(|A - {x}|) = |A|" using assms by (rule Finite_imp_succ_cardinal_Diff)
  then have "|A| #- 1 = succ(|A - {x}|) #- 1" by simp
  also have "\<dots> = |A - {x}|" using assms by (simp add: Finite_Diff)
  finally show ?thesis ..
qed

section \<open>The proof\<close>

subsection \<open>The functions f_\<xi>\<close>

text \<open>The maximum of \<open>h(0), \<dots>, h(n)\<close>. For natural numbers it is their union.\<close>

definition max_upto :: "[i,i] \<Rightarrow> i"
  where "max_upto(h,n) \<equiv> \<Union>i\<in>succ(n). h`i"

text \<open>The paper's \<open>f_\<xi>\<close>, made from \<open>h = h_\<xi>\<close>: \<open>f(0) = 0\<close>, and \<open>f(n) = n + max {h(i) : i \<le> n}\<close> for
  \<open>n > 0\<close>.\<close>

definition norm :: "i \<Rightarrow> i"
  where "norm(h) \<equiv> \<lambda>n\<in>\<omega>. if n = 0 then 0 else n #+ max_upto(h,n)"

text \<open>The only properties of \<open>f\<close> used below: \<open>f(0) = 0\<close>, and \<open>f\<close> is strictly increasing.\<close>

definition normalized :: "i \<Rightarrow> o"
  where "normalized(f) \<equiv> f \<in> \<omega> \<rightarrow> \<omega> \<and> f`0 = 0 \<and> (\<forall>m\<in>\<omega>. \<forall>n\<in>\<omega>. m < n \<longrightarrow> f`m < f`n)"

lemma max_upto_type: assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" and n: "n \<in> \<omega>" shows "max_upto(h,n) \<in> \<omega>"
  using n
proof (induct n rule: nat_induct)
  case 0 show ?case using apply_type [OF h nat_0I] by (simp add: max_upto_def)
next
  case (succ n)
  have "max_upto(h,succ(n)) = h`succ(n) \<union> max_upto(h,n)" unfolding max_upto_def by blast
  then show ?case using succ(2) apply_type [OF h nat_succI [OF succ(1)]] by (simp add: Un_nat_type)
qed

lemma max_upto_mono:
  assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" and m: "m \<le> n" and n: "n \<in> \<omega>"
  shows "max_upto(h,m) \<le> max_upto(h,n)"
proof (rule subset_imp_le)
  have mw: "m \<in> \<omega>" using m n by (rule le_in_nat)
  have "succ(m) \<subseteq> succ(n)" using m by (simp add: le_imp_subset)
  then show "max_upto(h,m) \<subseteq> max_upto(h,n)" unfolding max_upto_def by blast
  show "Ord(max_upto(h,m))" "Ord(max_upto(h,n))" using max_upto_type [OF h] mw n by simp_all
qed

lemma le_max_upto: assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" and n: "n \<in> \<omega>" shows "h`n \<le> max_upto(h,n)"
proof (rule subset_imp_le)
  show "h`n \<subseteq> max_upto(h,n)" unfolding max_upto_def by blast
  show "Ord(h`n)" "Ord(max_upto(h,n))" using apply_type [OF h n] max_upto_type [OF h n] by simp_all
qed

lemma norm_type: assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" shows "norm(h) \<in> \<omega> \<rightarrow> \<omega>"
  unfolding norm_def by (rule lam_type) simp

lemma norm_pos: "n \<in> \<omega> \<Longrightarrow> n \<noteq> 0 \<Longrightarrow> norm(h)`n = n #+ max_upto(h,n)"
  by (simp add: norm_def)

lemma norm_normalized: assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" shows "normalized(norm(h))"
  unfolding normalized_def
proof (intro conjI ballI impI)
  show "norm(h) \<in> \<omega> \<rightarrow> \<omega>" using h by (rule norm_type)
  show "norm(h)`0 = 0" by (simp add: norm_def)
  fix m n assume m: "m \<in> \<omega>" and n: "n \<in> \<omega>" and mn: "m < n"
  from mn have n0: "n \<noteq> 0" by auto
  show "norm(h)`m < norm(h)`n"
  proof (cases "m = 0")
    case True
    have "0 < n" using mn True by simp
    also have "n \<le> n #+ max_upto(h,n)" using n by (rule add_le_self)
    finally show ?thesis using True n n0 by (simp add: norm_def)
  next
    case False
    have "max_upto(h,m) \<le> max_upto(h,n)" using h leI [OF mn] n by (rule max_upto_mono)
    with mn have "m #+ max_upto(h,m) < n #+ max_upto(h,n)"
      using n max_upto_type [OF h n] by (rule add_lt_le_mono)
    then show ?thesis using False m n n0 by (simp add: norm_pos)
  qed
qed

lemma le_norm: assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" shows "h \<le>\<^sup>* norm(h)"
  unfolding eventually_le_def
proof (rule bexI [of _ 1], intro ballI impI)
  fix n assume n: "n \<in> \<omega>" and "1 \<le> n"
  then have n0: "n \<noteq> 0" by auto
  have "h`n \<le> max_upto(h,n)" using h n by (rule le_max_upto)
  also have "max_upto(h,n) \<le> n #+ max_upto(h,n)" using max_upto_type [OF h n] by (rule add_le_self2)
  finally show "h`n \<le> norm(h)`n" using n n0 by (simp add: norm_pos)
qed simp

lemma eventually_le_trans:
  assumes fg: "f \<le>\<^sup>* g" and gh: "g \<le>\<^sup>* h" shows "f \<le>\<^sup>* h"
proof -
  from fg obtain m where m: "m \<in> \<omega>" and 1: "\<forall>n\<in>\<omega>. m \<le> n \<longrightarrow> f`n \<le> g`n" unfolding eventually_le_def ..
  from gh obtain k where k: "k \<in> \<omega>" and 2: "\<forall>n\<in>\<omega>. k \<le> n \<longrightarrow> g`n \<le> h`n" unfolding eventually_le_def ..
  show ?thesis unfolding eventually_le_def
  proof (rule bexI [of _ "m \<union> k"], intro ballI impI)
    fix n assume n: "n \<in> \<omega>" and mk: "m \<union> k \<le> n"
    have "m \<le> m \<union> k" "k \<le> m \<union> k" using m k by (simp_all add: Un_upper1_le Un_upper2_le)
    then have "m \<le> n" "k \<le> n" using mk by (blast intro: le_trans)+
    with 1 2 n have "f`n \<le> g`n" "g`n \<le> h`n" by blast+
    then show "f`n \<le> h`n" by (rule le_trans)
  qed (rule Un_nat_type [OF m k])
qed

subsection \<open>Blocks and counts\<close>

text \<open>The interval \<open>I_j = [f(j), f(j+1))\<close> of the partition given by \<open>f\<close>\<close>

definition block :: "[i,i] \<Rightarrow> i"
  where "block(f,j) \<equiv> {n \<in> \<omega>. f`j \<le> n \<and> n < f`succ(j)}"

text \<open>The numbers \<open>|a \<inter> I_j|\<close> are unbounded as \<open>j\<close> varies.\<close>

definition unbounded_counts :: "[i,i] \<Rightarrow> o"
  where "unbounded_counts(a,f) \<equiv> \<forall>r\<in>\<omega>. \<exists>j\<in>\<omega>. r \<le> |a \<inter> block(f,j)|"

lemma normD:
  assumes "normalized(f)"
  shows "f \<in> \<omega> \<rightarrow> \<omega>" "f`0 = 0" "\<And>m n. m < n \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> f`m < f`n"
  using assms by (auto simp: normalized_def lt_nat_in_nat)

lemma norm_val: "normalized(f) \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> f`n \<in> \<omega>"
  by (rule apply_type [OF normD(1)])

lemma norm_le: assumes f: "normalized(f)" and mn: "m \<le> n" and n: "n \<in> \<omega>" shows "f`m \<le> f`n"
  using mn
proof (rule leE)
  assume "m < n" then show ?thesis using normD(3) [OF f _ n] by (blast intro: leI)
next
  assume "m = n" then show ?thesis using norm_val [OF f n] by simp
qed

lemma finite_block: assumes f: "normalized(f)" and j: "j \<in> \<omega>" shows "Finite(a \<inter> block(f,j))"
proof (rule subset_Finite)
  show "a \<inter> block(f,j) \<subseteq> f`succ(j)" by (auto simp: block_def dest: ltD)
  show "Finite(f`succ(j))" using norm_val [OF f] j by (simp add: nat_into_Finite)
qed

text \<open>Every infinite \<open>a\<close> has at least \<open>k\<close> members below some \<open>i\<close>.\<close>

lemma count_large:
  assumes a: "a \<in> [\<omega>]\<^sup>\<omega>" and k: "k \<in> \<omega>" shows "\<exists>i\<in>\<omega>. k \<le> |a \<inter> i|"
  using k
proof (induct k rule: nat_induct)
  case 0 show ?case by (rule bexI [of _ 0]) simp_all
next
  case (succ k)
  then obtain i where i: "i \<in> \<omega>" and ki: "k \<le> |a \<inter> i|" by blast
  from inf_beyond [OF a i] obtain n where n: "n \<in> a" and le: "i \<le> n" by blast
  have nw: "n \<in> \<omega>" using a n by (rule inf_nat)
  have fin: "Finite(a \<inter> i)" "Finite(a \<inter> succ(n))"
    using i nw by (blast intro: subset_Finite nat_into_Finite nat_succI)+
  have new: "n \<notin> a \<inter> i"
    using le by (blast dest: ltI [OF _ nat_into_Ord [OF i]] intro: lt_trans1 lt_irrefl)
  have sub: "cons(n, a \<inter> i) \<subseteq> a \<inter> succ(n)" using n le_imp_subset [OF le] by blast
  have "succ(k) \<le> succ(|a \<inter> i|)" using ki by simp
  also have "succ(|a \<inter> i|) = |cons(n, a \<inter> i)|" using fin new by simp
  also have "|cons(n, a \<inter> i)| \<le> |a \<inter> succ(n)|" using sub fin(2) by (rule card_mono)
  finally show ?case using nw by blast
qed

text \<open>If every interval contains at most \<open>M\<close> points of \<open>a\<close>, the first \<open>n\<close> intervals together
  contain at most \<open>M n\<close> of them.\<close>

lemma counts_bound:
  assumes f: "normalized(f)" and M: "M \<in> \<omega>" and b: "\<forall>j\<in>\<omega>. |a \<inter> block(f,j)| \<le> M" and n: "n \<in> \<omega>"
  shows "|a \<inter> f`n| \<le> M #* n"
  using n
proof (induct n rule: nat_induct)
  case 0 show ?case by (simp add: normD(2) [OF f])
next
  case (succ n)
  have fin: "Finite(a \<inter> f`n)"
    using norm_val [OF f succ(1)] by (blast intro: subset_Finite nat_into_Finite)
  have finb: "Finite(a \<inter> block(f,n))" using f succ(1) by (rule finite_block)
  have o: "Ord(f`n)" "Ord(f`succ(n))" using norm_val [OF f] succ(1) by simp_all
  have "a \<inter> f`succ(n) \<subseteq> (a \<inter> f`n) \<union> (a \<inter> block(f,n))"
  proof
    fix x assume x: "x \<in> a \<inter> f`succ(n)"
    then have xf: "x < f`succ(n)" using o by (blast intro: ltI)
    have xw: "x \<in> \<omega>" using xf norm_val [OF f] succ(1) by (blast intro: lt_nat_in_nat)
    show "x \<in> (a \<inter> f`n) \<union> (a \<inter> block(f,n))"
    proof (cases "x < f`n")
      case True then show ?thesis using x by (blast dest: ltD)
    next
      case False
      then have "f`n \<le> x" using o xw by (simp add: not_lt_iff_le nat_into_Ord)
      then show ?thesis using x xf xw by (simp add: block_def)
    qed
  qed
  then have "|a \<inter> f`succ(n)| \<le> |(a \<inter> f`n) \<union> (a \<inter> block(f,n))|"
    using fin finb by (intro card_mono) simp_all
  also have "|(a \<inter> f`n) \<union> (a \<inter> block(f,n))| \<le> |a \<inter> f`n| #+ |a \<inter> block(f,n)|"
    using fin finb by (rule card_Un_le)
  also have "|a \<inter> f`n| #+ |a \<inter> block(f,n)| \<le> M #* n #+ M"
    using succ b M by (intro add_le_mono) simp_all
  finally show ?case by (simp add: add_commute)
qed

text \<open>
  The key step: for every \<open>a\<close>, some member of the family gives unbounded counts. Otherwise put
  \<open>g(n) = min {i : |a \<inter> i| > n #* n}\<close>. This is the paper's \<open>g\<close>, since \<open>|a \<inter> i| > n #* n\<close> says
  exactly that \<open>a(n #* n) < i\<close>. Then \<open>f_\<xi> \<le>\<^sup>* g\<close> for every \<open>\<xi>\<close>, a contradiction.
\<close>

lemma some_unbounded_counts:
  assumes F: "unbounded_family(F)" and a: "a \<in> [\<omega>]\<^sup>\<omega>"
  shows "\<exists>h\<in>F. unbounded_counts(a, norm(h))"
proof (rule ccontr)
  assume no: "\<not> (\<exists>h\<in>F. unbounded_counts(a, norm(h)))"
  let ?g = "\<lambda>n\<in>\<omega>. \<mu> i. n #* n < |a \<inter> i|"
  have ex: "\<exists>i\<in>\<omega>. n #* n < |a \<inter> i|" for n
  proof -
    have "succ(n #* n) \<in> \<omega>" by simp
    from count_large [OF a this] obtain i where "i \<in> \<omega>" "succ(n #* n) \<le> |a \<inter> i|" by blast
    then show ?thesis by (blast intro: succ_leE)
  qed
  have gw: "(\<mu> i. n #* n < |a \<inter> i|) \<in> \<omega>" and gl: "n #* n < |a \<inter> (\<mu> i. n #* n < |a \<inter> i|)|" for n
  proof -
    from ex [of n] obtain i where i: "i \<in> \<omega>" and l: "n #* n < |a \<inter> i|" by blast
    have "(\<mu> i. n #* n < |a \<inter> i|) \<le> i"
      using l nat_into_Ord [OF i] by (rule Least_le [where P = "\<lambda>i. n #* n < |a \<inter> i|"])
    then show "(\<mu> i. n #* n < |a \<inter> i|) \<in> \<omega>" using i by (rule le_in_nat)
    show "n #* n < |a \<inter> (\<mu> i. n #* n < |a \<inter> i|)|"
      using l nat_into_Ord [OF i] by (rule LeastI [where P = "\<lambda>i. n #* n < |a \<inter> i|"])
  qed
  have g: "?g \<in> \<omega> \<rightarrow> \<omega>" using gw by (intro lam_type)
  have "\<forall>h\<in>F. h \<le>\<^sup>* ?g"
  proof
    fix h assume h: "h \<in> F"
    with F have hw: "h \<in> \<omega> \<rightarrow> \<omega>" by (auto simp: unbounded_family_def)
    let ?f = "norm(h)"
    have f: "normalized(?f)" using hw by (rule norm_normalized)
    from no h have "\<not> unbounded_counts(a, ?f)" by blast
    then obtain M where M: "M \<in> \<omega>" and nb: "\<forall>j\<in>\<omega>. \<not> M \<le> |a \<inter> block(?f,j)|"
      unfolding unbounded_counts_def by blast
    have b: "\<forall>j\<in>\<omega>. |a \<inter> block(?f,j)| \<le> M"
    proof
      fix j assume j: "j \<in> \<omega>"
      have "|a \<inter> block(?f,j)| \<in> \<omega>" using finite_block [OF f j] by simp
      moreover from nb j have "\<not> M \<le> |a \<inter> block(?f,j)|" ..
      ultimately have "|a \<inter> block(?f,j)| < M" using M by (simp add: not_le_iff_lt nat_into_Ord)
      then show "|a \<inter> block(?f,j)| \<le> M" by (rule leI)
    qed
    have "?f \<le>\<^sup>* ?g" unfolding eventually_le_def
    proof (rule bexI [OF _ M], intro ballI impI)
      fix n assume n: "n \<in> \<omega>" and Mn: "M \<le> n"
      let ?i = "\<mu> i. n #* n < |a \<inter> i|"
      have fw: "?f`n \<in> \<omega>" using f n by (rule norm_val)
      have "\<not> ?i \<le> ?f`n"
      proof
        assume "?i \<le> ?f`n"
        then have "a \<inter> ?i \<subseteq> a \<inter> ?f`n" by (blast dest: le_imp_subset)
        moreover have "Finite(a \<inter> ?f`n)" using fw by (blast intro: subset_Finite nat_into_Finite)
        ultimately have "|a \<inter> ?i| \<le> |a \<inter> ?f`n|" by (rule card_mono)
        also have "|a \<inter> ?f`n| \<le> M #* n" using f M b n by (rule counts_bound)
        also have "M #* n \<le> n #* n" using Mn n by (rule mult_le_mono1)
        finally have "|a \<inter> ?i| \<le> n #* n" .
        with gl [of n] have "n #* n < n #* n" by (rule lt_trans2)
        then show False by (rule lt_irrefl)
      qed
      then have "?f`n < ?i" using fw gw [of n] by (simp add: not_le_iff_lt nat_into_Ord)
      then show "?f`n \<le> ?g`n" using n by (simp add: leI)
    qed
    with le_norm [OF hw] show "h \<le>\<^sup>* ?g" by (rule eventually_le_trans)
  qed
  with g F show False unfolding unbounded_family_def by blast
qed

subsection \<open>The function d for a fixed partition\<close>

text \<open>The index of the first interval that meets \<open>a\<close>; then \<open>d(a)\<close>, the number of points of \<open>a\<close> in
  that interval, minus one\<close>

definition first_block :: "[i,i] \<Rightarrow> i"
  where "first_block(f,a) \<equiv> \<mu> j. a \<inter> block(f,j) \<noteq> 0"

definition count_down :: "[i,i] \<Rightarrow> i"
  where "count_down(f,a) \<equiv> |a \<inter> block(f, first_block(f,a))| #- 1"

text \<open>The intervals cover \<open>\<omega>\<close>.\<close>

lemma in_some_block:
  assumes f: "normalized(f)" and n: "n \<in> \<omega>" shows "\<exists>j\<in>\<omega>. n \<in> block(f,j)"
  using n
proof (induct n rule: nat_induct)
  case 0
  have "f`0 < f`1" by (rule normD(3) [OF f]) simp_all
  then have "0 \<in> block(f,0)" by (simp add: block_def normD(2) [OF f])
  then show ?case by blast
next
  case (succ n)
  then obtain j where j: "j \<in> \<omega>" and nj: "n \<in> block(f,j)" by blast
  then have lo: "f`j \<le> n" and hi: "n < f`succ(j)" by (simp_all add: block_def)
  have w: "f`succ(j) \<in> \<omega>" using f nat_succI [OF j] by (rule norm_val)
  show ?case
  proof (cases "succ(n) < f`succ(j)")
    case True
    moreover have "f`j \<le> succ(n)" using lo by (rule le_trans) (simp add: leI succ)
    ultimately have "succ(n) \<in> block(f,j)" using succ by (simp add: block_def)
    then show ?thesis using j by blast
  next
    case False
    then have le: "f`succ(j) \<le> succ(n)" using w succ(1) by (simp add: not_lt_iff_le)
    have "succ(n) \<le> f`succ(j)" using hi by (rule succ_leI)
    also have "f`succ(j) < f`succ(succ(j))" by (rule normD(3) [OF f]) (simp_all add: j)
    finally have "succ(n) \<in> block(f,succ(j))" using le succ(1) by (simp add: block_def)
    then show ?thesis using j by blast
  qed
qed

text \<open>The first interval that meets \<open>a\<close> is the one that contains the least member of \<open>a\<close>.\<close>

lemma first_block_props:
  assumes f: "normalized(f)" and a: "a \<in> [\<omega>]\<^sup>\<omega>"
  shows "first_block(f,a) \<in> \<omega>" "minimum(a) \<in> a \<inter> block(f, first_block(f,a))"
    "i < first_block(f,a) \<Longrightarrow> a \<inter> block(f,i) = 0"
proof -
  let ?j = "first_block(f,a)"
  have ma: "minimum(a) \<in> a" using a by (rule minimum_in)
  obtain i where i: "i \<in> \<omega>" and mi: "minimum(a) \<in> block(f,i)"
    using in_some_block [OF f inf_nat [OF a ma]] by blast
  have ne: "a \<inter> block(f,i) \<noteq> 0" using ma mi by blast
  have ji: "?j \<le> i" unfolding first_block_def
    using ne nat_into_Ord [OF i] by (rule Least_le [where P = "\<lambda>j. a \<inter> block(f,j) \<noteq> 0"])
  show jw: "?j \<in> \<omega>" using ji i by (rule le_in_nat)
  have "a \<inter> block(f,?j) \<noteq> 0" unfolding first_block_def
    using ne nat_into_Ord [OF i] by (rule LeastI [where P = "\<lambda>j. a \<inter> block(f,j) \<noteq> 0"])
  then obtain n where n: "n \<in> a" and nb: "n \<in> block(f,?j)" by blast
  have "minimum(a) \<le> n" using a n by (rule minimum_le)
  also have "n < f`succ(?j)" using nb by (simp add: block_def)
  finally have hi: "minimum(a) < f`succ(?j)" .
  have "f`?j \<le> f`i" using f ji i by (rule norm_le)
  also have "f`i \<le> minimum(a)" using mi by (simp add: block_def)
  finally have lo: "f`?j \<le> minimum(a)" .
  show "minimum(a) \<in> a \<inter> block(f,?j)" using ma lo hi inf_nat [OF a ma] by (simp add: block_def)
  show "a \<inter> block(f,i) = 0" if "i < ?j" for i
  proof (rule ccontr)
    assume "a \<inter> block(f,i) \<noteq> 0"
    then show False using that unfolding first_block_def
      by (rule less_LeastE [where P = "\<lambda>j. a \<inter> block(f,j) \<noteq> 0"])
  qed
qed

lemma first_block_eq:
  assumes "j \<in> \<omega>" "a \<inter> block(f,j) \<noteq> 0" "\<And>i. i < j \<Longrightarrow> a \<inter> block(f,i) = 0"
  shows "first_block(f,a) = j"
  unfolding first_block_def
  by (rule Least_equality) (use assms in simp_all)

text \<open>If \<open>d(a) > 0\<close>, the same interval is still the first one that meets \<open>S(a)\<close>, and it contains
  one point less.\<close>

lemma count_down_S:
  assumes f: "normalized(f)" and a: "a \<in> [\<omega>]\<^sup>\<omega>" and pos: "count_down(f,a) \<noteq> 0"
  shows "count_down(f,S(a)) = count_down(f,a) #- 1"
proof -
  let ?j = "first_block(f,a)"
  let ?B = "a \<inter> block(f,?j)"
  note j = first_block_props(1) [OF f a] and m = first_block_props(2) [OF f a]
  have fin: "Finite(?B)" using f j by (rule finite_block)
  have eq: "S(a) \<inter> block(f,?j) = ?B - {minimum(a)}" by (auto simp: S_def)
  have card: "|S(a) \<inter> block(f,?j)| = count_down(f,a)"
    unfolding eq count_down_def using fin m by (rule card_Diff_sing)
  have "first_block(f,S(a)) = ?j"
  proof (rule first_block_eq [OF j])
    show "S(a) \<inter> block(f,?j) \<noteq> 0"
    proof
      assume "S(a) \<inter> block(f,?j) = 0"
      with card pos show False by simp
    qed
    fix i assume "i < ?j"
    then have "a \<inter> block(f,i) = 0" by (rule first_block_props(3) [OF f a])
    then show "S(a) \<inter> block(f,i) = 0" using S_subset by blast
  qed
  then show ?thesis using card by (simp add: count_down_def [of f "S(a)"])
qed

text \<open>If the counts are unbounded, \<open>d\<close> takes arbitrarily large values on the orbit of \<open>a\<close>: delete
  everything below an interval that contains many points of \<open>a\<close>.\<close>

lemma count_down_large:
  assumes f: "normalized(f)" and a: "a \<in> [\<omega>]\<^sup>\<omega>" and u: "unbounded_counts(a,f)" and r: "r \<in> \<omega>"
  shows "\<exists>p\<in>\<omega>. r \<le> count_down(f, S^p (a))"
proof -
  from u nat_succI [OF r] obtain j where j: "j \<in> \<omega>" and big: "succ(r) \<le> |a \<inter> block(f,j)|"
    unfolding unbounded_counts_def by blast
  have fj: "f`j \<in> \<omega>" using f j by (rule norm_val)
  let ?t = "a - f`j"
  have same: "?t \<inter> block(f,j) = a \<inter> block(f,j)"
  proof
    show "?t \<inter> block(f,j) \<subseteq> a \<inter> block(f,j)" by blast
    show "a \<inter> block(f,j) \<subseteq> ?t \<inter> block(f,j)"
    proof
      fix x assume x: "x \<in> a \<inter> block(f,j)"
      then have "f`j \<le> x" by (simp add: block_def)
      then have "x \<notin> f`j" using fj by (blast dest: ltI lt_trans1 intro: nat_into_Ord elim: lt_irrefl)
      then show "x \<in> ?t \<inter> block(f,j)" using x by blast
    qed
  qed
  have "first_block(f,?t) = j"
  proof (rule first_block_eq [OF j])
    show "?t \<inter> block(f,j) \<noteq> 0"
    proof
      assume "?t \<inter> block(f,j) = 0"
      with same big show False by simp
    qed
    fix i assume i: "i < j"
    show "?t \<inter> block(f,i) = 0"
    proof (rule equals0I)
      fix x assume x: "x \<in> ?t \<inter> block(f,i)"
      then have "x < f`succ(i)" by (simp add: block_def)
      also have "f`succ(i) \<le> f`j" using f succ_leI [OF i] j by (rule norm_le)
      finally have "x \<in> f`j" by (rule ltD)
      then show False using x by blast
    qed
  qed
  then have val: "count_down(f,?t) = |a \<inter> block(f,j)| #- 1" by (simp add: count_down_def same)
  have "|a \<inter> block(f,j)| \<in> \<omega>" using finite_block [OF f j] by simp
  then obtain c where "c \<in> \<omega>" "|a \<inter> block(f,j)| = succ(c)" using big by (cases rule: natE) auto
  then have large: "r \<le> count_down(f,?t)" using big val by simp
  obtain p where p: "p \<in> \<omega>" and e: "S^p (a) = ?t" using tail_on_orbit [OF a fj] by blast
  from large have "r \<le> count_down(f, S^p (a))" unfolding e .
  then show ?thesis using p ..
qed

subsection \<open>Selecting the partition\<close>

text \<open>Deleting the least point changes each count by at most one, so it does not affect
  whether the counts are unbounded.\<close>

lemma unbounded_counts_S:
  assumes f: "normalized(f)" and a: "a \<in> [\<omega>]\<^sup>\<omega>"
  shows "unbounded_counts(S(a),f) \<longleftrightarrow> unbounded_counts(a,f)"
proof
  assume u: "unbounded_counts(S(a),f)"
  show "unbounded_counts(a,f)" unfolding unbounded_counts_def
  proof
    fix r assume "r \<in> \<omega>"
    with u obtain j where j: "j \<in> \<omega>" and le: "r \<le> |S(a) \<inter> block(f,j)|"
      unfolding unbounded_counts_def by blast
    have "S(a) \<inter> block(f,j) \<subseteq> a \<inter> block(f,j)" using S_subset by blast
    then have "|S(a) \<inter> block(f,j)| \<le> |a \<inter> block(f,j)|" using finite_block [OF f j] by (rule card_mono)
    with le have "r \<le> |a \<inter> block(f,j)|" by (rule le_trans)
    then show "\<exists>j\<in>\<omega>. r \<le> |a \<inter> block(f,j)|" using j ..
  qed
next
  assume u: "unbounded_counts(a,f)"
  show "unbounded_counts(S(a),f)" unfolding unbounded_counts_def
  proof
    fix r assume r: "r \<in> \<omega>"
    from u nat_succI [OF r] obtain j where j: "j \<in> \<omega>" and le: "succ(r) \<le> |a \<inter> block(f,j)|"
      unfolding unbounded_counts_def by blast
    let ?C = "S(a) \<inter> block(f,j)"
    have fin: "Finite(?C)" using f j by (rule finite_block)
    have "a \<inter> block(f,j) \<subseteq> ?C \<union> {minimum(a)}" by (auto simp: S_def)
    then have "|a \<inter> block(f,j)| \<le> |?C \<union> {minimum(a)}|" using fin by (intro card_mono) simp_all
    also have "|?C \<union> {minimum(a)}| \<le> |?C| #+ |{minimum(a)}|" using fin by (intro card_Un_le) simp_all
    finally have "|a \<inter> block(f,j)| \<le> succ(|?C|)" using fin by simp
    with le have "succ(r) \<le> succ(|?C|)" by (rule le_trans)
    then have "r \<le> |?C|" by simp
    then show "\<exists>j\<in>\<omega>. r \<le> |S(a) \<inter> block(f,j)|" using j ..
  qed
qed

text \<open>The paper's least \<open>\<xi>\<close>: the first member of the family, in its well-order \<open>R\<close>, that gives
  unbounded counts for \<open>a\<close>. The same one is selected for \<open>S(a)\<close>, and so along the whole orbit.\<close>

definition select :: "[i,i,i] \<Rightarrow> i"
  where "select(F,R,a) \<equiv> THE h. first(h, {h \<in> F. unbounded_counts(a, norm(h))}, R)"

lemma select_props:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)" and a: "a \<in> [\<omega>]\<^sup>\<omega>"
  shows "select(F,R,a) \<in> F" "unbounded_counts(a, norm(select(F,R,a)))"
proof -
  let ?X = "{h \<in> F. unbounded_counts(a, norm(h))}"
  have "?X \<noteq> 0" using some_unbounded_counts [OF F a] by blast
  then have "select(F,R,a) \<in> ?X" unfolding select_def by (intro the_first_in [OF wo]) blast+
  then show "select(F,R,a) \<in> F" "unbounded_counts(a, norm(select(F,R,a)))" by simp_all
qed

lemma select_S:
  assumes F: "F \<subseteq> \<omega> \<rightarrow> \<omega>" and a: "a \<in> [\<omega>]\<^sup>\<omega>" shows "select(F,R,S(a)) = select(F,R,a)"
proof -
  have "{h \<in> F. unbounded_counts(S(a), norm(h))} = {h \<in> F. unbounded_counts(a, norm(h))}"
    using F by (intro Collect_cong refl unbounded_counts_S [OF norm_normalized a]) blast
  then show ?thesis by (simp add: select_def)
qed

lemma select_iter:
  assumes F: "F \<subseteq> \<omega> \<rightarrow> \<omega>" and a: "a \<in> [\<omega>]\<^sup>\<omega>" and p: "p \<in> \<omega>"
  shows "select(F,R,S^p (a)) = select(F,R,a)"
  using p by (induct p rule: nat_induct) (simp_all add: select_S [OF F iter_inf [OF _ a]])

section \<open>Lemma 3.1 for \<lambda> = \<omega>\<close>

text \<open>
  The function \<open>d\<close> satisfies \<open>d(S(a)) = d(a) - 1\<close> whenever \<open>d(a) > 0\<close>. For all \<open>a\<close>, \<open>r\<close> and \<open>k\<close> there
  is some \<open>j \<ge> k\<close> at which \<open>d\<close> starts to count down from \<open>r\<close> to \<open>0\<close> along the orbit of \<open>a\<close>:
  \<open>d(S^(j+i)(a)) = r - i\<close> for every \<open>i \<le> r\<close>. (\<open>#+\<close> and \<open>#-\<close> are addition and subtraction on \<open>\<omega>\<close>.)
\<close>

theorem Lemma_3_1:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)"
  shows "\<exists>d \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> \<omega>.
           (\<forall>a \<in> [\<omega>]\<^sup>\<omega>. 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1) \<and>
           (\<forall>a \<in> [\<omega>]\<^sup>\<omega>. \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i))"
proof -
  let ?f = "\<lambda>a. norm(select(F,R,a))"
  let ?d = "\<lambda>a\<in>[\<omega>]\<^sup>\<omega>. count_down(?f(a), a)"
  from F have Fw: "F \<subseteq> \<omega> \<rightarrow> \<omega>" by (simp add: unbounded_family_def)
  have f: "normalized(?f(a))" if "a \<in> [\<omega>]\<^sup>\<omega>" for a
    using Fw select_props(1) [OF wo F that] by (blast intro: norm_normalized)
  have d: "?d \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> \<omega>" by (rule lam_type) (simp add: count_down_def)
  have step: "?d`S(a) = ?d`a #- 1" if a: "a \<in> [\<omega>]\<^sup>\<omega>" and pos: "0 < ?d`a" for a
  proof -
    from pos a have "count_down(?f(a), a) \<noteq> 0" by auto
    then have "count_down(?f(a), S(a)) = count_down(?f(a), a) #- 1"
      by (rule count_down_S [OF f [OF a] a])
    then show ?thesis using a S_inf [OF a] by (simp add: select_S [OF Fw a])
  qed
  have down: "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> ?d`(S^(j #+ i) (a)) = r #- i)"
    if a: "a \<in> [\<omega>]\<^sup>\<omega>" and r: "r \<in> \<omega>" and k: "k \<in> \<omega>" for a r k
  proof -
    have "k #+ r \<in> \<omega>" by simp
    from count_down_large [OF f [OF a] a select_props(2) [OF wo F a] this]
    obtain p where p: "p \<in> \<omega>" and le: "k #+ r \<le> count_down(?f(a), S^p (a))" by blast
    let ?D = "?d`(S^p (a))"
    have D: "?D \<in> \<omega>" using d iter_inf [OF p a] by (rule apply_type)
    have big: "k #+ r \<le> ?D" using le iter_inf [OF p a] by (simp add: select_iter [OF Fw a p])
    have orbit: "i \<le> ?D \<longrightarrow> ?d`(S^(p #+ i) (a)) = ?D #- i" if "i \<in> \<omega>" for i
      using that
    proof (induct i rule: nat_induct)
      case 0 show ?case using p D by simp
    next
      case (succ i)
      show ?case
      proof
        assume "succ(i) \<le> ?D"
        then have iD: "i < ?D" by (rule succ_leE)
        then have now: "?d`(S^(p #+ i) (a)) = ?D #- i" using succ(2) by (blast intro: leI)
        moreover have "0 < ?D #- i" using iD succ(1) D by simp
        ultimately have "0 < ?d`(S^(p #+ i) (a))" by simp
        moreover have "S^(p #+ i) (a) \<in> [\<omega>]\<^sup>\<omega>" using a by (intro iter_inf) simp_all
        ultimately have "?d`S(S^(p #+ i) (a)) = ?d`(S^(p #+ i) (a)) #- 1" by (intro step)
        then show "?d`(S^(p #+ succ(i)) (a)) = ?D #- succ(i)"
          using now p succ(1) D by (simp add: diff_succ_eq_pred)
      qed
    qed
    let ?E = "?D #- r"
    have "r \<le> k #+ r" using r by (rule add_le_self2)
    then have rD: "r \<le> ?D" using big by (rule le_trans)
    have DE: "?E #+ r = ?D" using rD D by (rule add_diff_inverse2)
    have "r #+ k \<le> r #+ ?E" using big DE by (simp add: add_commute)
    then have "k \<le> ?E" using k by (rule add_le_elim1) simp
    also have "?E \<le> p #+ ?E" by (rule add_le_self2) simp
    finally have late: "k \<le> p #+ ?E" .
    have "\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> ?d`(S^((p #+ ?E) #+ i) (a)) = r #- i"
    proof (intro ballI impI)
      fix i assume i: "i \<in> \<omega>" and ir: "i \<le> r"
      have "?E #+ i \<le> ?E #+ r" using ir r by (intro add_le_mono) simp_all
      then have "?E #+ i \<le> ?D" unfolding DE .
      then have "?d`(S^(p #+ (?E #+ i)) (a)) = ?D #- (?E #+ i)" using orbit [of "?E #+ i"] by simp
      also have "\<dots> = (?E #+ r) #- (?E #+ i)" unfolding DE ..
      also have "\<dots> = r #- i" by (rule diff_cancel)
      finally show "?d`(S^((p #+ ?E) #+ i) (a)) = r #- i" by (simp only: add_assoc)
    qed
    with late show ?thesis by (intro bexI [of _ "p #+ ?E"] conjI) simp_all
  qed
  show ?thesis
  proof (rule bexI [OF _ d], intro conjI ballI impI)
    fix a assume "a \<in> [\<omega>]\<^sup>\<omega>" "0 < ?d`a" then show "?d`S(a) = ?d`a #- 1" by (rule step)
  next
    fix a r k assume "a \<in> [\<omega>]\<^sup>\<omega>" "r \<in> \<omega>" "k \<in> \<omega>"
    then show "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> ?d`(S^(j #+ i) (a)) = r #- i)" by (rule down)
  qed
qed

text \<open>In particular, the parity of \<open>d\<close> is a two-coloring of \<open>[\<omega>]\<^sup>\<omega>\<close> with no infinite homogeneous
  set.\<close>

theorem Lemma_3_1_coloring:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)"
  shows "\<not> (\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>)"
proof
  assume arrow: "\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>"
  from Lemma_3_1 [OF wo F] obtain d where d: "d \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> \<omega>"
    and down: "\<forall>a \<in> [\<omega>]\<^sup>\<omega>. \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    by (elim bexE conjE)
  let ?c = "\<lambda>a\<in>[\<omega>]\<^sup>\<omega>. d`a mod 2"
  have "?c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> 2"
  proof (rule lam_type)
    fix a
    have "d`a mod 2 < 2" by (rule mod_less_divisor) simp_all
    then show "d`a mod 2 \<in> 2" by (rule ltD)
  qed
  with arrow have "\<exists>H \<in> [\<omega>]\<^sup>\<omega>. \<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>\<omega>. ?c`a = i" unfolding omega_arrow_def ..
  then obtain H where H: "H \<in> [\<omega>]\<^sup>\<omega>" and "\<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>\<omega>. ?c`a = i" ..
  then obtain i where hom: "\<forall>a \<in> [H]\<^sup>\<omega>. ?c`a = i" by blast
  have in_H: "S^n (H) \<in> [H]\<^sup>\<omega>" and in_w: "S^n (H) \<in> [\<omega>]\<^sup>\<omega>" if n: "n \<in> \<omega>" for n
  proof -
    show w: "S^n (H) \<in> [\<omega>]\<^sup>\<omega>" using n H by (rule iter_inf)
    show "S^n (H) \<in> [H]\<^sup>\<omega>" using iter_subset [OF n, of H] infD(2) [OF w]
      by (simp add: infinite_subsets_def)
  qed
  from down H have "\<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (H)) = r #- i)" ..
  then have "\<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> 1 \<longrightarrow> d`(S^(j #+ i) (H)) = 1 #- i)" by (rule bspec) simp
  then have "\<exists>j\<in>\<omega>. 0 \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> 1 \<longrightarrow> d`(S^(j #+ i) (H)) = 1 #- i)" by (rule bspec) simp
  then obtain j where j: "j \<in> \<omega>" and v: "\<forall>i\<in>\<omega>. i \<le> 1 \<longrightarrow> d`(S^(j #+ i) (H)) = 1 #- i" by blast
  have "d`(S^(j #+ 0) (H)) = 1 #- 0" using v by (rule bspec [THEN mp]) simp_all
  then have one: "d`(S^j (H)) = 1" using j by simp
  have "d`(S^(j #+ 1) (H)) = 1 #- 1" using v by (rule bspec [THEN mp]) simp_all
  then have zero: "d`(S^(succ(j)) (H)) = 0" using j by simp
  have "?c`(S^j (H)) = i" using hom in_H [OF j] by (rule bspec)
  then have "i = 1" using one in_w [OF j] by simp
  moreover have "?c`(S^(succ(j)) (H)) = i" using hom in_H [OF nat_succI [OF j]] by (rule bspec)
  then have "i = 0" using zero in_w [OF nat_succI [OF j]] by simp
  ultimately show False by simp
qed

end
