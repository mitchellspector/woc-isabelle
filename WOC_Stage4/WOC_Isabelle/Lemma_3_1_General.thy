theory Lemma_3_1_General
  imports Lemma_5_5
begin

text \<open>
  Lemma 3.1 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433), for every ordinal. The paper's ordinal \<open>\<lambda>\<close> is called \<open>\<Lambda>\<close>
  here, because \<open>\<lambda>\<close> is a reserved symbol in Isabelle.

  The result is the theorem \<open>Lemma_3_1_general\<close> at the end of the file. Every step is proved, in ZF.
  Lemma_3_1.thy, which treats the case \<open>\<lambda> = \<omega>\<close>, and Lemma_5_5.thy have to be in the same folder. Only
  their definitions and basic facts are used here, not their main results.

  The proof is the paper's, in a slightly different form. The paper counts the points of \<open>a\<close> in each
  interval of a partition. Here \<open>a\<close> is replaced by the sequence \<open>x(0), x(1), \<dots>\<close>, where \<open>x(n)\<close> is the
  index \<open>i\<close> with \<open>b_i \<le> a(n) < b_(i+1)\<close>. Deleting the least point of \<open>a\<close> drops the first term of \<open>x\<close>. An
  interval that contains many points of \<open>a\<close> becomes a long run of terms of \<open>x\<close> that lie in one
  interval \<open>[f(j), f(j+1))\<close>.
\<close>

section \<open>Counting down along a sequence of natural numbers\<close>

text \<open>The nondecreasing unbounded sequences of natural numbers. The shift \<open>sh\<close> drops the first term.\<close>

definition slow :: i
  where "slow \<equiv> {x \<in> \<omega> \<rightarrow> \<omega>. (\<forall>n\<in>\<omega>. x`n \<le> x`succ(n)) \<and> (\<forall>i\<in>\<omega>. \<exists>n\<in>\<omega>. i \<le> x`n)}"

lemma slowD:
  assumes "x \<in> slow"
  shows "x \<in> \<omega> \<rightarrow> \<omega>" "n \<in> \<omega> \<Longrightarrow> x`n \<le> x`succ(n)" "i \<in> \<omega> \<Longrightarrow> \<exists>n\<in>\<omega>. i \<le> x`n"
  using assms by (simp_all add: slow_def)

lemma slow_val: "x \<in> slow \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> x`n \<in> \<omega>"
  by (rule apply_type [OF slowD(1)])

lemma slow_add: assumes x: "x \<in> slow" and m: "m \<in> \<omega>" and k: "k \<in> \<omega>" shows "x`m \<le> x`(m #+ k)"
  using k
proof (induct k rule: nat_induct)
  case 0 show ?case using slow_val [OF x m] m by simp
next
  case (succ k)
  have "x`(m #+ k) \<le> x`succ(m #+ k)" using x by (rule slowD(2)) simp
  with succ(2) have "x`m \<le> x`succ(m #+ k)" by (rule le_trans)
  then show ?case by simp
qed

lemma slow_mono: assumes x: "x \<in> slow" and mn: "m \<le> n" and n: "n \<in> \<omega>" shows "x`m \<le> x`n"
proof -
  have m: "m \<in> \<omega>" using mn n by (rule le_in_nat)
  have "x`m \<le> x`(m #+ (n #- m))" using x m by (rule slow_add) simp
  also have "m #+ (n #- m) = n" using mn n by (rule add_diff_inverse)
  finally show ?thesis .
qed

lemma sh_val [simp]: "n \<in> \<omega> \<Longrightarrow> sh(x)`n = x`succ(n)"
  by (simp add: sh_def)

lemma slow_sh: assumes x: "x \<in> slow" shows "sh(x) \<in> slow"
  unfolding slow_def
proof (intro CollectI conjI ballI)
  show "sh(x) \<in> \<omega> \<rightarrow> \<omega>" using slowD(1) [OF x] by (rule sh_type)
  show "sh(x)`n \<le> sh(x)`succ(n)" if "n \<in> \<omega>" for n using slowD(2) [OF x nat_succI [OF that]] that by simp
  fix i assume "i \<in> \<omega>"
  from slowD(3) [OF x this] obtain n where n: "n \<in> \<omega>" and "i \<le> x`n" ..
  from this(2) slowD(2) [OF x n] have "i \<le> x`succ(n)" by (rule le_trans)
  then show "\<exists>n\<in>\<omega>. i \<le> sh(x)`n" using n by (intro bexI [of _ n]) simp_all
qed

lemma slow_iter: "n \<in> \<omega> \<Longrightarrow> x \<in> slow \<Longrightarrow> sh^n (x) \<in> slow"
  by (induct n rule: nat_induct) (simp_all add: slow_sh)

lemma sh_iter_val: "n \<in> \<omega> \<Longrightarrow> i \<in> \<omega> \<Longrightarrow> (sh^n (x))`i = x`(n #+ i)"
  using sh_iter_apply [of n x] by simp

subsection \<open>Long runs\<close>

text \<open>For a partition of \<open>\<omega>\<close> into the intervals \<open>[f(j), f(j+1))\<close>: arbitrarily many successive terms
  of \<open>x\<close> lie in the same interval. For the sequence that belongs to an infinite set \<open>a\<close>, this says that
  the numbers \<open>|a \<inter> I_j|\<close> are unbounded.\<close>

definition long_runs :: "[i,i] \<Rightarrow> o"
  where "long_runs(f,x) \<equiv> \<forall>r\<in>\<omega>. \<exists>n\<in>\<omega>. \<exists>j\<in>\<omega>. f`j \<le> x`n \<and> x`(n #+ r) < f`succ(j)"

text \<open>The key step of Lemma 3.1. Suppose that for each partition in the family some \<open>M\<close> bounds the
  runs. Then \<open>f(n) \<le> x(M n)\<close> for all \<open>n\<close>, so \<open>f \<le>\<^sup>* g\<close> for \<open>g(n) = x(n\<^sup>2)\<close>. The same \<open>g\<close> works for the
  whole family, a contradiction.\<close>

lemma some_long_runs:
  assumes F: "unbounded_family(F)" and x: "x \<in> slow" shows "\<exists>h\<in>F. long_runs(norm(h), x)"
proof (rule ccontr)
  assume no: "\<not> (\<exists>h\<in>F. long_runs(norm(h), x))"
  let ?g = "\<lambda>n\<in>\<omega>. x`(n #* n)"
  have g: "?g \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) (simp add: slow_val [OF x])
  have "\<forall>h\<in>F. h \<le>\<^sup>* ?g"
  proof
    fix h assume h: "h \<in> F"
    with F have hw: "h \<in> \<omega> \<rightarrow> \<omega>" by (auto simp: unbounded_family_def)
    let ?f = "norm(h)"
    have f: "normalized(?f)" using hw by (rule norm_normalized)
    from no h have "\<not> long_runs(?f, x)" by blast
    then obtain M where M: "M \<in> \<omega>"
      and nb: "\<forall>n\<in>\<omega>. \<forall>j\<in>\<omega>. \<not> (?f`j \<le> x`n \<and> x`(n #+ M) < ?f`succ(j))"
      unfolding long_runs_def by blast
    have reach: "?f`n \<le> x`(M #* n)" if "n \<in> \<omega>" for n
      using that
    proof (induct n rule: nat_induct)
      case 0 show ?case using slow_val [OF x nat_0I] by (simp add: normD(2) [OF f] nat_0_le)
    next
      case (succ n)
      have "\<not> (?f`n \<le> x`(M #* n) \<and> x`(M #* n #+ M) < ?f`succ(n))"
        using bspec [OF bspec [OF nb, of "M #* n"] succ(1)] by simp
      then have "\<not> x`(M #* n #+ M) < ?f`succ(n)" using succ(2) by blast
      then have "?f`succ(n) \<le> x`(M #* n #+ M)"
        using norm_val [OF f nat_succI [OF succ(1)]] slow_val [OF x, of "M #* n #+ M"]
        by (simp add: not_lt_iff_le nat_into_Ord)
      then show ?case by (simp add: add_commute)
    qed
    have "?f \<le>\<^sup>* ?g" unfolding eventually_le_def
    proof (rule bexI [OF _ M], intro ballI impI)
      fix n assume n: "n \<in> \<omega>" and Mn: "M \<le> n"
      have "?f`n \<le> x`(M #* n)" using n by (rule reach)
      also have "x`(M #* n) \<le> x`(n #* n)" using x mult_le_mono1 [OF Mn n] by (rule slow_mono) simp
      finally show "?f`n \<le> ?g`n" using n by simp
    qed
    with le_norm [OF hw] show "h \<le>\<^sup>* ?g" by (rule eventually_le_trans)
  qed
  with g F show False unfolding unbounded_family_def by blast
qed

text \<open>Dropping the first term does not affect whether there are arbitrarily long runs.\<close>

lemma long_runs_sh: assumes x: "x \<in> slow" shows "long_runs(f, sh(x)) \<longleftrightarrow> long_runs(f,x)"
proof
  assume u: "long_runs(f, sh(x))"
  show "long_runs(f,x)" unfolding long_runs_def
  proof
    fix r assume r: "r \<in> \<omega>"
    with u obtain n j where n: "n \<in> \<omega>" and j: "j \<in> \<omega>"
      and le: "f`j \<le> sh(x)`n" and less: "sh(x)`(n #+ r) < f`succ(j)" unfolding long_runs_def by blast
    show "\<exists>n\<in>\<omega>. \<exists>j\<in>\<omega>. f`j \<le> x`n \<and> x`(n #+ r) < f`succ(j)"
      by (rule bexI [of _ "succ(n)"], rule bexI [of _ j]) (use n j le less in simp_all)
  qed
next
  assume u: "long_runs(f,x)"
  show "long_runs(f, sh(x))" unfolding long_runs_def
  proof
    fix r assume r: "r \<in> \<omega>"
    from bspec [OF u [unfolded long_runs_def] nat_succI [OF r]] obtain n j where n: "n \<in> \<omega>" and j: "j \<in> \<omega>"
      and le: "f`j \<le> x`n" and less: "x`(n #+ succ(r)) < f`succ(j)" by blast
    have "f`j \<le> x`succ(n)" using le slowD(2) [OF x n] by (rule le_trans)
    then show "\<exists>n\<in>\<omega>. \<exists>j\<in>\<omega>. f`j \<le> sh(x)`n \<and> sh(x)`(n #+ r) < f`succ(j)"
      by (intro bexI [of _ n] bexI [of _ j]) (use n j less in simp_all)
  qed
qed

subsection \<open>Selecting the partition\<close>

text \<open>The paper's least \<open>\<xi>\<close>: the first member of the family, in its well-order \<open>R\<close>, for which \<open>x\<close> has
  arbitrarily long runs. The same one is selected for \<open>sh(x)\<close>, and so for every \<open>sh^n (x)\<close>.\<close>

definition choose_f :: "[i,i,i] \<Rightarrow> i"
  where "choose_f(F,R,x) \<equiv> norm(THE h. first(h, {h \<in> F. long_runs(norm(h), x)}, R))"

lemma choose_f_props:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)" and x: "x \<in> slow"
  shows "normalized(choose_f(F,R,x))" "long_runs(choose_f(F,R,x), x)"
proof -
  let ?X = "{h \<in> F. long_runs(norm(h), x)}"
  have "?X \<noteq> 0" using some_long_runs [OF F x] by blast
  then have m: "(THE h. first(h, ?X, R)) \<in> ?X" by (intro the_first_in [OF wo]) blast+
  then show "long_runs(choose_f(F,R,x), x)" unfolding choose_f_def by simp
  from m F have "(THE h. first(h, ?X, R)) \<in> \<omega> \<rightarrow> \<omega>" unfolding unbounded_family_def by blast
  then show "normalized(choose_f(F,R,x))" unfolding choose_f_def by (rule norm_normalized)
qed

lemma choose_f_sh: "x \<in> slow \<Longrightarrow> choose_f(F,R,sh(x)) = choose_f(F,R,x)"
  unfolding choose_f_def by (simp add: long_runs_sh)

lemma choose_f_iter: "n \<in> \<omega> \<Longrightarrow> x \<in> slow \<Longrightarrow> choose_f(F,R,sh^n (x)) = choose_f(F,R,x)"
  by (induct n rule: nat_induct) (simp_all add: choose_f_sh slow_iter)

subsection \<open>The countdown\<close>

lemma lt_imp_not_le: "i < j \<Longrightarrow> \<not> j \<le> i"
  by (blast dest: le_imp_not_lt)

text \<open>The index of the interval \<open>[f(j), f(j+1))\<close> that contains \<open>m\<close>\<close>

definition block_index :: "[i,i] \<Rightarrow> i"
  where "block_index(f,m) \<equiv> \<mu> j. m < f`succ(j)"

lemma block_index_eq:
  assumes f: "normalized(f)" and j: "j \<in> \<omega>" and lo: "f`j \<le> m" and hi: "m < f`succ(j)"
  shows "block_index(f,m) = j"
  unfolding block_index_def
proof (rule Least_equality)
  show "m < f`succ(j)" by (rule hi)
  show "Ord(j)" using j by (rule nat_into_Ord)
  fix i assume i: "i < j"
  have "f`succ(i) \<le> f`j" using f succ_leI [OF i] j by (rule norm_le)
  also note lo
  finally have "f`succ(i) \<le> m" .
  then show "\<not> m < f`succ(i)" by (rule le_imp_not_lt)
qed

lemma block_index_props:
  assumes f: "normalized(f)" and m: "m \<in> \<omega>"
  shows "block_index(f,m) \<in> \<omega>" "f`block_index(f,m) \<le> m" "m < f`succ(block_index(f,m))"
proof -
  from in_some_block [OF f m] obtain j where j: "j \<in> \<omega>" and "m \<in> block(f,j)" ..
  then have lo: "f`j \<le> m" and hi: "m < f`succ(j)" by (simp_all add: block_def)
  have "block_index(f,m) = j" using f j lo hi by (rule block_index_eq)
  then show "block_index(f,m) \<in> \<omega>" "f`block_index(f,m) \<le> m" "m < f`succ(block_index(f,m))"
    using j lo hi by simp_all
qed

text \<open>\<open>d(x)\<close>: how many more terms, after the first, lie in the same interval as the first one. In the
  paper this is the number of points of \<open>a\<close> in the first interval that meets \<open>a\<close>, minus one.\<close>

definition steps_left :: "[i,i] \<Rightarrow> i"
  where "steps_left(f,x) \<equiv> \<mu> n. f`succ(block_index(f, x`0)) \<le> x`succ(n)"

lemma steps_left_props:
  assumes f: "normalized(f)" and x: "x \<in> slow"
  shows "steps_left(f,x) \<in> \<omega>" "f`succ(block_index(f, x`0)) \<le> x`succ(steps_left(f,x))"
    "n < steps_left(f,x) \<Longrightarrow> x`succ(n) < f`succ(block_index(f, x`0))"
proof -
  let ?e = "f`succ(block_index(f, x`0))"
  have x0: "x`0 \<in> \<omega>" using x nat_0I by (rule slow_val)
  have e: "?e \<in> \<omega>" using f nat_succI [OF block_index_props(1) [OF f x0]] by (rule norm_val)
  from slowD(3) [OF x e] obtain n where n: "n \<in> \<omega>" and "?e \<le> x`n" ..
  from this(2) slowD(2) [OF x n] have le: "?e \<le> x`succ(n)" by (rule le_trans)
  have "steps_left(f,x) \<le> n" unfolding steps_left_def
    using le nat_into_Ord [OF n] by (rule Least_le [where P = "\<lambda>n. ?e \<le> x`succ(n)"])
  then show w: "steps_left(f,x) \<in> \<omega>" using n by (rule le_in_nat)
  show "?e \<le> x`succ(steps_left(f,x))" unfolding steps_left_def
    using le nat_into_Ord [OF n] by (rule LeastI [where P = "\<lambda>n. ?e \<le> x`succ(n)"])
  show "x`succ(n) < ?e" if n: "n < steps_left(f,x)" for n
  proof -
    have nw: "n \<in> \<omega>" using n w by (rule lt_nat_in_nat)
    have "\<not> ?e \<le> x`succ(n)"
    proof
      assume "?e \<le> x`succ(n)"
      then show False using n unfolding steps_left_def
        by (rule less_LeastE [where P = "\<lambda>n. ?e \<le> x`succ(n)"])
    qed
    then show ?thesis using e slow_val [OF x nat_succI [OF nw]] by (simp add: not_le_iff_lt nat_into_Ord)
  qed
qed

lemma steps_left_sh:
  assumes f: "normalized(f)" and x: "x \<in> slow" and pos: "0 < steps_left(f,x)"
  shows "steps_left(f, sh(x)) = steps_left(f,x) #- 1"
proof -
  let ?j = "block_index(f, x`0)"
  have x0: "x`0 \<in> \<omega>" using x nat_0I by (rule slow_val)
  note j = block_index_props [OF f x0]
  note d = steps_left_props [OF f x]
  from pos d(1) obtain m where m: "m \<in> \<omega>" and dm: "steps_left(f,x) = succ(m)" by (auto elim: natE)
  have "f`?j \<le> x`1" using j(2) slowD(2) [OF x nat_0I] by (rule le_trans)
  moreover have "x`1 < f`succ(?j)" using pos by (rule d(3))
  ultimately have same: "block_index(f, x`1) = ?j" by (rule block_index_eq [OF f j(1)])
  have "steps_left(f, sh(x)) = m" unfolding steps_left_def [of f "sh(x)"]
  proof (rule Least_equality)
    show "f`succ(block_index(f, sh(x)`0)) \<le> sh(x)`succ(m)" using d(2) m by (simp add: same dm)
    show "Ord(m)" using m by (rule nat_into_Ord)
    fix n assume n: "n < m"
    then have nw: "n \<in> \<omega>" using m by (rule lt_nat_in_nat)
    have "succ(n) < steps_left(f,x)" unfolding dm using n by simp
    then have "x`succ(succ(n)) < f`succ(?j)" by (rule d(3))
    then show "\<not> f`succ(block_index(f, sh(x)`0)) \<le> sh(x)`succ(n)" using nw by (simp add: same lt_imp_not_le)
  qed
  then show ?thesis using m by (simp add: dm)
qed

text \<open>If \<open>x\<close> has arbitrarily long runs, \<open>d\<close> takes arbitrarily large values along \<open>sh^p (x)\<close>: start at a
  run of length \<open>r + 1\<close>.\<close>

lemma steps_left_large:
  assumes f: "normalized(f)" and x: "x \<in> slow" and u: "long_runs(f,x)" and r: "r \<in> \<omega>"
  shows "\<exists>p\<in>\<omega>. r \<le> steps_left(f, sh^p (x))"
proof -
  from bspec [OF u [unfolded long_runs_def] r] obtain p j where p: "p \<in> \<omega>" and j: "j \<in> \<omega>"
    and lo: "f`j \<le> x`p" and hi: "x`(p #+ r) < f`succ(j)" by blast
  let ?y = "sh^p (x)"
  have y: "?y \<in> slow" using p x by (rule slow_iter)
  have val: "?y`i = x`(p #+ i)" if "i \<in> \<omega>" for i using p that by (rule sh_iter_val)
  have "x`p \<le> x`(p #+ r)" using x p r by (rule slow_add)
  then have "x`p < f`succ(j)" using hi by (rule lt_trans1)
  then have ind: "block_index(f, ?y`0) = j" using val [OF nat_0I] p lo
    by (simp add: block_index_eq [OF f j])
  note d = steps_left_props [OF f y]
  have "\<not> steps_left(f,?y) < r"
  proof
    assume "steps_left(f,?y) < r"
    then have "succ(steps_left(f,?y)) \<le> r" by (rule succ_leI)
    then have le: "p #+ succ(steps_left(f,?y)) \<le> p #+ r" using p r by (intro add_le_mono) simp_all
    have "x`(p #+ succ(steps_left(f,?y))) \<le> x`(p #+ r)" using x le by (rule slow_mono) simp
    also note hi
    finally have "?y`succ(steps_left(f,?y)) < f`succ(j)" using val [OF nat_succI [OF d(1)]] by simp
    moreover have "f`succ(j) \<le> ?y`succ(steps_left(f,?y))" using d(2) unfolding ind .
    ultimately show False by (blast dest: le_imp_not_lt)
  qed
  then have "r \<le> steps_left(f,?y)" using d(1) r by (simp add: not_lt_iff_le nat_into_Ord)
  then show ?thesis using p ..
qed

text \<open>If \<open>d\<close> goes down by one at each step at which it is positive, and takes arbitrarily large
  values along the orbit of \<open>x\<close>, then it counts down from every \<open>r\<close> to \<open>0\<close> infinitely often.\<close>

lemma countdown:
  assumes T: "\<And>y. y \<in> \<Omega> \<Longrightarrow> T(y) \<in> \<Omega>"
    and d: "\<And>y. y \<in> \<Omega> \<Longrightarrow> d(y) \<in> \<omega>"
    and step: "\<And>y. y \<in> \<Omega> \<Longrightarrow> 0 < d(y) \<Longrightarrow> d(T(y)) = d(y) #- 1"
    and large: "\<And>r. r \<in> \<omega> \<Longrightarrow> \<exists>p\<in>\<omega>. r \<le> d(T^p (x))"
    and x: "x \<in> \<Omega>" and r: "r \<in> \<omega>" and k: "k \<in> \<omega>"
  shows "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d(T^(j #+ i) (x)) = r #- i)"
proof -
  have iter: "T^n (x) \<in> \<Omega>" if "n \<in> \<omega>" for n
    using that by (induct n rule: nat_induct) (simp_all add: x T)
  have "k #+ r \<in> \<omega>" by simp
  from large [OF this] obtain p where p: "p \<in> \<omega>" and big: "k #+ r \<le> d(T^p (x))" ..
  let ?D = "d(T^p (x))"
  have D: "?D \<in> \<omega>" using iter [OF p] by (rule d)
  have orbit: "i \<le> ?D \<longrightarrow> d(T^(p #+ i) (x)) = ?D #- i" if "i \<in> \<omega>" for i
    using that
  proof (induct i rule: nat_induct)
    case 0 show ?case using p D by simp
  next
    case (succ i)
    show ?case
    proof
      assume "succ(i) \<le> ?D"
      then have iD: "i < ?D" by (rule succ_leE)
      then have now: "d(T^(p #+ i) (x)) = ?D #- i" using succ(2) by (blast intro: leI)
      moreover have "0 < ?D #- i" using iD succ(1) D by simp
      ultimately have "0 < d(T^(p #+ i) (x))" by simp
      moreover have "T^(p #+ i) (x) \<in> \<Omega>" by (rule iter) simp
      ultimately have "d(T(T^(p #+ i) (x))) = d(T^(p #+ i) (x)) #- 1" by (intro step)
      then show "d(T^(p #+ succ(i)) (x)) = ?D #- succ(i)"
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
  have "\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d(T^((p #+ ?E) #+ i) (x)) = r #- i"
  proof (intro ballI impI)
    fix i assume i: "i \<in> \<omega>" and ir: "i \<le> r"
    have "?E #+ i \<le> ?E #+ r" using ir r by (intro add_le_mono) simp_all
    then have "?E #+ i \<le> ?D" unfolding DE .
    then have "d(T^(p #+ (?E #+ i)) (x)) = ?D #- (?E #+ i)" using orbit [of "?E #+ i"] by simp
    also have "\<dots> = (?E #+ r) #- (?E #+ i)" unfolding DE ..
    also have "\<dots> = r #- i" by (rule diff_cancel)
    finally show "d(T^((p #+ ?E) #+ i) (x)) = r #- i" by (simp only: add_assoc)
  qed
  with late show ?thesis by (intro bexI [of _ "p #+ ?E"] conjI) simp_all
qed

text \<open>The result for sequences\<close>

definition down :: "[i,i,i] \<Rightarrow> i"
  where "down(F,R,x) \<equiv> steps_left(choose_f(F,R,x), x)"

lemma down_type:
  "well_ord(F,R) \<Longrightarrow> unbounded_family(F) \<Longrightarrow> x \<in> slow \<Longrightarrow> down(F,R,x) \<in> \<omega>"
  unfolding down_def by (rule steps_left_props(1) [OF choose_f_props(1)])

lemma down_sh:
  "well_ord(F,R) \<Longrightarrow> unbounded_family(F) \<Longrightarrow> x \<in> slow \<Longrightarrow> 0 < down(F,R,x) \<Longrightarrow>
    down(F,R,sh(x)) = down(F,R,x) #- 1"
  unfolding down_def by (simp add: choose_f_sh steps_left_sh choose_f_props)

lemma down_large:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)" and x: "x \<in> slow" and r: "r \<in> \<omega>"
  shows "\<exists>p\<in>\<omega>. r \<le> down(F,R,sh^p (x))"
proof -
  from steps_left_large [OF choose_f_props(1) [OF wo F x] x choose_f_props(2) [OF wo F x] r]
  obtain p where p: "p \<in> \<omega>" and "r \<le> steps_left(choose_f(F,R,x), sh^p (x))" ..
  then have "r \<le> down(F,R,sh^p (x))" unfolding down_def by (simp add: choose_f_iter x)
  then show ?thesis using p ..
qed

section \<open>Infinite sets of ordinals\<close>

text \<open>
  \<open>infinite_subsets(\<Lambda>)\<close> is the set of all infinite subsets of \<open>\<Lambda>\<close>, of any order type. \<open>S(a)\<close> is \<open>a\<close>
  without its least member. Both are defined in Lemma_3_1.thy. The notation used there for the
  infinite subsets of \<open>\<omega>\<close> is dropped here, because the paper writes \<open>[\<Lambda>]\<^sup>\<omega>\<close> for the subsets of \<open>\<Lambda>\<close> of
  order type \<open>\<omega>\<close>.
\<close>

no_notation infinite_subsets  (\<open>[_]\<^sup>\<omega>\<close>)

text \<open>The first \<open>\<omega>\<close> members of \<open>a\<close> are those with only finitely many members of \<open>a\<close> below them.
  (An ordinal \<open>x\<close> is the set of smaller ordinals, so \<open>a \<inter> x\<close> is the set of members of \<open>a\<close> below \<open>x\<close>.)\<close>

definition first_members :: "i \<Rightarrow> i"
  where "first_members(a) \<equiv> {x \<in> a. Finite(a \<inter> x)}"

text \<open>\<open>h\<close> is a strictly increasing sequence of length \<open>\<omega>\<close> that is cofinal in \<open>\<zeta>\<close>; \<open>\<zeta>\<close> has cofinality
  \<open>\<omega>\<close>.\<close>

definition cofinal_seq :: "[i,i] \<Rightarrow> o"
  where "cofinal_seq(h,\<zeta>) \<equiv> h \<in> \<omega> \<rightarrow> \<zeta> \<and> (\<forall>m\<in>\<omega>. \<forall>n\<in>\<omega>. m < n \<longrightarrow> h`m < h`n) \<and> (\<forall>x\<in>\<zeta>. \<exists>n\<in>\<omega>. x \<le> h`n)"

definition cofinality_omega :: "i \<Rightarrow> o"
  where "cofinality_omega(\<zeta>) \<equiv> \<exists>h. cofinal_seq(h,\<zeta>)"

subsection \<open>The first members in increasing order\<close>

text \<open>The paper's \<open>a(n)\<close>, the \<open>n\<close>th member of \<open>a\<close>, and \<open>\<zeta>\<close>, the supremum of the \<open>a(n)\<close>\<close>

definition elt :: "[i,i] \<Rightarrow> i"
  where "elt(a,n) \<equiv> minimum(S^n (a))"

definition sup_elts :: "i \<Rightarrow> i"
  where "sup_elts(a) \<equiv> \<Union>n\<in>\<omega>. elt(a,n)"

locale ordinal_sets =
  fixes \<Lambda> :: i
  assumes \<Lambda>: "Ord(\<Lambda>)"
begin

lemma infD': assumes "a \<in> infinite_subsets(\<Lambda>)" shows "a \<subseteq> \<Lambda>" "\<not> Finite(a)"
  using assms by (simp_all add: infinite_subsets_def)

lemma member_Ord: "a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> x \<in> a \<Longrightarrow> Ord(x)"
  using infD'(1) Ord_in_Ord [OF \<Lambda>] by blast

lemma min_in: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "minimum(a) \<in> a"
proof -
  have "a \<noteq> 0" using infD'(2) [OF a] by auto
  then obtain x where x: "x \<in> a" by blast
  show ?thesis unfolding minimum_def
    using x member_Ord [OF a x] by (rule LeastI [where P = "\<lambda>x. x \<in> a"])
qed

lemma min_le: "a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> x \<in> a \<Longrightarrow> minimum(a) \<le> x"
  unfolding minimum_def by (rule Least_le [where P = "\<lambda>x. x \<in> a"]) (simp_all add: member_Ord)

lemma S_in: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "S(a) \<in> infinite_subsets(\<Lambda>)"
proof -
  have "\<not> Finite(S(a))"
  proof
    assume "Finite(S(a))"
    then have "Finite(a)" unfolding S_def by (rule Diff_sing_Finite)
    with infD'(2) [OF a] show False ..
  qed
  then show ?thesis using infD'(1) [OF a] S_subset [of a] by (auto simp: infinite_subsets_def)
qed

lemma iter_in: "n \<in> \<omega> \<Longrightarrow> a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> S^n (a) \<in> infinite_subsets(\<Lambda>)"
  by (induct n rule: nat_induct) (simp_all add: S_in)

lemma elt_in: assumes a: "a \<in> infinite_subsets(\<Lambda>)" and n: "n \<in> \<omega>" shows "elt(a,n) \<in> S^n (a)" "elt(a,n) \<in> a"
proof -
  show "elt(a,n) \<in> S^n (a)" unfolding elt_def using iter_in [OF n a] by (rule min_in)
  then show "elt(a,n) \<in> a" using iter_subset [OF n, of a] by blast
qed

lemma elt_Ord: "a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> Ord(elt(a,n))"
  using member_Ord elt_in(2) by blast

lemma elt_less: assumes a: "a \<in> infinite_subsets(\<Lambda>)" and n: "n \<in> \<omega>" shows "elt(a,n) < elt(a,succ(n))"
proof -
  let ?x = "elt(a,succ(n))"
  have "?x \<in> S(S^n (a))" using elt_in(1) [OF a nat_succI [OF n]] n by simp
  then have x: "?x \<in> S^n (a)" and ne: "?x \<noteq> elt(a,n)" by (auto simp: S_def elt_def)
  have "elt(a,n) \<le> ?x" unfolding elt_def [of a n] using iter_in [OF n a] x by (rule min_le)
  then show ?thesis
  proof (rule leE)
    assume "elt(a,n) = ?x" with ne show ?thesis by simp
  qed
qed

lemma elt_S: "n \<in> \<omega> \<Longrightarrow> elt(S(a),n) = elt(a,succ(n))"
  by (simp add: elt_def iterates_commute)

lemma sup_props:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)"
  shows "Ord(sup_elts(a))" "n \<in> \<omega> \<Longrightarrow> elt(a,n) \<in> sup_elts(a)" "sup_elts(a) \<le> \<Lambda>"
proof -
  show o: "Ord(sup_elts(a))" unfolding sup_elts_def using elt_Ord [OF a] by (rule Ord_UN)
  show "elt(a,n) \<in> sup_elts(a)" if n: "n \<in> \<omega>" for n
    unfolding sup_elts_def using ltD [OF elt_less [OF a n]] nat_succI [OF n] by blast
  have "sup_elts(a) \<subseteq> \<Lambda>" unfolding sup_elts_def
  proof (rule UN_least)
    fix n assume "n \<in> \<omega>"
    then have "elt(a,n) \<in> \<Lambda>" using elt_in(2) [OF a] infD'(1) [OF a] by blast
    then show "elt(a,n) \<subseteq> \<Lambda>" by (rule OrdmemD [OF _ \<Lambda>])
  qed
  then show "sup_elts(a) \<le> \<Lambda>" using \<Lambda> o by (rule subset_imp_le)
qed

lemma sup_S: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "sup_elts(S(a)) = sup_elts(a)"
proof
  show "sup_elts(S(a)) \<subseteq> sup_elts(a)" unfolding sup_elts_def by (auto simp: elt_S)
  show "sup_elts(a) \<subseteq> sup_elts(S(a))" unfolding sup_elts_def
  proof (rule UN_least)
    fix n assume n: "n \<in> \<omega>"
    have "elt(a,n) \<subseteq> elt(S(a),n)" unfolding elt_S [OF n] using elt_less [OF a n]
      by (intro le_imp_subset leI)
    then show "elt(a,n) \<subseteq> (\<Union>n\<in>\<omega>. elt(S(a),n))" using n by blast
  qed
qed

lemma elt_mono: assumes a: "a \<in> infinite_subsets(\<Lambda>)" and mn: "m < n" and n: "n \<in> \<omega>"
  shows "elt(a,m) < elt(a,n)"
  using n mn
proof (induct n rule: nat_induct)
  case 0 then show ?case by simp
next
  case (succ n)
  from succ(3) have "m \<le> n" by simp
  then show ?case
  proof (rule leE)
    assume "m < n"
    then have "elt(a,m) < elt(a,n)" by (rule succ(2))
    then show ?thesis using elt_less [OF a succ(1)] by (rule lt_trans)
  next
    assume "m = n" then show ?thesis using elt_less [OF a succ(1)] by simp
  qed
qed

lemma sup_cofinality: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "cofinality_omega(sup_elts(a))"
proof -
  let ?h = "\<lambda>n\<in>\<omega>. elt(a,n)"
  have "cofinal_seq(?h, sup_elts(a))" unfolding cofinal_seq_def
  proof (intro conjI ballI impI)
    show "?h \<in> \<omega> \<rightarrow> sup_elts(a)" using sup_props(2) [OF a] by (rule lam_type)
    show "?h`m < ?h`n" if "m \<in> \<omega>" "n \<in> \<omega>" "m < n" for m n using elt_mono [OF a that(3,2)] that by simp
    fix x assume "x \<in> sup_elts(a)"
    then obtain n where n: "n \<in> \<omega>" and x: "x \<in> elt(a,n)" unfolding sup_elts_def by blast
    then have "x < elt(a,n)" using elt_Ord [OF a n] by (blast intro: ltI)
    then show "\<exists>n\<in>\<omega>. x \<le> ?h`n" using n by (intro bexI [of _ n]) (simp_all add: leI)
  qed
  then show ?thesis unfolding cofinality_omega_def ..
qed

text \<open>The \<open>n\<close>th member of \<open>a\<close> depends only on the first \<open>\<omega>\<close> members.\<close>

lemma elt_first_members:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and n: "n \<in> \<omega>" shows "elt(first_members(a), n) = elt(a,n)"
proof -
  let ?A = "first_members(a)"
  have rest: "Finite(a - (S^k (a)))" if "k \<in> \<omega>" for k
    using that
  proof (induct k rule: nat_induct)
    case 0 show ?case by (simp add: Diff_cancel)
  next
    case (succ k)
    have "a - (S^(succ(k)) (a)) \<subseteq> cons(minimum(S^k (a)), a - (S^k (a)))" using succ(1) by (auto simp: S_def)
    then show ?case using succ(2) by (blast intro: subset_Finite Finite_cons)
  qed
  have early: "elt(a,k) \<in> ?A" if k: "k \<in> \<omega>" for k
  proof -
    have "a \<inter> elt(a,k) \<subseteq> a - (S^k (a))"
    proof
      fix x assume x: "x \<in> a \<inter> elt(a,k)"
      then have "x < elt(a,k)" using elt_Ord [OF a k] by (blast intro: ltI)
      moreover have "elt(a,k) \<le> x" if "x \<in> S^k (a)"
        unfolding elt_def using iter_in [OF k a] that by (rule min_le)
      ultimately show "x \<in> a - (S^k (a))" using x by (blast dest: le_imp_not_lt)
    qed
    then have "Finite(a \<inter> elt(a,k))" using rest [OF k] by (rule subset_Finite)
    then show ?thesis unfolding first_members_def using elt_in(2) [OF a k] by blast
  qed
  have min: "minimum((S^k (a)) \<inter> ?A) = elt(a,k)" if k: "k \<in> \<omega>" for k
    unfolding minimum_def
  proof (rule Least_equality)
    show "elt(a,k) \<in> (S^k (a)) \<inter> ?A" using elt_in(1) [OF a k] early [OF k] ..
    show "Ord(elt(a,k))" using a k by (rule elt_Ord)
    fix x assume x: "x < elt(a,k)"
    show "x \<notin> (S^k (a)) \<inter> ?A"
    proof
      assume "x \<in> (S^k (a)) \<inter> ?A"
      then have "x \<in> S^k (a)" ..
      with iter_in [OF k a] have "elt(a,k) \<le> x" unfolding elt_def by (rule min_le)
      with x show False by (blast dest: le_imp_not_lt)
    qed
  qed
  have "S^k (?A) = (S^k (a)) \<inter> ?A" if "k \<in> \<omega>" for k
    using that
  proof (induct k rule: nat_induct)
    case 0 show ?case by (auto simp: first_members_def)
  next
    case (succ k)
    have "S(S^k (?A)) = (S^k (?A)) - {elt(a,k)}" unfolding S_def succ(2) min [OF succ(1)] ..
    also have "\<dots> = S(S^k (a)) \<inter> ?A" unfolding succ(2) by (auto simp: S_def elt_def)
    finally show ?case using succ(1) by simp
  qed
  from this [OF n] min [OF n] show ?thesis unfolding elt_def [of ?A n] by simp
qed

end

section \<open>Lemma 3.1\<close>

subsection \<open>The sequence of indices\<close>

text \<open>The index \<open>i\<close> for which \<open>h(i) \<le> x < h(i+1)\<close>. (It is 0 if \<open>x < h(0)\<close>.)\<close>

definition index :: "[i,i] \<Rightarrow> i"
  where "index(h,x) \<equiv> \<mu> i. x < h`succ(i)"

locale cofinal_sequences = ordinal_sets +
  fixes b :: i
  assumes b: "\<zeta> \<le> \<Lambda> \<Longrightarrow> cofinality_omega(\<zeta>) \<Longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)"
begin

text \<open>The indices of \<open>a(0), a(1), \<dots>\<close> with respect to the sequence given for \<open>\<zeta> = sup a(n)\<close>\<close>

definition indices :: "i \<Rightarrow> i"
  where "indices(a) \<equiv> \<lambda>n\<in>\<omega>. index(b`sup_elts(a), elt(a,n))"

lemma seq: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "cofinal_seq(b`sup_elts(a), sup_elts(a))"
  using sup_props(3) [OF a] sup_cofinality [OF a] by (rule b)

lemma index_props:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and x: "x \<in> sup_elts(a)"
  shows "index(b`sup_elts(a), x) \<in> \<omega>" "x < b`sup_elts(a)`succ(index(b`sup_elts(a), x))"
proof -
  let ?h = "b`sup_elts(a)"
  from seq [OF a] x obtain n where n: "n \<in> \<omega>" and "x \<le> ?h`n" unfolding cofinal_seq_def by blast
  moreover have "?h`n < ?h`succ(n)" using seq [OF a] n unfolding cofinal_seq_def by simp
  ultimately have less: "x < ?h`succ(n)" by (blast intro: lt_trans1)
  have "index(?h,x) \<le> n" unfolding index_def
    using less nat_into_Ord [OF n] by (rule Least_le [where P = "\<lambda>i. x < ?h`succ(i)"])
  then show "index(?h,x) \<in> \<omega>" using n by (rule le_in_nat)
  show "x < ?h`succ(index(?h,x))" unfolding index_def
    using less nat_into_Ord [OF n] by (rule LeastI [where P = "\<lambda>i. x < ?h`succ(i)"])
qed

lemma indices_slow: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "indices(a) \<in> slow"
proof -
  let ?\<zeta> = "sup_elts(a)"
  let ?h = "b`?\<zeta>"
  have h: "?h \<in> \<omega> \<rightarrow> ?\<zeta>" and h_less: "\<And>m n. m \<in> \<omega> \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> m < n \<Longrightarrow> ?h`m < ?h`n"
    using seq [OF a] unfolding cofinal_seq_def by blast+
  note el = sup_props(2) [OF a]
  show ?thesis unfolding slow_def
  proof (intro CollectI conjI ballI)
    show "indices(a) \<in> \<omega> \<rightarrow> \<omega>" unfolding indices_def
      by (rule lam_type) (rule index_props(1) [OF a el])
    fix n assume n: "n \<in> \<omega>"
    have "elt(a,n) < ?h`succ(index(?h, elt(a,succ(n))))"
      using elt_less [OF a n] index_props(2) [OF a el [OF nat_succI [OF n]]] by (rule lt_trans)
    then have "index(?h, elt(a,n)) \<le> index(?h, elt(a,succ(n)))" unfolding index_def [of ?h "elt(a,n)"]
      by (rule Least_le [where P = "\<lambda>i. elt(a,n) < ?h`succ(i)"])
        (rule nat_into_Ord [OF index_props(1) [OF a el [OF nat_succI [OF n]]]])
    then show "indices(a)`n \<le> indices(a)`succ(n)" using n by (simp add: indices_def)
  next
    fix i assume i: "i \<in> \<omega>"
    have "?h`i \<in> ?\<zeta>" using h i by (rule apply_type)
    then obtain n where n: "n \<in> \<omega>" and "?h`i \<in> elt(a,n)" unfolding sup_elts_def by blast
    then have hi: "?h`i < elt(a,n)" using elt_Ord [OF a n] by (blast intro: ltI)
    let ?m = "index(?h, elt(a,n))"
    note m = index_props [OF a el [OF n]]
    have "\<not> ?m < i"
    proof
      assume "?m < i"
      then have "succ(?m) \<le> i" by (rule succ_leI)
      then have "?h`succ(?m) \<le> ?h`i"
      proof (rule leE)
        assume "succ(?m) < i"
        then show ?thesis using h_less [OF nat_succI [OF m(1)] i] by (blast intro: leI)
      next
        assume "succ(?m) = i"
        moreover have "Ord(?h`i)" using hi by (rule lt_Ord)
        ultimately show ?thesis by simp
      qed
      with m(2) have "elt(a,n) < ?h`i" by (rule lt_trans2)
      with hi show False by (blast elim: lt_asym)
    qed
    then have "i \<le> ?m" using m(1) i by (simp add: not_lt_iff_le nat_into_Ord)
    then show "\<exists>n\<in>\<omega>. i \<le> indices(a)`n" using n by (intro bexI [of _ n]) (simp_all add: indices_def)
  qed
qed

lemma indices_S: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "indices(S(a)) = sh(indices(a))"
  unfolding indices_def sh_def sup_S [OF a] by (rule lam_cong) (simp_all add: elt_S)

lemma indices_iter: "n \<in> \<omega> \<Longrightarrow> a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> indices(S^n (a)) = sh^n (indices(a))"
  by (induct n rule: nat_induct) (simp_all add: indices_S iter_in)

lemma indices_first_members:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and c: "c \<in> infinite_subsets(\<Lambda>)"
    and same: "first_members(a) = first_members(c)"
  shows "indices(a) = indices(c)"
proof -
  have e: "elt(a,n) = elt(c,n)" if "n \<in> \<omega>" for n
    using elt_first_members [OF a that] elt_first_members [OF c that] same by simp
  then have "sup_elts(a) = sup_elts(c)" by (simp add: sup_elts_def)
  with e show ?thesis by (simp add: indices_def)
qed

end

subsection \<open>The result\<close>

text \<open>
  Lemma 3.1. Let \<open>\<Lambda>\<close> be an ordinal (the paper's \<open>\<lambda>\<close>, which is a reserved symbol in Isabelle).
  Suppose that there is a well-orderable unbounded family of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close>, and that \<open>b\<close>
  gives a strictly increasing cofinal sequence \<open>b`\<zeta>\<close> of length \<open>\<omega>\<close> for each \<open>\<zeta> \<le> \<Lambda>\<close> of cofinality \<open>\<omega>\<close>.
  Then there is a function \<open>d\<close> from the infinite subsets of \<open>\<Lambda>\<close> to \<open>\<omega>\<close> such that

    \<open>d(S(a)) = d(a) - 1\<close> whenever \<open>d(a) > 0\<close>;
    for each \<open>r\<close>, the values of \<open>d\<close> count down from \<open>r\<close> to 0 infinitely often on the forward orbit
      of each \<open>a\<close>: for each \<open>k\<close> there is some \<open>j \<ge> k\<close> with \<open>d(S^(j+i)(a)) = r - i\<close> for all \<open>i \<le> r\<close>;
    \<open>d(a)\<close> depends only on the first \<open>\<omega>\<close> members of \<open>a\<close>.

  The paper also assumes that each sequence \<open>b`\<zeta>\<close> starts with 0. That is not needed here.
\<close>

theorem Lemma_3_1_general:
  assumes \<Lambda>: "Ord(\<Lambda>)" and wo: "well_ord(F,R)" and F: "unbounded_family(F)"
    and b: "\<forall>\<zeta>. \<zeta> \<le> \<Lambda> \<and> cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)"
  shows "\<exists>d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>c \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(c) \<longrightarrow> d`a = d`c)"
proof -
  interpret cofinal_sequences \<Lambda> b using \<Lambda> b by unfold_locales blast+
  let ?I = "infinite_subsets(\<Lambda>)"
  let ?d = "\<lambda>a\<in>?I. down(F,R,indices(a))"
  note dt = down_type [OF wo F indices_slow]
  have d: "?d \<in> ?I \<rightarrow> \<omega>" using dt by (rule lam_type)
  have step: "?d`(S(a)) = ?d`a #- 1" if a: "a \<in> ?I" and pos: "0 < ?d`a" for a
  proof -
    have "0 < down(F,R,indices(a))" using pos a by simp
    then have "down(F,R,sh(indices(a))) = down(F,R,indices(a)) #- 1"
      by (rule down_sh [OF wo F indices_slow [OF a]])
    then show ?thesis using a S_in [OF a] by (simp add: indices_S)
  qed
  have large: "\<exists>p\<in>\<omega>. r \<le> ?d`(S^p (a))" if a: "a \<in> ?I" and r: "r \<in> \<omega>" for a r
  proof -
    from down_large [OF wo F indices_slow [OF a] r]
    obtain p where p: "p \<in> \<omega>" and "r \<le> down(F,R,sh^p (indices(a)))" ..
    then have "r \<le> ?d`(S^p (a))" using iter_in [OF p a] by (simp add: indices_iter [OF p a])
    then show ?thesis using p ..
  qed
  show ?thesis
  proof (rule bexI [OF _ d], intro conjI ballI impI)
    fix a assume "a \<in> ?I" "0 < ?d`a" then show "?d`(S(a)) = ?d`a #- 1" by (rule step)
  next
    fix a r k assume a: "a \<in> ?I" and r: "r \<in> \<omega>" and k: "k \<in> \<omega>"
    show "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> ?d`(S^(j #+ i) (a)) = r #- i)"
      by (rule countdown [where d = "\<lambda>a. ?d`a" and \<Omega> = ?I])
        (use S_in apply_type [OF d] step large [OF a] a r k in blast)+
  next
    fix a c assume a: "a \<in> ?I" and c: "c \<in> ?I" and "first_members(a) = first_members(c)"
    then have "indices(a) = indices(c)" by (rule indices_first_members)
    then show "?d`a = ?d`c" using a c by simp
  qed
qed

end
