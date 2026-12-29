theory Corollary_3_2
  imports Theorem_B
begin

text \<open>
  Corollary 3.2 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433). The paper's ordinal \<open>\<lambda>\<close> is called \<open>\<Lambda>\<close> here, because \<open>\<lambda>\<close> is
  a reserved symbol in Isabelle.

    In ZF + WOC, for each ordinal \<open>\<Lambda>\<close> and each \<open>3 \<le> k \<le> \<omega>\<close> there is a proper coloring with \<open>k\<close> colors of
    the shift graph on the infinite subsets of \<open>\<Lambda>\<close>, such that every finite proper word over \<open>k\<close> occurs
    infinitely often on every forward orbit.

  The result is the theorem \<open>Corollary_3_2\<close> at the end of the file. The theorem \<open>Corollary_3_2_omega\<close>
  after it is the version for \<open>\<Lambda> = \<omega>\<close>, which needs no choice, only a well-orderable unbounded family of
  functions from \<open>\<omega>\<close> to \<open>\<omega>\<close>. The paper uses that version in its answer to Shani's question. Every step
  is proved, and the theories imported do not include the axiom of choice. Theorem_B.thy and the files
  it imports have to be in the same folder.

  The proof follows the paper, except in the choice of the sequence that contains every proper word. The
  paper writes out all the proper words one after another and inserts an extra letter where one is
  needed. Here the sequence, called \<open>walk\<close>, is obtained from the sequence \<open>u\<close> in the proof of Theorem B,
  which contains every finite word: it follows \<open>u\<close> wherever that keeps adjacent terms different.
\<close>

section \<open>Proper colorings and proper words\<close>

abbreviation three :: i  (\<open>3\<close>)
  where "3 \<equiv> succ(2)"

text \<open>The shift graph on the infinite subsets of \<open>\<Lambda>\<close> joins each \<open>a\<close> to \<open>S(a)\<close>. A coloring is proper if
  adjacent vertices always have different colors.\<close>

definition proper_coloring :: "[i,i] \<Rightarrow> o"
  where "proper_coloring(\<Lambda>,c) \<equiv> \<forall>a \<in> infinite_subsets(\<Lambda>). c`a \<noteq> c`(S(a))"

text \<open>A word \<open>s\<close> of length \<open>n\<close> is proper if adjacent letters are always different.\<close>

definition proper_word :: "[i,i] \<Rightarrow> o"
  where "proper_word(n,s) \<equiv> \<forall>i\<in>\<omega>. succ(i) \<in> n \<longrightarrow> s`i \<noteq> s`succ(i)"

section \<open>A sequence that contains every proper word\<close>

text \<open>The least of 0 and 1 that is different from \<open>x\<close>\<close>

definition flip :: "i \<Rightarrow> i"
  where "flip(x) \<equiv> if x = 0 then 1 else 0"

lemma flip_ne: "flip(x) \<noteq> x"
  by (auto simp: flip_def)

lemma flip_2: "flip(x) \<in> 2"
  by (auto simp: flip_def)

lemma in_2_ne: "x \<in> 2 \<Longrightarrow> x \<noteq> 2"
  by (rule notI) (simp add: mem_not_refl)

text \<open>The term that comes after \<open>x\<close> in the sequence: \<open>m\<close> if that is a color other than \<open>x\<close>, and otherwise
  \<open>flip(x)\<close>\<close>

definition follow :: "[i,i,i] \<Rightarrow> i"
  where "follow(k,x,m) \<equiv> if m \<in> k \<and> m \<noteq> x then m else flip(x)"

lemma follow_ne: "follow(k,x,m) \<noteq> x"
  using flip_ne [of x] by (simp add: follow_def)

lemma follow_in: "2 \<subseteq> k \<Longrightarrow> follow(k,x,m) \<in> k"
  using flip_2 [of x] by (auto simp: follow_def)

lemma follow_eq: "m \<in> k \<Longrightarrow> m \<noteq> x \<Longrightarrow> follow(k,x,m) = m"
  by (simp add: follow_def)

definition walk :: "[i,i,i] \<Rightarrow> i"
  where "walk(k,u,m) \<equiv> nat_rec(m, 2, \<lambda>m x. follow(k, x, u`succ(m)))"

lemma walk_0: "walk(k,u,0) = 2"
  by (simp add: walk_def nat_rec_0)

lemma walk_succ: "m \<in> \<omega> \<Longrightarrow> walk(k,u,succ(m)) = follow(k, walk(k,u,m), u`succ(m))"
  by (simp add: walk_def nat_rec_succ)

lemma walk_ne: "m \<in> \<omega> \<Longrightarrow> walk(k,u,succ(m)) \<noteq> walk(k,u,m)"
  unfolding walk_succ by (rule follow_ne)

lemma walk_in: assumes k: "3 \<subseteq> k" and m: "m \<in> \<omega>" shows "walk(k,u,m) \<in> k"
  using m
proof (induct m rule: nat_induct)
  case 0 show ?case unfolding walk_0 using k by blast
next
  case (succ m) show ?case unfolding walk_succ [OF succ(1)] using k by (intro follow_in) blast
qed

lemma diff_step: assumes "i < r" and r: "r \<in> \<omega>" shows "r #- i = succ(r #- succ(i))"
proof -
  from less_imp_succ_add [OF assms] obtain t where t: "t \<in> \<omega>" and e: "r = succ(i #+ t)" ..
  have iw: "i \<in> \<omega>" using assms by (rule lt_nat_in_nat)
  have "r #- i = (i #+ succ(t)) #- i" unfolding e by simp
  then have "r #- i = succ(t)" using t by simp
  moreover have "r #- succ(i) = t" unfolding e using t by simp
  ultimately show ?thesis by simp
qed

text \<open>
  Let \<open>u\<close> be the sequence from the proof of Theorem B, which spells every finite word backwards. Then
  \<open>walk(k,u)\<close> does the same for every proper word \<open>s\<close> over \<open>k\<close>. Take a place where \<open>u\<close> has the letters
  0, 2, \<open>flip(y)\<close> and then \<open>s\<close> backwards, where \<open>y\<close> is the last letter of \<open>s\<close>. Whatever comes before it,
  the walk has 0 or 1 at the first of these places. So it has 2 at the second place, \<open>flip(y)\<close> at the
  third, and from there on it follows \<open>s\<close>, because adjacent letters are always different.
\<close>

lemma walk_word:
  assumes k: "3 \<subseteq> k" "k \<subseteq> \<omega>"
    and u: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. u`(r #- i) = s`i)"
    and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> k" and proper: "proper_word(n,s)"
  shows "\<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. walk(k, u, r #- i) = s`i)"
proof (cases "n = 0")
  case True
  then show ?thesis by (intro bexI [of _ 0]) simp_all
next
  case False
  with n obtain m where m: "m \<in> \<omega>" and nm: "n = succ(m)" by (blast elim: natE)
  have k012: "0 \<in> k" "1 \<in> k" "2 \<in> k" and k2: "2 \<subseteq> k" using k(1) by blast+
  define y where "y \<equiv> s`m"
  have y: "y \<in> k" unfolding y_def using s by (rule apply_type) (simp add: nm)
  have fy: "flip(y) \<in> k" "flip(y) \<noteq> 2" by (rule subsetD [OF k2 flip_2], rule in_2_ne [OF flip_2])
  let ?N = "succ(succ(succ(succ(n))))"
  define t where "t \<equiv> \<lambda>i\<in>?N. if i \<in> n then s`i else if i = n then flip(y) else if i = succ(n) then 2 else 0"
  have t: "t \<in> ?N \<rightarrow> \<omega>" unfolding t_def
  proof (rule lam_type)
    fix i
    have "flip(y) \<in> \<omega>" using k(2) fy(1) by (rule subsetD)
    moreover have "s`i \<in> \<omega>" if "i \<in> n" using k(2) apply_type [OF s that] by (rule subsetD)
    ultimately show "(if i \<in> n then s`i else if i = n then flip(y) else if i = succ(n) then 2 else 0) \<in> \<omega>"
      by simp
  qed
  have "?N \<in> \<omega>" using n by simp
  from bspec [OF bspec [OF u this] t]
  obtain r where r: "r \<in> \<omega>" and Nr: "?N \<le> succ(r)" and ut: "\<forall>i\<in>?N. u`(r #- i) = t`i" by blast
  have nn: "n \<notin> n" "succ(n) \<notin> n" "succ(n) \<noteq> n" "succ(succ(n)) \<notin> n" "succ(succ(n)) \<noteq> n"
      "succ(succ(n)) \<noteq> succ(n)"
    using n by (auto dest: mem_asym elim: mem_irrefl)
  have ul: "u`(r #- i) = (if i \<in> n then s`i else if i = n then flip(y) else if i = succ(n) then 2 else 0)"
    if "i \<in> ?N" for i
    unfolding bspec [OF ut that] t_def using that by (rule beta)
  have "n \<subseteq> ?N" and in_N: "n \<in> ?N" "succ(n) \<in> ?N" "succ(succ(n)) \<in> ?N" by blast+
  then have us: "u`(r #- i) = s`i" if "i \<in> n" for i using ul [of i] that by (simp add: subsetD)
  have u0: "u`(r #- n) = flip(y)"
    unfolding ul [OF in_N(1)] if_not_P [OF nn(1)] if_P [OF refl] ..
  have u1: "u`(r #- succ(n)) = 2"
    unfolding ul [OF in_N(2)] if_not_P [OF nn(2)] if_not_P [OF nn(3)] if_P [OF refl] ..
  have u2: "u`(r #- succ(succ(n))) = 0"
    unfolding ul [OF in_N(3)] if_not_P [OF nn(4)] if_not_P [OF nn(5)] if_not_P [OF nn(6)] ..
  let ?w = "\<lambda>i. walk(k, u, r #- i)"
  have rec: "?w(i) = follow(k, ?w(succ(i)), u`(r #- i))" if "i < r" for i
    unfolding diff_step [OF that r] by (rule walk_succ) simp
  have b2: "succ(succ(n)) < r" using Nr by simp
  then have b1: "succ(n) < r" by (rule succ_leE [OF leI])
  then have b0: "n < r" by (rule succ_leE [OF leI])
  have "?w(succ(succ(n))) \<in> 2" unfolding rec [OF b2] u2 using flip_2 by (auto simp: follow_def)
  then have w2: "2 \<noteq> ?w(succ(succ(n)))" by (rule in_2_ne [THEN not_sym])
  have w1: "?w(succ(n)) = 2" unfolding rec [OF b1] u1 using k012(3) w2 by (rule follow_eq)
  have w0: "?w(n) = flip(y)" unfolding rec [OF b0] u0 w1 using fy by (rule follow_eq)
  have back_from: "\<forall>i\<in>\<omega>. i #+ j = m \<longrightarrow> ?w(i) = s`i" if "j \<in> \<omega>" for j
    using that
  proof (induct j rule: nat_induct)
    case 0
    have "m < r" using b0 unfolding nm by (rule succ_leE [OF leI])
    moreover have "u`(r #- m) = y" unfolding y_def by (rule us) (simp add: nm)
    ultimately have "?w(m) = follow(k, flip(y), y)" using rec [of m] w0 by (simp add: nm)
    also have "\<dots> = y" using y flip_ne [of y] by (intro follow_eq) auto
    finally show ?case by (simp add: y_def)
  next
    case (succ j)
    show ?case
    proof (intro ballI impI)
      fix i assume i: "i \<in> \<omega>" and e: "i #+ succ(j) = m"
      then have e': "succ(i) #+ j = m" by simp
      from mp [OF bspec [OF succ(2) nat_succI [OF i]] e'] have IH: "?w(succ(i)) = s`succ(i)" .
      have "succ(i) \<le> succ(i) #+ j" using nat_succI [OF i] by (rule add_le_self)
      then have "succ(i) \<le> m" unfolding e' .
      then have less: "succ(i) < n" unfolding nm .
      have "i < n" by (rule succ_leE [OF leI [OF less]])
      then have in_n: "succ(i) \<in> n" "i \<in> n" using less by (blast dest: ltD)+
      have ir: "i < r" using \<open>i < n\<close> b0 by (rule lt_trans)
      have "?w(i) = follow(k, s`succ(i), s`i)" unfolding rec [OF ir] IH us [OF in_n(2)] ..
      also have "\<dots> = s`i"
      proof (rule follow_eq)
        show "s`i \<in> k" using s in_n(2) by (rule apply_type)
        show "s`i \<noteq> s`succ(i)" using proper i in_n(1) unfolding proper_word_def by blast
      qed
      finally show "?w(i) = s`i" .
    qed
  qed
  have "\<forall>i\<in>n. ?w(i) = s`i"
  proof
    fix i assume i: "i \<in> n"
    then have "i < succ(m)" using m unfolding nm by (intro ltI) simp_all
    then have im: "i \<le> m" .
    then have iw: "i \<in> \<omega>" using m by (rule le_in_nat)
    have "i #+ (m #- i) = m" using im m by (rule add_diff_inverse)
    then show "?w(i) = s`i" using back_from [of "m #- i"] iw by simp
  qed
  moreover have "n \<le> succ(r)" using leI [OF b0] by (rule leI)
  ultimately show ?thesis using r by blast
qed

section \<open>The coloring\<close>

text \<open>Let \<open>d\<close> be as in Lemma 3.1, let \<open>3 \<le> k \<le> \<omega>\<close>, and let \<open>u\<close> be the sequence from the proof of
  Theorem B.\<close>

locale countdown_setup = ordinal_sets +
  fixes d k u :: i
  assumes d: "d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>"
    and d_step: "a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> 0 < d`a \<Longrightarrow> d`(S(a)) = d`a #- 1"
    and d_count: "a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> r \<in> \<omega> \<Longrightarrow> q \<in> \<omega> \<Longrightarrow>
      \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    and k: "3 \<subseteq> k" "k \<subseteq> \<omega>"
    and u: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. u`(r #- i) = s`i)"
begin

text \<open>The least \<open>h\<close> with \<open>d(S^h (a)) > 0\<close>\<close>

definition wait :: "i \<Rightarrow> i"
  where "wait(a) \<equiv> \<mu> h. 0 < d`(S^h (a))"

text \<open>The color of \<open>a\<close>. If \<open>d(a) > 0\<close>, then \<open>wait(a) = 0\<close> and the color is the term with number \<open>d(a) - 1\<close>
  of the sequence of proper words. If \<open>d(a) = 0\<close>, start with the color of \<open>S^h (a)\<close> for \<open>h = wait(a)\<close> and
  work backwards to \<open>a\<close>, at each step taking the least of 0 and 1 that is different from the color of
  the successor.\<close>

definition color :: "i \<Rightarrow> i"
  where "color(a) \<equiv> flip^(wait(a)) (walk(k, u, d`(S^(wait(a)) (a)) #- 1))"

lemma wait_props:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)"
  shows "wait(a) \<in> \<omega>" "0 < d`(S^(wait(a)) (a))"
proof -
  have one: "1 \<in> \<omega>" by simp
  from d_count [OF a one nat_0I] obtain j where j: "j \<in> \<omega>"
    and v: "\<forall>i\<in>\<omega>. i \<le> 1 \<longrightarrow> d`(S^(j #+ i) (a)) = 1 #- i" by blast
  have "d`(S^(j #+ 0) (a)) = 1 #- 0" using v by (rule bspec [THEN mp]) simp_all
  then have pos: "0 < d`(S^j (a))" using j by simp
  have "wait(a) \<le> j" unfolding wait_def
    using pos nat_into_Ord [OF j] by (rule Least_le [where P = "\<lambda>h. 0 < d`(S^h (a))"])
  then show "wait(a) \<in> \<omega>" using j by (rule le_in_nat)
  show "0 < d`(S^(wait(a)) (a))" unfolding wait_def
    using pos nat_into_Ord [OF j] by (rule LeastI [where P = "\<lambda>h. 0 < d`(S^h (a))"])
qed

lemma color_pos:
  assumes pos: "0 < d`a" shows "color(a) = walk(k, u, d`a #- 1)"
proof -
  have "wait(a) = 0" unfolding wait_def by (rule Least_equality) (use pos in simp_all)
  then show ?thesis by (simp add: color_def)
qed

lemma color_zero:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and zero: "d`a = 0" shows "color(a) = flip(color(S(a)))"
proof -
  let ?h = "wait(S(a))"
  note h = wait_props [OF S_in [OF a]]
  have shift: "S^n (S(a)) = S^(succ(n)) (a)" if "n \<in> \<omega>" for n using iterates_commute [OF that, of S a] by simp
  have w: "wait(a) = succ(?h)" unfolding wait_def [of a]
  proof (rule Least_equality)
    show "0 < d`(S^(succ(?h)) (a))" using h(2) unfolding shift [OF h(1)] .
    show "Ord(succ(?h))" using h(1) by (simp add: nat_into_Ord)
    fix x assume x: "x < succ(?h)"
    then have xw: "x \<in> \<omega>" using nat_succI [OF h(1)] by (rule lt_nat_in_nat)
    show "\<not> 0 < d`(S^x (a))"
    proof (cases "x = 0")
      case True then show ?thesis using zero by simp
    next
      case False
      with xw obtain y where y: "y \<in> \<omega>" and xy: "x = succ(y)" by (blast elim: natE)
      have less: "y < ?h" using x unfolding xy by simp
      show ?thesis
      proof
        assume "0 < d`(S^x (a))"
        then have "0 < d`(S^y (S(a)))" unfolding shift [OF y] xy .
        then show False using less unfolding wait_def by (rule less_LeastE [where P = "\<lambda>h. 0 < d`(S^h (S(a)))"])
      qed
    qed
  qed
  have e: "S^(wait(a)) (a) = S^(?h) (S(a))" unfolding w shift [OF h(1)] ..
  show ?thesis unfolding color_def unfolding e unfolding w using h(1) by simp
qed

lemma color_in: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "color(a) \<in> k"
proof -
  have k2: "2 \<subseteq> k" using k(1) by blast
  have "flip^n (x) \<in> k" if "n \<in> \<omega>" "x \<in> k" for n x
    using that(1)
  proof (induct n rule: nat_induct)
    case 0 show ?case using that(2) by simp
  next
    case (succ n) then show ?case using subsetD [OF k2 flip_2] by simp
  qed
  moreover have "walk(k, u, d`(S^(wait(a)) (a)) #- 1) \<in> k" using k(1) by (rule walk_in) simp
  ultimately show ?thesis unfolding color_def using wait_props(1) [OF a] by blast
qed

text \<open>Adjacent vertices have different colors.\<close>

lemma color_ne: assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "color(a) \<noteq> color(S(a))"
proof (cases "d`a = 0")
  case True
  show ?thesis unfolding color_zero [OF a True] by (rule flip_ne)
next
  case False
  have "d`a \<in> \<omega>" using d a by (rule apply_type)
  with False obtain m where m: "m \<in> \<omega>" and dm: "d`a = succ(m)" by (blast elim: natE)
  then have pos: "0 < d`a" by simp
  have dS: "d`(S(a)) = m" using d_step [OF a pos] m dm by simp
  have ca: "color(a) = walk(k,u,m)" using color_pos [OF pos] m dm by simp
  show ?thesis
  proof (cases "m = 0")
    case True
    then have "color(S(a)) = flip(color(S(S(a))))" using color_zero [OF S_in [OF a]] dS by simp
    then have "color(S(a)) \<in> 2" using flip_2 by simp
    then have ne: "2 \<noteq> color(S(a))" by (rule in_2_ne [THEN not_sym])
    have "color(a) = 2" unfolding ca True by (rule walk_0)
    with ne show ?thesis by simp
  next
    case False
    with m obtain l where l: "l \<in> \<omega>" and ml: "m = succ(l)" by (blast elim: natE)
    have cS: "color(S(a)) = walk(k,u,l)" using color_pos [of "S(a)"] dS l ml by simp
    show ?thesis unfolding ca cS ml using l by (rule walk_ne)
  qed
qed

text \<open>Every proper word occurs infinitely often on every forward orbit.\<close>

lemma color_word:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> k"
    and proper: "proper_word(n,s)" and q: "q \<in> \<omega>"
  shows "\<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. color(S^(j #+ i) (a)) = s`i)"
proof -
  from walk_word [OF k u n s proper] obtain r where r: "r \<in> \<omega>" and nr: "n \<le> succ(r)"
    and ws: "\<forall>i\<in>n. walk(k, u, r #- i) = s`i" by blast
  from d_count [OF a nat_succI [OF r] q] obtain j where j: "j \<in> \<omega>" and qj: "q \<le> j"
    and dj: "\<forall>i\<in>\<omega>. i \<le> succ(r) \<longrightarrow> d`(S^(j #+ i) (a)) = succ(r) #- i" by blast
  have "\<forall>i\<in>n. color(S^(j #+ i) (a)) = s`i"
  proof
    fix i assume i: "i \<in> n"
    have iw: "i \<in> \<omega>" using i n Ord_nat by (rule Ord_trans)
    have "i < n" using i nat_into_Ord [OF n] by (rule ltI)
    then have ir: "i < succ(r)" using nr by (rule lt_trans2)
    from mp [OF bspec [OF dj iw] leI [OF ir]]
    have dv: "d`(S^(j #+ i) (a)) = succ(r #- i)" using diff_step [OF ir nat_succI [OF r]] by simp
    then have "color(S^(j #+ i) (a)) = walk(k, u, r #- i)" using color_pos [of "S^(j #+ i) (a)"] by simp
    then show "color(S^(j #+ i) (a)) = s`i" using bspec [OF ws i] by simp
  qed
  with j qj show ?thesis by blast
qed

end

section \<open>Corollary 3.2\<close>

lemma coloring_from_countdown:
  assumes \<Lambda>: "Ord(\<Lambda>)" and k: "3 \<le> k" "k \<le> \<omega>" and d: "d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>"
    and step: "\<forall>a \<in> infinite_subsets(\<Lambda>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1"
    and count: "\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>r\<in>\<omega>. \<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and>
      (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k. proper_coloring(\<Lambda>,c) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
proof -
  from universal_word obtain u where u: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. u`(r #- i) = s`i)" ..
  interpret countdown_setup \<Lambda> d k u
    using \<Lambda> d step count le_imp_subset [OF k(1)] le_imp_subset [OF k(2)] u by unfold_locales blast+
  let ?c = "\<lambda>a \<in> infinite_subsets(\<Lambda>). color(a)"
  show ?thesis
  proof (rule bexI [of _ ?c], intro conjI ballI impI)
    show "?c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k" using color_in by (rule lam_type)
    show "proper_coloring(\<Lambda>, ?c)" unfolding proper_coloring_def using color_ne S_in by simp
    fix a n s q
    assume a: "a \<in> infinite_subsets(\<Lambda>)" and "n \<in> \<omega>" "s \<in> n \<rightarrow> k" "proper_word(n,s)" "q \<in> \<omega>"
    from color_word [OF this] obtain j where j: "j \<in> \<omega>" and qj: "q \<le> j"
      and w: "\<forall>i\<in>n. color(S^(j #+ i) (a)) = s`i" by blast
    have "S^(j #+ i) (a) \<in> infinite_subsets(\<Lambda>)" for i using a by (intro iter_in) simp_all
    with w have "\<forall>i\<in>n. ?c`(S^(j #+ i) (a)) = s`i" by simp
    with j qj show "\<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. ?c`(S^(j #+ i) (a)) = s`i)" by blast
  qed
qed

theorem Corollary_3_2:
  assumes woc: "WOC" and \<Lambda>: "Ord(\<Lambda>)" and k: "3 \<le> k" "k \<le> \<omega>"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k. proper_coloring(\<Lambda>,c) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
proof -
  from Theorem_A [OF woc] obtain F R where wo: "well_ord(F,R)" and F: "unbounded_family(F)" by blast
  from cofinal_sequences_from_WOC [OF woc \<Lambda>]
  obtain b where b: "\<forall>\<zeta>. \<zeta> \<le> \<Lambda> \<and> cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)" ..
  from Lemma_3_1_general [OF \<Lambda> wo F b] obtain d where d: "d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>"
    and step: "\<forall>a \<in> infinite_subsets(\<Lambda>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1"
    and count: "\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>r\<in>\<omega>. \<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and>
      (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    by (elim bexE conjE)
  show ?thesis using \<Lambda> k d step count by (rule coloring_from_countdown)
qed

text \<open>The version for \<open>\<Lambda> = \<omega>\<close>, in ZF\<close>

theorem Corollary_3_2_omega:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)" and k: "3 \<le> k" "k \<le> \<omega>"
  shows "\<exists>c \<in> infinite_subsets(\<omega>) \<rightarrow> k. proper_coloring(\<omega>,c) \<and>
           (\<forall>a \<in> infinite_subsets(\<omega>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
proof -
  from Lemma_3_1 [OF wo F] obtain d where d: "d \<in> infinite_subsets(\<omega>) \<rightarrow> \<omega>"
    and step: "\<forall>a \<in> infinite_subsets(\<omega>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1"
    and count: "\<forall>a \<in> infinite_subsets(\<omega>). \<forall>r\<in>\<omega>. \<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and>
      (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    by (elim bexE conjE)
  show ?thesis using Ord_nat k d step count by (rule coloring_from_countdown)
qed

end
