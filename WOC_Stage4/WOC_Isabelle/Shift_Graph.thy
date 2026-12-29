theory Shift_Graph
  imports Corollary_3_2
begin

text \<open>
  Three further results on the shift graph from Section 3 of Mitchell Spector, "The Incompatibility of
  Infinite-Exponent Partition Relations with Well-Ordered Choice" (Hexagon 2612.06433).

    Sharpness. In Truss's model every coloring of \<open>[\<omega>]\<^sup>\<omega>\<close> with two colors is constant on some family
      \<open>{a. A \<subseteq> a \<subseteq> B}\<close> with \<open>A\<close> and \<open>B - A\<close> infinite. That is a fact about the model, and here it is a
      hypothesis, \<open>constant_on_intervals\<close>. If it holds, the shift graph on \<open>[\<Lambda>]\<^sup>\<alpha>\<close> is not 2-colorable for
      any \<open>\<omega> \<le> \<alpha> \<le> \<Lambda>\<close>. Under WOC the graph is 3-colorable. This is the theorem \<open>Sharpness\<close>.
    Another proof of the three-color bound, with the sets \<open>D(x)\<close>. This is the theorem
      \<open>three_colors_again\<close>. The step taken from Todorcevic and Vidnyanszky is \<open>three_colors_on_D\<close>.
    Shani's graph, on all subsets of \<open>\<omega>\<close>. This is the theorem \<open>Shani_graph\<close>. The paper applies it in
      Shani's model, using the fact that the ground-model functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> form a
      well-orderable unbounded family there. That fact is not proved here.

  The second and third results work in ZF from a well-orderable unbounded family of functions from \<open>\<omega>\<close>
  to \<open>\<omega>\<close>. Every step is proved, and the theories imported do not include the axiom of choice.
  Corollary_3_2.thy and the files it imports have to be in the same folder.
\<close>

section \<open>Colorable sets of vertices\<close>

text \<open>Let \<open>V\<close> be a family of sets of ordinals that is closed under \<open>S\<close>. The shift graph on \<open>V\<close> is
  \<open>k\<close>-colorable if some coloring of \<open>V\<close> with \<open>k\<close> colors gives \<open>a\<close> and \<open>S(a)\<close> different colors, for every
  \<open>a \<in> V\<close>.\<close>

definition colorable :: "[i,i] \<Rightarrow> o"
  where "colorable(V,k) \<equiv> \<exists>c \<in> V \<rightarrow> k. \<forall>a\<in>V. c`a \<noteq> c`(S(a))"

interpretation omega: ordinal_sets \<omega>
  by unfold_locales simp

lemma omega_sets: "infinite_subsets(\<omega>) = [\<omega>]\<^sup>\<omega>"
  by (rule infinite_subsets_omega [OF subset_refl])

lemma three_le: "3 \<le> 3" "3 \<le> \<omega>"
proof -
  show "3 \<le> 3" by simp
  have "3 < \<omega>" by (rule ltI) simp_all
  then show "3 \<le> \<omega>" by (rule leI)
qed

section \<open>Sharpness: when two colors are not enough\<close>

subsection \<open>Adjoining one point changes the color\<close>

text \<open>Deleting the members of \<open>a\<close> below \<open>n\<close> takes \<open>|a \<inter> n|\<close> steps.\<close>

lemma tail_count:
  assumes a: "a \<in> infinite_subsets(\<omega>)" and n: "n \<in> \<omega>"
  shows "S^(|a \<inter> n|) (a) = a - n"
  using n
proof (induct n rule: nat_induct)
  case 0 show ?case by simp
next
  case (succ n)
  show ?case
  proof (cases "n \<in> a")
    case True
    have fin: "Finite(a \<inter> n)" using succ(1) by (blast intro: subset_Finite nat_into_Finite)
    have "a \<inter> succ(n) = cons(n, a \<inter> n)" using True by blast
    moreover have "n \<notin> a \<inter> n" by (blast elim: mem_irrefl)
    ultimately have card: "|a \<inter> succ(n)| = succ(|a \<inter> n|)" using fin by simp
    have min: "minimum(a - n) = n" unfolding minimum_def
    proof (rule Least_equality)
      show "n \<in> a - n" using True by (blast elim: mem_irrefl)
      show "Ord(n)" using succ(1) by (rule nat_into_Ord)
      show "\<And>x. x < n \<Longrightarrow> x \<notin> a - n" by (blast dest: ltD)
    qed
    have "S^(succ(|a \<inter> n|)) (a) = S(S^(|a \<inter> n|) (a))" using fin by simp
    also have "\<dots> = S(a - n)" unfolding succ(2) ..
    also have "\<dots> = a - succ(n)" unfolding S_def min by blast
    finally show ?thesis unfolding card .
  next
    case False
    then have "a \<inter> succ(n) = a \<inter> n" "a - succ(n) = a - n" by blast+
    then show ?thesis using succ(2) by simp
  qed
qed

lemma adjoin_point:
  assumes a: "a \<in> infinite_subsets(\<omega>)" and m: "m \<in> \<omega>" and ma: "m \<notin> a"
  shows "cons(m,a) \<in> infinite_subsets(\<omega>)" "S(S^(|a \<inter> m|) (cons(m,a))) = S^(|a \<inter> m|) (a)"
proof -
  have "\<not> Finite(cons(m,a))" using omega.infD'(2) [OF a] by (blast intro: subset_Finite)
  then show b: "cons(m,a) \<in> infinite_subsets(\<omega>)" using omega.infD'(1) [OF a] m
    by (auto simp: infinite_subsets_def)
  have "cons(m,a) \<inter> m = a \<inter> m" by (blast elim: mem_irrefl)
  with tail_count [OF b m] have e: "S^(|a \<inter> m|) (cons(m,a)) = cons(m,a) - m" by simp
  have min: "minimum(cons(m,a) - m) = m" unfolding minimum_def
  proof (rule Least_equality)
    show "m \<in> cons(m,a) - m" by (blast elim: mem_irrefl)
    show "Ord(m)" using m by (rule nat_into_Ord)
    show "\<And>x. x < m \<Longrightarrow> x \<notin> cons(m,a) - m" by (blast dest: ltD)
  qed
  have "S(cons(m,a) - m) = a - m" unfolding S_def min using ma by blast
  then show "S(S^(|a \<inter> m|) (cons(m,a))) = S^(|a \<inter> m|) (a)" unfolding e tail_count [OF a m] .
qed

text \<open>With two colors, a proper coloring alternates along each orbit. So if \<open>a\<close> and \<open>b\<close> have the same
  color, so do \<open>S^t (a)\<close> and \<open>S^t (b)\<close>.\<close>

lemma two_colors_agree:
  assumes closed: "\<And>a. a \<in> V \<Longrightarrow> S(a) \<in> V" and c: "c \<in> V \<rightarrow> 2" and proper: "\<forall>a\<in>V. c`a \<noteq> c`(S(a))"
    and a: "a \<in> V" and b: "b \<in> V" and e: "c`a = c`b" and t: "t \<in> \<omega>"
  shows "S^t (a) \<in> V \<and> S^t (b) \<in> V \<and> c`(S^t (a)) = c`(S^t (b))"
  using t
proof (induct t rule: nat_induct)
  case 0 show ?case using a b e by simp
next
  case (succ t)
  let ?x = "S^t (a)" and ?y = "S^t (b)"
  from succ(2) have x: "?x \<in> V" and y: "?y \<in> V" and xy: "c`?x = c`?y" by blast+
  have "c`(S(?x)) \<in> 2" "c`(S(?y)) \<in> 2" "c`?y \<in> 2" using apply_type [OF c] closed x y by blast+
  moreover have "c`?y \<noteq> c`(S(?x))" "c`?y \<noteq> c`(S(?y))" using proper x y xy by auto
  ultimately have "c`(S(?x)) = c`(S(?y))" by auto
  then show ?case using closed [OF x] closed [OF y] succ(1) by simp
qed

theorem adjoining_changes_color:
  assumes c: "c \<in> infinite_subsets(\<omega>) \<rightarrow> 2" and proper: "proper_coloring(\<omega>,c)"
    and a: "a \<in> infinite_subsets(\<omega>)" and m: "m \<in> \<omega>" and ma: "m \<notin> a"
  shows "c`(cons(m,a)) \<noteq> c`a"
proof
  assume e: "c`(cons(m,a)) = c`a"
  let ?t = "|a \<inter> m|"
  note b = adjoin_point [OF a m ma]
  have "Finite(a \<inter> m)" using m by (blast intro: subset_Finite nat_into_Finite)
  then have t: "?t \<in> \<omega>" by simp
  from two_colors_agree [OF omega.S_in c proper [unfolded proper_coloring_def] b(1) a e t]
  have x: "S^(?t) (cons(m,a)) \<in> infinite_subsets(\<omega>)"
    and eq: "c`(S^(?t) (cons(m,a))) = c`(S^(?t) (a))" by blast+
  from proper x have "c`(S^(?t) (cons(m,a))) \<noteq> c`(S(S^(?t) (cons(m,a))))" unfolding proper_coloring_def ..
  then show False unfolding b(2) using eq by contradiction
qed

subsection \<open>The property of Truss's model\<close>

text \<open>Every coloring of \<open>[\<omega>]\<^sup>\<omega>\<close> with two colors is constant on some family \<open>{a. A \<subseteq> a \<subseteq> B}\<close>, where
  \<open>A \<subseteq> B \<subseteq> \<omega>\<close> and both \<open>A\<close> and \<open>B - A\<close> are infinite. The paper quotes from Di Prisco that this holds in
  Truss's model. Here it is a hypothesis.\<close>

definition constant_on_intervals :: o
  where "constant_on_intervals \<equiv> \<forall>c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> 2. \<exists>A B. A \<subseteq> B \<and> B \<subseteq> \<omega> \<and> \<not> Finite(A) \<and> \<not> Finite(B - A) \<and>
           (\<exists>i\<in>2. \<forall>a. A \<subseteq> a \<and> a \<subseteq> B \<longrightarrow> c`a = i)"

lemma no_two_coloring:
  assumes h: "constant_on_intervals" shows "\<not> colorable([\<omega>]\<^sup>\<omega>, 2)"
proof
  assume "colorable([\<omega>]\<^sup>\<omega>, 2)"
  then obtain c where c: "c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> 2" and proper: "\<forall>a\<in>[\<omega>]\<^sup>\<omega>. c`a \<noteq> c`(S(a))"
    unfolding colorable_def ..
  from bspec [OF h [unfolded constant_on_intervals_def] c]
  obtain A B i where AB: "A \<subseteq> B" and B: "B \<subseteq> \<omega>" and A: "\<not> Finite(A)" and BA: "\<not> Finite(B - A)"
    and const: "\<forall>a. A \<subseteq> a \<and> a \<subseteq> B \<longrightarrow> c`a = i" by (elim exE conjE bexE)
  from BA have "B - A \<noteq> 0" by auto
  then obtain m where m: "m \<in> B" "m \<notin> A" by blast
  have Ai: "A \<in> infinite_subsets(\<omega>)" using A AB B by (auto simp: infinite_subsets_def)
  have "c`(cons(m,A)) \<noteq> c`A"
  proof (rule adjoining_changes_color)
    show "c \<in> infinite_subsets(\<omega>) \<rightarrow> 2" unfolding omega_sets by (rule c)
    show "proper_coloring(\<omega>,c)" unfolding proper_coloring_def omega_sets by (rule proper)
    show "A \<in> infinite_subsets(\<omega>)" by (rule Ai)
    show "m \<in> \<omega>" using m(1) B by blast
    show "m \<notin> A" by (rule m(2))
  qed
  moreover have "c`A = i" using const AB by blast
  moreover have "c`(cons(m,A)) = i" using const AB m(1) by blast
  ultimately show False by simp
qed

subsection \<open>Larger ordinals\<close>

text \<open>The map \<open>a \<mapsto> a \<union> [\<omega>, \<alpha>)\<close> takes \<open>[\<omega>]\<^sup>\<omega>\<close> into \<open>[\<Lambda>]\<^sup>\<alpha>\<close> and commutes with \<open>S\<close>.\<close>

lemma embed_type:
  assumes \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<Lambda>: "\<alpha> \<le> \<Lambda>" and a: "a \<in> [\<omega>]\<^sup>\<omega>" shows "a \<union> (\<alpha> - \<omega>) \<in> [\<Lambda>]\<^sup>\<alpha>"
proof -
  let ?b = "a \<union> (\<alpha> - \<omega>)"
  have a\<omega>: "a \<subseteq> \<omega>" and ta: "order_type(a) = \<omega>" using a by (simp_all add: subsets_of_type_def)
  have \<omega>\<alpha>: "\<omega> \<subseteq> \<alpha>" using \<alpha> by (rule le_imp_subset)
  have o\<alpha>: "Ord(\<alpha>)" using \<alpha> by (rule le_Ord2)
  have big: "\<omega> \<subseteq> y" if "y \<in> \<alpha> - \<omega>" for y
  proof -
    have "Ord(y)" using Ord_in_Ord [OF o\<alpha>] that by blast
    moreover have "\<not> y < \<omega>" using that by (blast dest: ltD)
    ultimately have "\<omega> \<le> y" by (simp add: not_lt_iff_le)
    then show ?thesis by (rule le_imp_subset)
  qed
  from omega.collapse [OF a\<omega>] obtain h where "h \<in> bij(a, order_type(a))"
    and pres: "\<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y" ..
  then have h: "h \<in> bij(a, \<omega>)" unfolding ta by blast
  have h\<omega>: "h`x \<in> \<omega>" if "x \<in> a" for x using bij_is_fun [OF h] that by (rule apply_type)
  let ?f = "\<lambda>x\<in>?b. if x \<in> \<omega> then h`x else x"
  have low: "?f`x = h`x" if "x \<in> a" for x using that a\<omega> by (simp add: subsetD)
  have high: "?f`x = x" if "x \<in> \<alpha> - \<omega>" for x using that by simp
  have "?f \<in> bij(?b, \<alpha>)" unfolding bij_def inj_def surj_def
  proof (intro IntI CollectI ballI impI)
    show "?f \<in> ?b \<rightarrow> \<alpha>"
    proof (rule lam_type)
      fix x assume "x \<in> ?b"
      then show "(if x \<in> \<omega> then h`x else x) \<in> \<alpha>" using h\<omega> \<omega>\<alpha> a\<omega> by auto
    qed
    then show "?f \<in> ?b \<rightarrow> \<alpha>" .
    fix x y assume x: "x \<in> ?b" and y: "y \<in> ?b" and e: "?f`x = ?f`y"
    from x y show "x = y"
    proof (elim UnE)
      assume "x \<in> a" "y \<in> a"
      moreover have "h`x = h`y" using e unfolding low [OF \<open>x \<in> a\<close>] low [OF \<open>y \<in> a\<close>] .
      ultimately show ?thesis by (blast intro: inj_apply_equality [OF bij_is_inj [OF h]])
    next
      assume xa: "x \<in> a" and y\<alpha>: "y \<in> \<alpha> - \<omega>"
      have "h`x = y" using e unfolding low [OF xa] high [OF y\<alpha>] .
      with h\<omega> [OF xa] y\<alpha> show ?thesis by blast
    next
      assume x\<alpha>: "x \<in> \<alpha> - \<omega>" and ya: "y \<in> a"
      have "x = h`y" using e unfolding low [OF ya] high [OF x\<alpha>] .
      with h\<omega> [OF ya] x\<alpha> show ?thesis by blast
    next
      assume x\<alpha>: "x \<in> \<alpha> - \<omega>" and y\<alpha>: "y \<in> \<alpha> - \<omega>"
      show ?thesis using e unfolding high [OF x\<alpha>] high [OF y\<alpha>] .
    qed
  next
    fix \<beta> assume \<beta>: "\<beta> \<in> \<alpha>"
    show "\<exists>x\<in>?b. ?f`x = \<beta>"
    proof (cases "\<beta> \<in> \<omega>")
      case True
      with bij_is_surj [OF h] obtain x where x: "x \<in> a" and hx: "h`x = \<beta>" unfolding surj_def by blast
      then show ?thesis using low [OF x] by (intro bexI [of _ x]) simp_all
    next
      case False
      with \<beta> have "\<beta> \<in> \<alpha> - \<omega>" by blast
      then show ?thesis using high by (intro bexI [of _ \<beta>]) simp_all
    qed
  qed
  then have "order_type(?b) = order_type(\<alpha>)" using well_ord_Memrel [OF o\<alpha>]
  proof (rule same_type)
    fix x y assume "x \<in> ?b" "y \<in> ?b"
    then show "x \<in> y \<longleftrightarrow> ?f`x \<in> ?f`y"
    proof (elim UnE)
      assume xa: "x \<in> a" and ya: "y \<in> a"
      show ?thesis unfolding low [OF xa] low [OF ya] using pres xa ya by blast
    next
      assume xa: "x \<in> a" and y\<alpha>: "y \<in> \<alpha> - \<omega>"
      show ?thesis unfolding low [OF xa] high [OF y\<alpha>] using big [OF y\<alpha>] h\<omega> [OF xa] xa a\<omega> by blast
    next
      assume x\<alpha>: "x \<in> \<alpha> - \<omega>" and ya: "y \<in> a"
      have "x \<notin> y" using x\<alpha> ya a\<omega> Ord_trans [OF _ _ Ord_nat] by blast
      moreover have "x \<notin> h`y" using x\<alpha> h\<omega> [OF ya] Ord_trans [OF _ _ Ord_nat] by blast
      ultimately show ?thesis unfolding low [OF ya] high [OF x\<alpha>] by blast
    next
      assume x\<alpha>: "x \<in> \<alpha> - \<omega>" and y\<alpha>: "y \<in> \<alpha> - \<omega>"
      show ?thesis unfolding high [OF x\<alpha>] high [OF y\<alpha>] ..
    qed
  qed
  then have "order_type(?b) = \<alpha>" by (simp add: type_of_ordinal o\<alpha>)
  moreover have "?b \<subseteq> \<Lambda>" using a\<omega> \<omega>\<alpha> le_imp_subset [OF \<alpha>\<Lambda>] by blast
  ultimately show ?thesis by (simp add: subsets_of_type_def)
qed

lemma embed_S:
  assumes \<alpha>: "\<omega> \<le> \<alpha>" and a: "a \<in> infinite_subsets(\<omega>)" shows "S(a \<union> (\<alpha> - \<omega>)) = S(a) \<union> (\<alpha> - \<omega>)"
proof -
  have m: "minimum(a) \<in> a" using a by (rule omega.min_in)
  have m\<omega>: "minimum(a) \<in> \<omega>" using m omega.infD'(1) [OF a] by blast
  have e: "minimum(a \<union> (\<alpha> - \<omega>)) = minimum(a)" unfolding minimum_def [of "a \<union> (\<alpha> - \<omega>)"]
  proof (rule Least_equality)
    show "minimum(a) \<in> a \<union> (\<alpha> - \<omega>)" using m by blast
    show "Ord(minimum(a))" using m\<omega> by (rule nat_into_Ord)
    fix x assume x: "x < minimum(a)"
    have "x \<notin> a" using omega.min_le [OF a, of x] x by (blast dest: le_imp_not_lt)
    moreover have "x \<in> \<omega>" using x m\<omega> by (rule lt_nat_in_nat)
    ultimately show "x \<notin> a \<union> (\<alpha> - \<omega>)" by blast
  qed
  show ?thesis unfolding S_def e using m\<omega> by blast
qed

lemma colorable_transfer:
  assumes \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<Lambda>: "\<alpha> \<le> \<Lambda>" and col: "colorable([\<Lambda>]\<^sup>\<alpha>, k)" shows "colorable([\<omega>]\<^sup>\<omega>, k)"
proof -
  from col obtain c where c: "c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> k" and proper: "\<forall>a\<in>[\<Lambda>]\<^sup>\<alpha>. c`a \<noteq> c`(S(a))"
    unfolding colorable_def ..
  let ?e = "\<lambda>a. a \<union> (\<alpha> - \<omega>)"
  let ?c = "\<lambda>a\<in>[\<omega>]\<^sup>\<omega>. c`(?e(a))"
  have e: "?e(a) \<in> [\<Lambda>]\<^sup>\<alpha>" if "a \<in> [\<omega>]\<^sup>\<omega>" for a using \<alpha> \<alpha>\<Lambda> that by (rule embed_type)
  have closed: "S(a) \<in> [\<omega>]\<^sup>\<omega>" if "a \<in> [\<omega>]\<^sup>\<omega>" for a using omega.S_in [of a] that unfolding omega_sets .
  have "?c \<in> [\<omega>]\<^sup>\<omega> \<rightarrow> k" using apply_type [OF c e] by (rule lam_type)
  moreover have "?c`a \<noteq> ?c`(S(a))" if a: "a \<in> [\<omega>]\<^sup>\<omega>" for a
  proof -
    have "c`(?e(a)) \<noteq> c`(S(?e(a)))" using proper e [OF a] ..
    then have "c`(?e(a)) \<noteq> c`(?e(S(a)))" unfolding embed_S [OF \<alpha> a [folded omega_sets]] .
    then show ?thesis using a closed [OF a] by simp
  qed
  ultimately show ?thesis unfolding colorable_def by blast
qed

text \<open>Three colors are enough under WOC: restrict the coloring of Corollary 3.2 to \<open>[\<Lambda>]\<^sup>\<alpha>\<close>.\<close>

lemma colorable_from_WOC:
  assumes woc: "WOC" and \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<Lambda>: "\<alpha> \<le> \<Lambda>" and k: "3 \<le> k" "k \<le> \<omega>"
  shows "colorable([\<Lambda>]\<^sup>\<alpha>, k)"
proof -
  have \<Lambda>: "Ord(\<Lambda>)" using \<alpha>\<Lambda> by (rule le_Ord2)
  interpret ordinal_sets \<Lambda> using \<Lambda> by unfold_locales
  from Corollary_3_2 [OF woc \<Lambda> k] obtain c where c: "c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k"
    and proper: "proper_coloring(\<Lambda>,c)" by blast
  have inf: "a \<in> infinite_subsets(\<Lambda>)" if a: "a \<in> [\<Lambda>]\<^sup>\<alpha>" for a
  proof -
    have "a \<subseteq> \<Lambda>" "order_type(a) = \<alpha>" using a by (simp_all add: subsets_of_type_def)
    then show ?thesis using infinite_iff_type [of a] \<alpha> by (simp add: infinite_subsets_def)
  qed
  have closed: "S(a) \<in> [\<Lambda>]\<^sup>\<alpha>" if a: "a \<in> [\<Lambda>]\<^sup>\<alpha>" for a
    using S_order_type [OF inf [OF a]] infD'(1) [OF S_in [OF inf [OF a]]] a
    by (simp add: subsets_of_type_def)
  let ?c = "\<lambda>a\<in>[\<Lambda>]\<^sup>\<alpha>. c`a"
  have "?c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> k" using apply_type [OF c inf] by (rule lam_type)
  moreover have "?c`a \<noteq> ?c`(S(a))" if a: "a \<in> [\<Lambda>]\<^sup>\<alpha>" for a
    using proper inf [OF a] a closed [OF a] unfolding proper_coloring_def by simp
  ultimately show ?thesis unfolding colorable_def by blast
qed

text \<open>
  Sharpness. Assume WOC and the property of Truss's model. Then the shift graph on \<open>[\<Lambda>]\<^sup>\<alpha>\<close> has chromatic
  number three for all ordinals \<open>\<omega> \<le> \<alpha> \<le> \<Lambda>\<close>: three colors are enough, and two are not. (The second
  part does not use WOC.)
\<close>

theorem Sharpness:
  assumes \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<Lambda>: "\<alpha> \<le> \<Lambda>"
  shows "WOC \<Longrightarrow> colorable([\<Lambda>]\<^sup>\<alpha>, 3)" "constant_on_intervals \<Longrightarrow> \<not> colorable([\<Lambda>]\<^sup>\<alpha>, 2)"
proof -
  assume "WOC"
  then show "colorable([\<Lambda>]\<^sup>\<alpha>, 3)" using \<alpha> \<alpha>\<Lambda> three_le by (rule colorable_from_WOC)
next
  assume "constant_on_intervals"
  then have "\<not> colorable([\<omega>]\<^sup>\<omega>, 2)" by (rule no_two_coloring)
  then show "\<not> colorable([\<Lambda>]\<^sup>\<alpha>, 2)" using colorable_transfer [OF \<alpha> \<alpha>\<Lambda>] by blast
qed

section \<open>Another proof of the three-color bound\<close>

text \<open>
  This is the paper's second proof, for the infinite subsets of \<open>\<omega>\<close>. It works in ZF from a well-orderable
  unbounded family of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close>. The \<open>n\<close>th member \<open>y(n)\<close> of \<open>y\<close> is \<open>elt(y,n)\<close>.
\<close>

subsection \<open>The sets D(x) and the intervals\<close>

text \<open>Let \<open>x\<close> be a strictly increasing function from \<open>\<omega>\<close> to \<open>\<omega>\<close>. The set \<open>D(x)\<close> consists of the infinite
  \<open>y \<subseteq> \<omega>\<close> such that \<open>y(n) \<le> x(n)\<close> for infinitely many \<open>n\<close>.\<close>

definition increasing :: "i \<Rightarrow> o"
  where "increasing(x) \<equiv> x \<in> \<omega> \<rightarrow> \<omega> \<and> (\<forall>m\<in>\<omega>. \<forall>n\<in>\<omega>. m < n \<longrightarrow> x`m < x`n)"

definition D :: "i \<Rightarrow> i"
  where "D(x) \<equiv> {y \<in> infinite_subsets(\<omega>). \<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(y,n) \<le> x`n}"

text \<open>The intervals \<open>I_n = [x(2n-1), x(2n+1))\<close>, where \<open>x(-1) = 0\<close>. Their end points are \<open>ends(x)`0 = 0\<close> and
  \<open>ends(x)`(m+1) = x(2m+1)\<close>, so \<open>I_n\<close> is \<open>block(ends(x), n)\<close>.\<close>

definition ends :: "i \<Rightarrow> i"
  where "ends(x) \<equiv> \<lambda>n\<in>\<omega>. nat_case(0, \<lambda>m. x`succ(m #+ m), n)"

lemma ends_0: "ends(x)`0 = 0"
  by (simp add: ends_def)

lemma ends_succ: "m \<in> \<omega> \<Longrightarrow> ends(x)`succ(m) = x`succ(m #+ m)"
  by (simp add: ends_def)

lemma incD:
  assumes "increasing(x)"
  shows "n \<in> \<omega> \<Longrightarrow> x`n \<in> \<omega>" "m \<in> \<omega> \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> m < n \<Longrightarrow> x`m < x`n"
  using assms by (auto simp: increasing_def intro: apply_type)

lemma ends_normalized: assumes x: "increasing(x)" shows "normalized(ends(x))"
  unfolding normalized_def
proof (intro conjI ballI impI)
  show "ends(x) \<in> \<omega> \<rightarrow> \<omega>" unfolding ends_def
  proof (rule lam_type)
    fix n assume "n \<in> \<omega>"
    then show "nat_case(0, \<lambda>m. x`succ(m #+ m), n) \<in> \<omega>" by (cases rule: natE) (simp_all add: incD(1) [OF x])
  qed
  show "ends(x)`0 = 0" by (rule ends_0)
  fix m n assume m: "m \<in> \<omega>" and n: "n \<in> \<omega>" and mn: "m < n"
  from mn have "n \<noteq> 0" by auto
  with n obtain n' where n': "n' \<in> \<omega>" and nn: "n = succ(n')" by (blast elim: natE)
  show "ends(x)`m < ends(x)`n"
  proof (cases "m = 0")
    case True
    have "0 \<le> x`0" using incD(1) [OF x nat_0I] by (rule nat_0_le)
    also have "x`0 < x`succ(n' #+ n')" by (rule incD(2) [OF x]) simp_all
    finally show ?thesis unfolding True nn ends_0 ends_succ [OF n'] .
  next
    case False
    with m obtain m' where m': "m' \<in> \<omega>" and mm: "m = succ(m')" by (blast elim: natE)
    have "m' < n'" using mn unfolding mm nn by simp
    then have "m' #+ m' < n' #+ n'" using n' by (intro add_lt_mono) simp_all
    then have "x`succ(m' #+ m') < x`succ(n' #+ n')" by (intro incD(2) [OF x]) simp_all
    then show ?thesis unfolding mm nn ends_succ [OF n'] ends_succ [OF m'] .
  qed
qed

lemma elt_nat: "y \<in> infinite_subsets(\<omega>) \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> elt(y,n) \<in> \<omega>"
  using omega.elt_in(2) omega.infD'(1) by blast

text \<open>If \<open>y \<in> D(x)\<close>, infinitely many of the intervals contain at least two points of \<open>y\<close>. Otherwise, from
  some \<open>p0\<close> on, successive points lie in different intervals. Then \<open>y(p0 + i)\<close> is not below the
  interval with number \<open>i\<close>, so \<open>y(n) \<ge> x(2(n - p0) - 1) > x(n)\<close> for all large \<open>n\<close>.\<close>

lemma two_in_an_interval:
  assumes x: "increasing(x)" and y: "y \<in> D(x)" and p0: "p0 \<in> \<omega>"
  shows "\<exists>p\<in>\<omega>. p0 \<le> p \<and> (\<exists>j\<in>\<omega>. elt(y,p) \<in> block(ends(x),j) \<and> elt(y,succ(p)) \<in> block(ends(x),j))"
proof (rule ccontr)
  assume no: "\<not> (\<exists>p\<in>\<omega>. p0 \<le> p \<and> (\<exists>j\<in>\<omega>. elt(y,p) \<in> block(ends(x),j) \<and> elt(y,succ(p)) \<in> block(ends(x),j)))"
  let ?f = "ends(x)"
  let ?J = "\<lambda>p. block_index(?f, elt(y,p))"
  have f: "normalized(?f)" using x by (rule ends_normalized)
  have yi: "y \<in> infinite_subsets(\<omega>)" and often: "\<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(y,n) \<le> x`n"
    using y by (simp_all add: D_def)
  note yw = elt_nat [OF yi]
  note J = block_index_props [OF f yw]
  have up: "?J(p) < ?J(succ(p))" if p: "p \<in> \<omega>" and p0p: "p0 \<le> p" for p
  proof -
    note sp = nat_succI [OF p]
    have less: "elt(y,p) < elt(y,succ(p))" using yi p by (rule omega.elt_less)
    have "\<not> ?J(succ(p)) \<le> ?J(p)"
    proof
      assume "?J(succ(p)) \<le> ?J(p)"
      then show False
      proof (rule leE)
        assume "?J(succ(p)) < ?J(p)"
        then have "?f`succ(?J(succ(p))) \<le> ?f`?J(p)" using J(1) [OF p] by (intro norm_le [OF f] succ_leI)
        also have "?f`?J(p) \<le> elt(y,p)" by (rule J(2) [OF p])
        also note less
        also have "elt(y,succ(p)) < ?f`succ(?J(succ(p)))" by (rule J(3) [OF sp])
        finally show False by (rule lt_irrefl)
      next
        assume e: "?J(succ(p)) = ?J(p)"
        have "elt(y,p) \<in> block(?f, ?J(p))" using yw [OF p] J(2,3) [OF p] by (simp add: block_def)
        moreover have "elt(y,succ(p)) \<in> block(?f, ?J(p))"
          using yw [OF sp] J(2,3) [OF sp] unfolding e by (simp add: block_def)
        ultimately show False using no p p0p J(1) [OF p] by blast
      qed
    qed
    then show ?thesis using J(1) [OF p] J(1) [OF sp] by (simp add: not_le_iff_lt nat_into_Ord)
  qed
  have grow: "i \<le> ?J(p0 #+ i)" if "i \<in> \<omega>" for i
    using that
  proof (induct i rule: nat_induct)
    case 0 show ?case using J(1) [of "p0 #+ 0"] by (simp add: nat_0_le)
  next
    case (succ i)
    have "?J(p0 #+ i) < ?J(succ(p0 #+ i))" using p0 by (intro up add_le_self) simp_all
    with succ(2) have "i < ?J(succ(p0 #+ i))" by (rule lt_trans1)
    then have "succ(i) \<le> ?J(succ(p0 #+ i))" by (rule succ_leI)
    then show ?case by simp
  qed
  have "succ(succ(p0 #+ p0)) \<in> \<omega>" by simp
  from bspec [OF often this] obtain n where n: "n \<in> \<omega>" and big: "succ(succ(p0 #+ p0)) \<le> n"
    and le: "elt(y,n) \<le> x`n" by blast
  have "p0 \<le> p0 #+ p0" using p0 by (rule add_le_self)
  also have "p0 #+ p0 < n" by (rule succ_leE [OF leI [OF succ_leE [OF big]]])
  finally have "p0 < n" .
  from less_imp_succ_add [OF this n] obtain i where i: "i \<in> \<omega>" and ni: "n = succ(p0 #+ i)" ..
  have "p0 #+ succ(p0) \<le> p0 #+ i" using big unfolding ni by simp
  then have "succ(p0) \<le> i" using nat_succI [OF p0] i by (rule add_le_elim1)
  then have pi: "p0 < i" by (rule succ_leE)
  have "?f`succ(i) \<le> ?f`?J(p0 #+ succ(i))"
    using grow [OF nat_succI [OF i]] J(1) [of "p0 #+ succ(i)"] by (intro norm_le [OF f]) simp_all
  also have "?f`?J(p0 #+ succ(i)) \<le> elt(y, p0 #+ succ(i))" by (rule J(2)) simp
  finally have "x`succ(i #+ i) \<le> elt(y,n)" unfolding ends_succ [OF i] by (simp add: ni)
  then have "x`succ(i #+ i) \<le> x`n" using le by (rule le_trans)
  moreover have "x`n < x`succ(i #+ i)"
  proof (rule incD(2) [OF x n])
    show "succ(i #+ i) \<in> \<omega>" by simp
    have "p0 #+ i < i #+ i" using pi i by (rule add_lt_mono1)
    then show "n < succ(i #+ i)" unfolding ni by simp
  qed
  ultimately show False by (blast dest: le_imp_not_lt)
qed

subsection \<open>Marks\<close>

text \<open>The number of points of \<open>y\<close> in the first interval that \<open>y\<close> meets. The set \<open>y\<close> is marked if this number
  is even. Here \<open>f = ends(x)\<close>, or any other partition of \<open>\<omega>\<close> into intervals \<open>[f(j), f(j+1))\<close>.\<close>

definition points :: "[i,i] \<Rightarrow> i"
  where "points(f,y) \<equiv> |y \<inter> block(f, first_block(f,y))|"

definition marked :: "[i,i] \<Rightarrow> o"
  where "marked(f,y) \<equiv> points(f,y) mod 2 = 0"

text \<open>The number of shifts to the next mark, and the color of \<open>y\<close>: 2 if \<open>y\<close> is marked, and otherwise the
  parity of the number of shifts to the next mark\<close>

definition next_mark :: "[i,i] \<Rightarrow> i"
  where "next_mark(f,y) \<equiv> \<mu> h. marked(f, S^h (y))"

definition tone :: "[i,i] \<Rightarrow> i"
  where "tone(f,y) \<equiv> if marked(f,y) then 2 else next_mark(f,y) mod 2"

lemma mod_2_in: "n mod 2 \<in> 2"
proof -
  have "n mod 2 < 2" by (rule mod_less_divisor) simp_all
  then show ?thesis by (rule ltD)
qed

lemma tone_in: "tone(f,y) \<in> 3"
  using mod_2_in [of "next_mark(f,y)"] by (auto simp: tone_def)

lemma parity_step: assumes n: "n \<in> \<omega>" shows "succ(n) mod 2 \<noteq> n mod 2"
proof -
  have e: "succ(n) mod 2 = (if succ(n mod 2) = 2 then 0 else succ(n mod 2))" using n by (simp add: mod_succ)
  from mod_2_in [of n] consider "n mod 2 = 0" | "n mod 2 = 1" by blast
  then show ?thesis unfolding e by cases simp_all
qed

lemma card_ge_1: assumes A: "Finite(A)" and a: "a \<in> A" shows "|A| \<noteq> 0"
  using Finite_imp_succ_cardinal_Diff [OF assms] by auto

lemma card_ge_2:
  assumes A: "Finite(A)" and a: "a \<in> A" and b: "b \<in> A" and ab: "a \<noteq> b" shows "1 < |A|"
proof -
  have F: "Finite(A - {a})" using A by (rule Finite_Diff)
  have e: "succ(|A - {a}|) = |A|" using A a by (rule Finite_imp_succ_cardinal_Diff)
  have "|A - {a}| \<in> \<omega>" using F by simp
  moreover have "|A - {a}| \<noteq> 0" using F by (rule card_ge_1 [where a = b]) (use b ab in blast)
  ultimately have "0 < |A - {a}|" by (intro Ord_0_lt nat_into_Ord)
  then have "succ(0) < succ(|A - {a}|)" by simp
  then show ?thesis unfolding e .
qed

lemma nat_gt_1: assumes n: "n \<in> \<omega>" and n0: "n \<noteq> 0" and n1: "n \<noteq> 1" shows "1 < n"
proof -
  from n n0 obtain m where m: "m \<in> \<omega>" and nm: "n = succ(m)" by (blast elim: natE)
  have "m \<noteq> 0" using n1 nm by auto
  with m have "0 < m" by (intro Ord_0_lt nat_into_Ord)
  then show ?thesis unfolding nm by simp
qed

context
  fixes f :: i
  assumes f: "normalized(f)"
begin

lemma points_props:
  assumes y: "y \<in> infinite_subsets(\<omega>)"
  shows "points(f,y) \<in> \<omega>" "points(f,y) \<noteq> 0"
    "1 < points(f,y) \<Longrightarrow> points(f,y) = succ(points(f,S(y)))"
proof -
  have fin: "Finite(y \<inter> block(f, first_block(f,y)))" if "y \<in> infinite_subsets(\<omega>)" for y
    using f first_block_props(1) [OF f that] by (rule finite_block)
  have w: "points(f,y) \<in> \<omega>" if "y \<in> infinite_subsets(\<omega>)" for y using fin [OF that] by (simp add: points_def)
  have n0: "points(f,y) \<noteq> 0" if "y \<in> infinite_subsets(\<omega>)" for y
    unfolding points_def using fin [OF that] first_block_props(2) [OF f that] by (rule card_ge_1)
  show "points(f,y) \<in> \<omega>" "points(f,y) \<noteq> 0" using w [OF y] n0 [OF y] .
  assume big: "1 < points(f,y)"
  have cd: "count_down(f,y) = points(f,y) #- 1" for y by (simp add: count_down_def points_def)
  from less_imp_succ_add [OF big w [OF y]] obtain m where m: "m \<in> \<omega>" and "points(f,y) = succ(1 #+ m)" ..
  then have pm: "points(f,y) = succ(succ(m))" by simp
  have "count_down(f,y) \<noteq> 0" unfolding cd pm using m by simp
  from count_down_S [OF f y this] have "points(f,S(y)) #- 1 = m" unfolding cd pm using m by simp
  moreover from n0 [OF omega.S_in [OF y]] w [OF omega.S_in [OF y]]
  obtain l where "l \<in> \<omega>" "points(f,S(y)) = succ(l)" by (blast elim: natE)
  ultimately show "points(f,y) = succ(points(f,S(y)))" unfolding pm by simp
qed

text \<open>No two consecutive tails are marked.\<close>

lemma marked_S: assumes y: "y \<in> infinite_subsets(\<omega>)" and m: "marked(f,y)" shows "\<not> marked(f,S(y))"
proof -
  have "points(f,y) \<noteq> 1" using m by (auto simp: marked_def)
  with points_props(1,2) [OF y] have "1 < points(f,y)" by (rule nat_gt_1)
  then have e: "points(f,y) = succ(points(f,S(y)))" by (rule points_props(3) [OF y])
  have "succ(points(f,S(y))) mod 2 \<noteq> points(f,S(y)) mod 2"
    using points_props(1) [OF omega.S_in [OF y]] by (rule parity_step)
  then show ?thesis using m unfolding marked_def e by auto
qed

text \<open>If the first interval contains at least two points of \<open>y\<close>, then \<open>y\<close> or \<open>S(y)\<close> is marked.\<close>

lemma marked_soon:
  assumes y: "y \<in> infinite_subsets(\<omega>)" and big: "1 < points(f,y)" shows "marked(f,y) \<or> marked(f,S(y))"
proof -
  let ?n = "points(f,S(y))"
  have e: "points(f,y) = succ(?n)" using big by (rule points_props(3) [OF y])
  have ne: "succ(?n) mod 2 \<noteq> ?n mod 2" using points_props(1) [OF omega.S_in [OF y]] by (rule parity_step)
  have "succ(?n) mod 2 \<in> 2" "?n mod 2 \<in> 2" by (rule mod_2_in)+
  with ne show ?thesis unfolding marked_def e by auto
qed

text \<open>So the coloring is proper wherever there is a mark ahead.\<close>

lemma next_mark_S:
  assumes no: "\<not> marked(f,y)" and h: "h \<in> \<omega>" and m: "marked(f, S^h (S(y)))"
  shows "next_mark(f,S(y)) \<in> \<omega>" "next_mark(f,y) = succ(next_mark(f,S(y)))"
proof -
  let ?w = "next_mark(f,S(y))"
  have shift: "S^n (S(y)) = S^(succ(n)) (y)" if "n \<in> \<omega>" for n using iterates_commute [OF that, of S y] by simp
  have "?w \<le> h" unfolding next_mark_def
    using m nat_into_Ord [OF h] by (rule Least_le [where P = "\<lambda>h. marked(f, S^h (S(y)))"])
  then show w: "?w \<in> \<omega>" using h by (rule le_in_nat)
  have mw: "marked(f, S^(?w) (S(y)))" unfolding next_mark_def
    using m nat_into_Ord [OF h] by (rule LeastI [where P = "\<lambda>h. marked(f, S^h (S(y)))"])
  show "next_mark(f,y) = succ(?w)" unfolding next_mark_def [of f y]
  proof (rule Least_equality)
    show "marked(f, S^(succ(?w)) (y))" using mw unfolding shift [OF w] .
    show "Ord(succ(?w))" using w by (simp add: nat_into_Ord)
    fix x assume x: "x < succ(?w)"
    then have xw: "x \<in> \<omega>" using nat_succI [OF w] by (rule lt_nat_in_nat)
    show "\<not> marked(f, S^x (y))"
    proof (cases "x = 0")
      case True then show ?thesis using no by simp
    next
      case False
      with xw obtain z where z: "z \<in> \<omega>" and xz: "x = succ(z)" by (blast elim: natE)
      have less: "z < ?w" using x unfolding xz by simp
      show ?thesis
      proof
        assume "marked(f, S^x (y))"
        then have "marked(f, S^z (S(y)))" unfolding shift [OF z] xz .
        then show False using less unfolding next_mark_def
          by (rule less_LeastE [where P = "\<lambda>h. marked(f, S^h (S(y)))"])
      qed
    qed
  qed
qed

lemma tone_ne:
  assumes y: "y \<in> infinite_subsets(\<omega>)" and h: "h \<in> \<omega>" and m: "marked(f, S^h (S(y)))"
  shows "tone(f,y) \<noteq> tone(f,S(y))"
proof (cases "marked(f,y)")
  case True
  then have "tone(f,y) = 2" "tone(f,S(y)) = next_mark(f,S(y)) mod 2" using marked_S [OF y True] by (simp_all add: tone_def)
  then show ?thesis using in_2_ne [OF mod_2_in, THEN not_sym] by simp
next
  case False
  note w = next_mark_S [OF False h m]
  have ty: "tone(f,y) = succ(next_mark(f,S(y))) mod 2" using False by (simp add: tone_def w(2))
  show ?thesis
  proof (cases "marked(f,S(y))")
    case True
    then have "tone(f,S(y)) = 2" by (simp add: tone_def)
    then show ?thesis unfolding ty using in_2_ne [OF mod_2_in] by simp
  next
    case False
    then have "tone(f,S(y)) = next_mark(f,S(y)) mod 2" by (simp add: tone_def)
    then show ?thesis unfolding ty using parity_step [OF w(1)] by simp
  qed
qed

end

subsection \<open>The coloring on D(x)\<close>

lemma in_block: "normalized(f) \<Longrightarrow> j \<in> \<omega> \<Longrightarrow> m \<in> block(f,j) \<Longrightarrow> block_index(f,m) = j"
  by (rule block_index_eq) (simp_all add: block_def)

text \<open>If \<open>y \<in> D(x)\<close>, there are marks arbitrarily far along the orbit of \<open>y\<close>.\<close>

lemma marks_ahead:
  assumes x: "increasing(x)" and y: "y \<in> D(x)" and p0: "p0 \<in> \<omega>"
  shows "\<exists>h\<in>\<omega>. p0 \<le> h \<and> marked(ends(x), S^h (y))"
proof -
  let ?f = "ends(x)"
  have f: "normalized(?f)" using x by (rule ends_normalized)
  have yi: "y \<in> infinite_subsets(\<omega>)" using y by (simp add: D_def)
  from two_in_an_interval [OF x y p0] obtain p j where p: "p \<in> \<omega>" and pp: "p0 \<le> p" and j: "j \<in> \<omega>"
    and 1: "elt(y,p) \<in> block(?f,j)" and 2: "elt(y,succ(p)) \<in> block(?f,j)" by blast
  let ?z = "S^p (y)"
  have z: "?z \<in> infinite_subsets(\<omega>)" using p yi by (rule omega.iter_in)
  have "minimum(?z) \<in> block(?f,j)" using 1 unfolding elt_def .
  with f j have i1: "block_index(?f, minimum(?z)) = j" by (rule in_block)
  have "minimum(?z) \<in> block(?f, first_block(?f,?z))" using first_block_props(2) [OF f z] ..
  with f first_block_props(1) [OF f z] have i2: "block_index(?f, minimum(?z)) = first_block(?f,?z)"
    by (rule in_block)
  have same: "first_block(?f,?z) = j" using i2 [symmetric] i1 by (rule trans)
  have "1 < |?z \<inter> block(?f,j)|"
  proof (rule card_ge_2)
    show "Finite(?z \<inter> block(?f,j))" using f j by (rule finite_block)
    show "elt(y,p) \<in> ?z \<inter> block(?f,j)" using omega.elt_in(1) [OF yi p] 1 ..
    have "elt(y,succ(p)) \<in> S^(succ(p)) (y)" using yi nat_succI [OF p] by (rule omega.elt_in(1))
    then have "elt(y,succ(p)) \<in> ?z" using p S_subset [of ?z] by auto
    then show "elt(y,succ(p)) \<in> ?z \<inter> block(?f,j)" using 2 ..
    show "elt(y,p) \<noteq> elt(y,succ(p))" using omega.elt_less [OF yi p] by (auto elim: lt_irrefl)
  qed
  then have "1 < points(?f,?z)" unfolding points_def same .
  with f z have "marked(?f,?z) \<or> marked(?f,S(?z))" by (rule marked_soon)
  then show ?thesis
  proof
    assume "marked(?f,?z)" then show ?thesis using p pp by blast
  next
    assume "marked(?f,S(?z))"
    then have "marked(?f, S^(succ(p)) (y))" using p by simp
    moreover have "p0 \<le> succ(p)" using pp by (rule leI)
    ultimately show ?thesis using nat_succI [OF p] by blast
  qed
qed

text \<open>Lemma 4.5 of Todorcevic and Vidnyanszky (the paper's [33]), in ZF: the shift graph on \<open>D(x)\<close> has a proper coloring
  with three colors, given uniformly in \<open>x\<close>. (\<open>S(y)\<close> need not be in \<open>D(x)\<close>. The colors of \<open>y\<close> and \<open>S(y)\<close>
  are different in any case.)\<close>

theorem three_colors_on_D:
  assumes x: "increasing(x)" and y: "y \<in> D(x)" shows "tone(ends(x),y) \<noteq> tone(ends(x),S(y))"
proof -
  have f: "normalized(ends(x))" using x by (rule ends_normalized)
  have yi: "y \<in> infinite_subsets(\<omega>)" using y by (simp add: D_def)
  from marks_ahead [OF x y nat_1I] obtain h where h: "h \<in> \<omega>" and h1: "1 \<le> h"
    and m: "marked(ends(x), S^h (y))" by blast
  from h1 have "h \<noteq> 0" by auto
  with h obtain l where l: "l \<in> \<omega>" and hl: "h = succ(l)" by (blast elim: natE)
  have "marked(ends(x), S^l (S(y)))" using m unfolding hl using iterates_commute [OF l, of S y] l by simp
  with f yi l show ?thesis by (rule tone_ne)
qed

subsection \<open>The choice of x\<close>

text \<open>Let \<open>y\<close> be infinite. A function \<open>x\<close> is good for \<open>y\<close> if every tail of \<open>y\<close> is in \<open>D(x)\<close>. Some function
  \<open>f_\<xi>\<close> from the proof of Lemma 3.1 is good for \<open>y\<close>, and the same functions are good for \<open>S(y)\<close>. (\<open>f_\<xi>\<close> is
  \<open>norm(h)\<close>, where \<open>h\<close> is a member of the given family.)\<close>

definition good :: "[i,i] \<Rightarrow> o"
  where "good(x,y) \<equiv> \<forall>j\<in>\<omega>. S^j (y) \<in> D(x)"

lemma norm_increasing: "h \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> increasing(norm(h))"
  using norm_normalized [of h] by (simp add: normalized_def increasing_def)

lemma elt_iter: assumes j: "j \<in> \<omega>" and n: "n \<in> \<omega>" shows "elt(S^j (y), n) = elt(y, j #+ n)"
proof -
  have "S^n ((S^j (y))) = S^(j #+ n) (y)" using n
  proof (induct n rule: nat_induct)
    case 0 show ?case using j by simp
  next
    case (succ n) then show ?case by simp
  qed
  then show ?thesis by (simp add: elt_def)
qed

lemma elt_le: assumes y: "y \<in> infinite_subsets(\<omega>)" and mn: "m \<le> n" and n: "n \<in> \<omega>" shows "elt(y,m) \<le> elt(y,n)"
  using mn
proof (rule leE)
  assume "m < n" then show ?thesis using omega.elt_mono [OF y _ n] by (blast intro: leI)
next
  assume "m = n" then show ?thesis using elt_nat [OF y n] by simp
qed

lemma some_good:
  assumes F: "unbounded_family(F)" and y: "y \<in> infinite_subsets(\<omega>)" shows "\<exists>h\<in>F. good(norm(h), y)"
proof -
  let ?z = "\<lambda>n\<in>\<omega>. elt(y, n #+ n)"
  have z: "?z \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) (rule elt_nat [OF y], simp)
  have Fw: "F \<subseteq> \<omega> \<rightarrow> \<omega>" and "\<not> (\<forall>h\<in>F. h \<le>\<^sup>* ?z)" using F z unfolding unbounded_family_def by blast+
  then obtain h where h: "h \<in> F" and nle: "\<not> h \<le>\<^sup>* ?z" by blast
  have hw: "h \<in> \<omega> \<rightarrow> \<omega>" using Fw h by blast
  let ?x = "norm(h)"
  have xw: "?x`n \<in> \<omega>" if "n \<in> \<omega>" for n using norm_increasing [OF hw] that by (rule incD(1))
  have "\<not> ?x \<le>\<^sup>* ?z" using eventually_le_trans [OF le_norm [OF hw]] nle by blast
  then have often: "\<exists>n\<in>\<omega>. m \<le> n \<and> elt(y, n #+ n) < ?x`n" if m: "m \<in> \<omega>" for m
  proof -
    from \<open>\<not> ?x \<le>\<^sup>* ?z\<close> m obtain n where n: "n \<in> \<omega>" and mn: "m \<le> n" and "\<not> ?x`n \<le> ?z`n"
      unfolding eventually_le_def by blast
    then have "\<not> ?x`n \<le> elt(y, n #+ n)" by simp
    then have "elt(y, n #+ n) < ?x`n" using xw [OF n] elt_nat [OF y, of "n #+ n"]
      by (simp add: not_le_iff_lt nat_into_Ord)
    then show ?thesis using n mn by blast
  qed
  have "good(?x, y)" unfolding good_def
  proof
    fix j assume j: "j \<in> \<omega>"
    have "\<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(S^j (y), n) \<le> ?x`n"
    proof
      fix k assume k: "k \<in> \<omega>"
      from often [OF Un_nat_type [OF j k]] obtain n where n: "n \<in> \<omega>" and jk: "j \<union> k \<le> n"
        and less: "elt(y, n #+ n) < ?x`n" by blast
      have jn: "j \<le> n" and kn: "k \<le> n" using jk Un_upper1_le [of j k] Un_upper2_le [of j k] j k
        by (blast intro: le_trans nat_into_Ord)+
      have "j #+ n \<le> n #+ n" using jn n by (rule add_le_mono1)
      then have "elt(y, j #+ n) \<le> elt(y, n #+ n)" using y by (intro elt_le) simp_all
      then have "elt(S^j (y), n) \<le> ?x`n" unfolding elt_iter [OF j n] using leI [OF less] by (rule le_trans)
      with n kn show "\<exists>n\<in>\<omega>. k \<le> n \<and> elt(S^j (y), n) \<le> ?x`n" by blast
    qed
    then show "S^j (y) \<in> D(?x)" using omega.iter_in [OF j y] by (simp add: D_def)
  qed
  then show ?thesis using h ..
qed

text \<open>If \<open>S(y) \<in> D(x)\<close>, then \<open>y \<in> D(x)\<close>, since \<open>y(n) \<le> y(n+1)\<close>.\<close>

lemma good_S: assumes y: "y \<in> infinite_subsets(\<omega>)" shows "good(x, S(y)) \<longleftrightarrow> good(x,y)"
proof
  have shift: "S^n (S(y)) = S^(succ(n)) (y)" if "n \<in> \<omega>" for n using iterates_commute [OF that, of S y] by simp
  show "good(x, S(y))" if "good(x,y)"
    unfolding good_def
  proof
    fix j assume j: "j \<in> \<omega>"
    show "S^j (S(y)) \<in> D(x)" unfolding shift [OF j] using that nat_succI [OF j] unfolding good_def ..
  qed
  assume g: "good(x, S(y))"
  show "good(x,y)" unfolding good_def
  proof
    fix j assume j: "j \<in> \<omega>"
    show "S^j (y) \<in> D(x)"
    proof (cases "j = 0")
      case True
      have "S^0 (S(y)) \<in> D(x)" using g nat_0I unfolding good_def ..
      then have often: "\<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(S(y),n) \<le> x`n" by (simp add: D_def)
      have "\<forall>k\<in>\<omega>. \<exists>n\<in>\<omega>. k \<le> n \<and> elt(y,n) \<le> x`n"
      proof
        fix k assume "k \<in> \<omega>"
        with often obtain n where n: "n \<in> \<omega>" and kn: "k \<le> n" and le: "elt(S(y),n) \<le> x`n" by blast
        have "elt(y,n) \<le> elt(y,succ(n))" using omega.elt_less [OF y n] by (rule leI)
        also have "elt(y,succ(n)) \<le> x`n" using le unfolding omega.elt_S [OF n] .
        finally show "\<exists>n\<in>\<omega>. k \<le> n \<and> elt(y,n) \<le> x`n" using n kn by blast
      qed
      then show ?thesis unfolding True using y by (simp add: D_def)
    next
      case False
      with j obtain l where l: "l \<in> \<omega>" and jl: "j = succ(l)" by (blast elim: natE)
      show ?thesis unfolding jl shift [OF l, symmetric] using g l unfolding good_def ..
    qed
  qed
qed

text \<open>The first good function in the well-order of the family\<close>

definition pick :: "[i,i,i] \<Rightarrow> i"
  where "pick(F,R,y) \<equiv> norm(THE h. first(h, {h \<in> F. good(norm(h), y)}, R))"

theorem three_colors_again:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)" shows "colorable([\<omega>]\<^sup>\<omega>, 3)"
proof -
  let ?I = "infinite_subsets(\<omega>)"
  let ?c = "\<lambda>y\<in>?I. tone(ends(pick(F,R,y)), y)"
  have pick: "increasing(pick(F,R,y)) \<and> good(pick(F,R,y), y)" if y: "y \<in> ?I" for y
  proof -
    let ?X = "{h \<in> F. good(norm(h), y)}"
    have "?X \<noteq> 0" using some_good [OF F y] by blast
    then have m: "(THE h. first(h, ?X, R)) \<in> ?X" by (intro the_first_in [OF wo]) blast+
    then have "(THE h. first(h, ?X, R)) \<in> \<omega> \<rightarrow> \<omega>" using F unfolding unbounded_family_def by blast
    then show ?thesis using CollectD2 [OF m] norm_increasing unfolding pick_def by blast
  qed
  have same: "pick(F,R,S(y)) = pick(F,R,y)" if y: "y \<in> ?I" for y
    unfolding pick_def by (simp add: good_S [OF y])
  have "?c \<in> ?I \<rightarrow> 3" by (rule lam_type) (rule tone_in)
  moreover have "?c`y \<noteq> ?c`(S(y))" if y: "y \<in> ?I" for y
  proof -
    from pick [OF y] have x: "increasing(pick(F,R,y))" and "S^0 (y) \<in> D(pick(F,R,y))"
      unfolding good_def by blast+
    then have "y \<in> D(pick(F,R,y))" by simp
    with x have "tone(ends(pick(F,R,y)), y) \<noteq> tone(ends(pick(F,R,y)), S(y))" by (rule three_colors_on_D)
    then show ?thesis using y omega.S_in [OF y] by (simp add: same)
  qed
  ultimately show ?thesis unfolding colorable_def omega_sets by blast
qed

section \<open>Shani's graph\<close>

text \<open>
  The graph on all subsets of \<open>\<omega>\<close> that joins each nonempty set \<open>a\<close> to \<open>S(a)\<close>. A proper coloring of the
  infinite sets extends to a proper coloring of all the sets: color the finite ones by the parity of
  their size. No edge joins a finite set to an infinite one.
\<close>

lemma color_finite_sets:
  assumes k: "2 \<subseteq> k" and c: "c \<in> infinite_subsets(\<omega>) \<rightarrow> k" and proper: "proper_coloring(\<omega>,c)"
  shows "\<exists>e \<in> Pow(\<omega>) \<rightarrow> k. (\<forall>a \<in> Pow(\<omega>). a \<noteq> 0 \<longrightarrow> e`a \<noteq> e`(S(a))) \<and> (\<forall>a \<in> infinite_subsets(\<omega>). e`a = c`a)"
proof -
  let ?e = "\<lambda>a\<in>Pow(\<omega>). if Finite(a) then |a| mod 2 else c`a"
  have inf: "a \<in> infinite_subsets(\<omega>)" if "a \<in> Pow(\<omega>)" "\<not> Finite(a)" for a
    using that by (simp add: infinite_subsets_def)
  have "?e \<in> Pow(\<omega>) \<rightarrow> k"
  proof (rule lam_type)
    fix a assume "a \<in> Pow(\<omega>)"
    then show "(if Finite(a) then |a| mod 2 else c`a) \<in> k"
      using subsetD [OF k mod_2_in] apply_type [OF c inf] by simp
  qed
  moreover have agree: "?e`a = c`a" if "a \<in> infinite_subsets(\<omega>)" for a
    using omega.infD' [OF that] by simp
  moreover have "?e`a \<noteq> ?e`(S(a))" if a: "a \<in> Pow(\<omega>)" and a0: "a \<noteq> 0" for a
  proof (cases "Finite(a)")
    case True
    from a0 obtain x where x: "x \<in> a" by blast
    then have "Ord(x)" using a by (blast intro: nat_into_Ord)
    with x have m: "minimum(a) \<in> a" unfolding minimum_def by (rule LeastI [where P = "\<lambda>x. x \<in> a"])
    have Sa: "S(a) \<in> Pow(\<omega>)" using a S_subset [of a] by blast
    have F: "Finite(S(a))" using S_subset True by (rule subset_Finite)
    have e: "succ(|S(a)|) = |a|" unfolding S_def using True m by (rule Finite_imp_succ_cardinal_Diff)
    have "|S(a)| \<in> \<omega>" using F by simp
    then have "|a| mod 2 \<noteq> |S(a)| mod 2" unfolding e [symmetric] by (rule parity_step)
    then show ?thesis using a Sa True F by simp
  next
    case False
    with a have ai: "a \<in> infinite_subsets(\<omega>)" by (rule inf)
    show ?thesis unfolding agree [OF ai] agree [OF omega.S_in [OF ai]]
      using proper ai unfolding proper_coloring_def ..
  qed
  ultimately show ?thesis by blast
qed

text \<open>
  In ZF, if there is a well-orderable unbounded family of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close>, then this graph has a
  proper coloring with three colors in which every finite proper word occurs infinitely often on the
  forward orbit of each infinite set.
\<close>

theorem Shani_graph:
  assumes wo: "well_ord(F,R)" and F: "unbounded_family(F)"
  shows "\<exists>c \<in> Pow(\<omega>) \<rightarrow> 3. (\<forall>a \<in> Pow(\<omega>). a \<noteq> 0 \<longrightarrow> c`a \<noteq> c`(S(a))) \<and>
           (\<forall>a \<in> infinite_subsets(\<omega>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> 3. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"
proof -
  from Corollary_3_2_omega [OF wo F three_le] obtain c0 where c0: "c0 \<in> infinite_subsets(\<omega>) \<rightarrow> 3"
    and proper: "proper_coloring(\<omega>,c0)"
    and words: "\<forall>a \<in> infinite_subsets(\<omega>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> 3. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c0`(S^(j #+ i) (a)) = s`i))"
    by (elim bexE conjE)
  have "2 \<subseteq> 3" by blast
  from color_finite_sets [OF this c0 proper] obtain c where c: "c \<in> Pow(\<omega>) \<rightarrow> 3"
    and all: "\<forall>a \<in> Pow(\<omega>). a \<noteq> 0 \<longrightarrow> c`a \<noteq> c`(S(a))" and agree: "\<forall>a \<in> infinite_subsets(\<omega>). c`a = c0`a"
    by (elim bexE conjE)
  have shown: "\<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)"
    if a: "a \<in> infinite_subsets(\<omega>)" and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> 3" and w: "proper_word(n,s)"
      and q: "q \<in> \<omega>" for a n s q
  proof -
    from bspec [OF mp [OF bspec [OF bspec [OF bspec [OF words a] n] s] w] q]
    obtain j where j: "j \<in> \<omega>" and qj: "q \<le> j" and v: "\<forall>i\<in>n. c0`(S^(j #+ i) (a)) = s`i" by blast
    have "c`(S^(j #+ i) (a)) = c0`(S^(j #+ i) (a))" for i
      using agree omega.iter_in [OF _ a, of "j #+ i"] by simp
    with v have "\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i" by simp
    with j qj show ?thesis by blast
  qed
  show ?thesis
  proof (rule bexI [OF _ c], intro conjI ballI impI)
    fix a assume "a \<in> Pow(\<omega>)" "a \<noteq> 0"
    then show "c`a \<noteq> c`(S(a))" using all by blast
  next
    fix a n s q
    assume "a \<in> infinite_subsets(\<omega>)" "n \<in> \<omega>" "s \<in> n \<rightarrow> 3" "proper_word(n,s)" "q \<in> \<omega>"
    then show "\<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)" by (rule shown)
  qed
qed

end
