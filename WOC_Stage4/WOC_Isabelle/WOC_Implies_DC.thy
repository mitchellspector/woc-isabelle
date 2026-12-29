theory WOC_Implies_DC
  imports Corollary_5_6
begin

text \<open>
  Jensen's theorem that WOC implies DC, following the proof recalled in Section 5 of Mitchell
  Spector, "The Incompatibility of Infinite-Exponent Partition Relations with Well-Ordered Choice"
  (Hexagon 2612.06433). The paper cites it from Jech, "The Axiom of Choice", Theorem 8.2.

  The result is the theorem \<open>WOC_implies_DC\<close> at the end of the file. WOC is defined in
  Theorem_A_from_Cover.thy, and DC and the rank \<open>rk\<close> in Corollary_5_6.thy. Every step is proved,
  and the theories imported do not include the axiom of choice.

  The proof is by contradiction, as in the paper. Suppose DC fails for the relation \<open>R\<close> on \<open>A\<close>. On
  each well-orderable subset of \<open>A\<close> the relation is well-founded, so each point of the subset has a
  rank. By WOC, for each \<open>x \<in> A\<close> some well-orderable subset gives \<open>x\<close> the largest possible rank.
  These largest ranks go down along \<open>R\<close>, which cannot happen forever.
\<close>

section \<open>Well-orderable unions\<close>

lemma WOC_choice:
  assumes woc: "WOC" and \<eta>: "Ord(\<eta>)" and ne: "\<And>\<xi>. \<xi> \<in> \<eta> \<Longrightarrow> B(\<xi>) \<noteq> 0"
  shows "\<exists>g. \<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> B(\<xi>)"
proof -
  let ?B = "\<lambda>\<xi>\<in>\<eta>. B(\<xi>)"
  have "Ord(\<eta>) \<and> function(?B) \<and> domain(?B) = \<eta> \<and> (\<forall>\<xi>\<in>\<eta>. ?B`\<xi> \<noteq> 0)"
    using \<eta> ne by (simp add: function_lam)
  with woc have "\<exists>g. g \<in> (\<Prod>\<xi>\<in>\<eta>. ?B`\<xi>)" unfolding WOC_def by blast
  then obtain g where g: "g \<in> (\<Prod>\<xi>\<in>\<eta>. ?B`\<xi>)" ..
  have "\<forall>\<xi>\<in>\<eta>. g`\<xi> \<in> B(\<xi>)"
  proof
    fix \<xi> assume \<xi>: "\<xi> \<in> \<eta>"
    from apply_type [OF g \<xi>] show "g`\<xi> \<in> B(\<xi>)" using \<xi> by simp
  qed
  then show ?thesis ..
qed

text \<open>A union of sets \<open>W_\<beta>\<close>, for \<open>\<beta>\<close> below an ordinal, is well-orderable if a well-order of each
  \<open>W_\<beta>\<close> is given. Order the points first by the least \<open>\<beta>\<close> with \<open>u \<in> W_\<beta>\<close>, and then by \<open>W_\<beta>\<close>.\<close>

lemma union_well_orderable:
  assumes \<sigma>: "Ord(\<sigma>)" and wo: "\<And>\<beta>. \<beta> \<in> \<sigma> \<Longrightarrow> well_ord(W(\<beta>), s(\<beta>))"
  shows "\<exists>r. well_ord(\<Union>\<beta>\<in>\<sigma>. W(\<beta>), r)"
proof -
  let ?U = "\<Union>\<beta>\<in>\<sigma>. W(\<beta>)"
  let ?n = "\<lambda>u. \<mu> \<beta>. \<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>)"
  have n: "?n(u) \<in> \<sigma> \<and> u \<in> W(?n(u))" if "u \<in> ?U" for u
  proof -
    from that obtain \<beta> where \<beta>: "\<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>)" by blast
    then have "Ord(\<beta>)" using Ord_in_Ord [OF \<sigma>] by blast
    with \<beta> show ?thesis by (rule LeastI [where P = "\<lambda>\<beta>. \<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>)"])
  qed
  let ?\<rho> = "\<Union>\<beta>\<in>\<sigma>. ordertype(W(\<beta>), s(\<beta>))"
  have \<rho>: "Ord(?\<rho>)" using wo by (intro Ord_UN Ord_ordertype)
  let ?h = "\<lambda>u\<in>?U. \<langle>?n(u), ordermap(W(?n(u)), s(?n(u)))`u\<rangle>"
  have "?h \<in> inj(?U, \<sigma> \<times> ?\<rho>)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> ?U \<rightarrow> \<sigma> \<times> ?\<rho>"
    proof (rule lam_type)
      fix u assume u: "u \<in> ?U"
      from n [OF u] have a: "?n(u) \<in> \<sigma>" and b: "u \<in> W(?n(u))" by simp_all
      have "ordermap(W(?n(u)), s(?n(u)))`u \<in> ordertype(W(?n(u)), s(?n(u)))"
        using ordermap_type b by (rule apply_type)
      with a show "\<langle>?n(u), ordermap(W(?n(u)), s(?n(u)))`u\<rangle> \<in> \<sigma> \<times> ?\<rho>" by blast
    qed
    fix u v assume u: "u \<in> ?U" and v: "v \<in> ?U" and e: "?h`u = ?h`v"
    then have nn: "?n(u) = ?n(v)"
      and oo: "ordermap(W(?n(u)), s(?n(u)))`u = ordermap(W(?n(v)), s(?n(v)))`v" by simp_all
    have "ordermap(W(?n(v)), s(?n(v))) \<in> inj(W(?n(v)), ordertype(W(?n(v)), s(?n(v))))"
      using wo n [OF v] by (intro bij_is_inj ordermap_bij) blast
    moreover have "ordermap(W(?n(v)), s(?n(v)))`u = ordermap(W(?n(v)), s(?n(v)))`v" using oo unfolding nn .
    moreover have "u \<in> W(?n(v))" using n [OF u] unfolding nn by blast
    moreover have "v \<in> W(?n(v))" using n [OF v] by blast
    ultimately show "u = v" by (rule inj_apply_equality)
  qed
  then have "well_ord(?U, rvimage(?U, ?h, rmult(\<sigma>, Memrel(\<sigma>), ?\<rho>, Memrel(?\<rho>))))"
    using well_ord_rmult [OF well_ord_Memrel [OF \<sigma>] well_ord_Memrel [OF \<rho>]] by (rule well_ord_rvimage)
  then show ?thesis ..
qed

lemma cons_well_orderable:
  assumes s: "well_ord(W,s)" shows "\<exists>r. well_ord(cons(x,W), r)"
proof -
  have "\<exists>r. well_ord(\<Union>\<beta>\<in>2. if \<beta> = 0 then {x} else W, r)"
  proof (rule union_well_orderable [where s = "\<lambda>\<beta>. if \<beta> = 0 then 0 else s"])
    show "Ord(2)" by simp
    show "well_ord(if \<beta> = 0 then {x} else W, if \<beta> = 0 then 0 else s)" for \<beta>
      using s well_ord_unit [of x] by simp
  qed
  moreover have "(\<Union>\<beta>\<in>2. if \<beta> = 0 then {x} else W) = cons(x,W)" by (auto split: split_if_asm)
  ultimately show ?thesis by simp
qed

section \<open>The largest rank of a point\<close>

text \<open>Suppose that every \<open>x \<in> A\<close> has \<open>\<langle>x,y\<rangle> \<in> R\<close> for some \<open>y \<in> A\<close>, but there is no infinite sequence
  in \<open>A\<close> whose successive terms are related by \<open>R\<close>.\<close>

locale DC_fails =
  fixes A R :: i
  assumes woc: "WOC"
    and step: "x \<in> A \<Longrightarrow> \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R"
    and none: "\<not> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R)"
begin

text \<open>The relation on \<open>W\<close> in which \<open>y\<close> is below \<open>x\<close> if \<open>\<langle>x,y\<rangle> \<in> R\<close>\<close>

definition below :: "i \<Rightarrow> i"
  where "below(W) \<equiv> {p \<in> W \<times> W. \<langle>snd(p), fst(p)\<rangle> \<in> R}"

lemma below_iff: "\<langle>y,x\<rangle> \<in> below(W) \<longleftrightarrow> y \<in> W \<and> x \<in> W \<and> \<langle>x,y\<rangle> \<in> R"
  by (simp add: below_def)

lemma below_mono: "W \<subseteq> W' \<Longrightarrow> below(W) \<subseteq> below(W')"
  unfolding below_def by blast

text \<open>On a well-orderable subset this relation is well-founded. Otherwise we could repeatedly take
  the first point below the current one.\<close>

lemma wf_below: assumes W: "W \<subseteq> A" and s: "well_ord(W,s)" shows "wf(below(W))"
  unfolding wf_def
proof
  fix Z
  show "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> below(W) \<longrightarrow> y \<notin> Z)"
  proof (rule disjCI)
    assume no: "\<not> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> below(W) \<longrightarrow> y \<notin> Z)"
    show "Z = 0"
    proof (rule ccontr)
      assume "Z \<noteq> 0"
      then obtain z where z: "z \<in> Z" by blast
      let ?P = "\<lambda>x. {y \<in> W. y \<in> Z \<and> \<langle>x,y\<rangle> \<in> R}"
      let ?nx = "\<lambda>x. THE y. first(y, ?P(x), s)"
      have nx: "?nx(x) \<in> Z \<and> \<langle>x, ?nx(x)\<rangle> \<in> R \<and> x \<in> A" if x: "x \<in> Z" for x
      proof -
        from no x obtain y where y: "\<langle>y,x\<rangle> \<in> below(W)" "y \<in> Z" by blast
        then have "y \<in> ?P(x)" by (simp add: below_iff)
        then have "?P(x) \<noteq> 0" by blast
        then have "?nx(x) \<in> ?P(x)" by (intro the_first_in [OF s]) blast+
        moreover have "x \<in> A" using y(1) W by (auto simp: below_iff)
        ultimately show ?thesis by blast
      qed
      let ?g = "\<lambda>n. nat_rec(n, z, \<lambda>_ v. ?nx(v))"
      have g: "?g(n) \<in> Z" if "n \<in> \<omega>" for n
        using that by (induct n rule: nat_induct) (simp_all add: nat_rec_0 nat_rec_succ z nx)
      have "(\<lambda>n\<in>\<omega>. ?g(n)) \<in> \<omega> \<rightarrow> A" using nx [OF g] by (intro lam_type) blast
      moreover have "\<forall>n\<in>\<omega>. \<langle>(\<lambda>n\<in>\<omega>. ?g(n))`n, (\<lambda>n\<in>\<omega>. ?g(n))`succ(n)\<rangle> \<in> R"
        using nx [OF g] by (simp add: nat_rec_succ)
      ultimately show False using none by blast
    qed
  qed
qed

text \<open>The well-orderable subsets of \<open>A\<close> that contain \<open>x\<close>, and the supremum of the ranks of \<open>x\<close> in
  them\<close>

definition around :: "i \<Rightarrow> i"
  where "around(x) \<equiv> {W \<in> Pow(A). x \<in> W \<and> (\<exists>s. well_ord(W,s))}"

definition max_rank :: "i \<Rightarrow> i"
  where "max_rank(x) \<equiv> \<Union>W\<in>around(x). rk(below(W), x)"

lemma around_wf: "W \<in> around(x) \<Longrightarrow> wf(below(W))"
  using wf_below unfolding around_def by blast

lemma Ord_max_rank: "Ord(max_rank(x))"
  unfolding max_rank_def by (intro Ord_UN Ord_rk around_wf)

lemma le_max_rank: assumes W: "W \<in> around(x)" shows "rk(below(W), x) \<le> max_rank(x)"
proof (rule subset_imp_le [OF _ Ord_max_rank Ord_rk [OF around_wf [OF W]]])
  show "rk(below(W), x) \<subseteq> max_rank(x)" unfolding max_rank_def using W by blast
qed

text \<open>The supremum is attained. For each rank that occurs, WOC chooses a subset giving that rank,
  together with a well-order of it. In the union of the chosen subsets, the rank of \<open>x\<close> is the
  largest possible.\<close>

lemma max_rank_attained: assumes x: "x \<in> A" shows "\<exists>U\<in>around(x). max_rank(x) = rk(below(U), x)"
proof -
  let ?\<sigma> = "\<Union>W\<in>around(x). succ(rk(below(W), x))"
  have \<sigma>: "Ord(?\<sigma>)" by (intro Ord_UN Ord_succ Ord_rk around_wf)
  let ?hit = "\<lambda>\<beta>. \<exists>W\<in>around(x). rk(below(W), x) = \<beta>"
  let ?F = "\<lambda>\<beta>. {p \<in> Pow(A) \<times> Pow(A \<times> A). well_ord(fst(p), snd(p)) \<and>
    (?hit(\<beta>) \<longrightarrow> x \<in> fst(p) \<and> rk(below(fst(p)), x) = \<beta>)}"
  have "?F(\<beta>) \<noteq> 0" for \<beta>
  proof (cases "?hit(\<beta>)")
    case True
    then obtain W s where W: "W \<subseteq> A" "x \<in> W" and s: "well_ord(W,s)" and r: "rk(below(W), x) = \<beta>"
      unfolding around_def by blast
    have "well_ord(W, s \<inter> W \<times> W)" using s by (simp add: well_ord_Int_iff)
    then have "\<langle>W, s \<inter> W \<times> W\<rangle> \<in> ?F(\<beta>)" using W r by auto
    then show ?thesis by blast
  next
    case False
    then have "\<langle>0,0\<rangle> \<in> ?F(\<beta>)" by (simp add: well_ord_0)
    then show ?thesis by blast
  qed
  with woc \<sigma> have "\<exists>g. \<forall>\<beta>\<in>?\<sigma>. g`\<beta> \<in> ?F(\<beta>)" by (rule WOC_choice)
  then obtain g where g: "\<forall>\<beta>\<in>?\<sigma>. g`\<beta> \<in> ?F(\<beta>)" ..
  let ?U = "\<Union>\<beta>\<in>?\<sigma>. fst(g`\<beta>)"
  have gF: "g`\<beta> \<in> ?F(\<beta>)" if "\<beta> \<in> ?\<sigma>" for \<beta> using g that by (rule bspec)
  have wo: "well_ord(fst(g`\<beta>), snd(g`\<beta>))" if "\<beta> \<in> ?\<sigma>" for \<beta>
    using CollectD2 [OF gF [OF that]] by (rule conjunct1)
  have UA: "?U \<subseteq> A"
  proof (rule UN_least)
    fix \<beta> assume "\<beta> \<in> ?\<sigma>"
    from CollectD1 [OF gF [OF this]] show "fst(g`\<beta>) \<subseteq> A" by auto
  qed
  have top: "x \<in> ?U \<and> rk(below(W), x) \<le> rk(below(?U), x)" if W: "W \<in> around(x)" for W
  proof -
    let ?\<beta> = "rk(below(W), x)"
    have \<beta>: "?\<beta> \<in> ?\<sigma>" using W by blast
    have "?hit(?\<beta>)" using W by blast
    with conjunct2 [OF CollectD2 [OF gF [OF \<beta>]]] have h': "x \<in> fst(g`?\<beta>) \<and> rk(below(fst(g`?\<beta>)), x) = ?\<beta>" ..
    then have h: "x \<in> fst(g`?\<beta>)" "rk(below(fst(g`?\<beta>)), x) = ?\<beta>" by (rule conjunct1, rule conjunct2)
    have sub: "fst(g`?\<beta>) \<subseteq> ?U" using \<beta> by blast
    from \<sigma> wo have "\<exists>r. well_ord(?U, r)" by (rule union_well_orderable)
    then have "wf(below(?U))" using UA wf_below by blast
    then have "rk(below(fst(g`?\<beta>)), x) \<le> rk(below(?U), x)" using below_mono [OF sub] by (rule rk_mono)
    then show ?thesis unfolding h(2) using h(1) sub by blast
  qed
  have "{x} \<in> around(x)" unfolding around_def using x well_ord_unit [of x] by blast
  from top [OF this] have xU: "x \<in> ?U" ..
  from \<sigma> wo have "\<exists>r. well_ord(?U, r)" by (rule union_well_orderable)
  with UA xU have U: "?U \<in> around(x)" unfolding around_def by blast
  have "max_rank(x) = rk(below(?U), x)"
  proof (rule equalityI)
    show "max_rank(x) \<subseteq> rk(below(?U), x)" unfolding max_rank_def
      using top le_imp_subset by blast
    show "rk(below(?U), x) \<subseteq> max_rank(x)" by (rule le_imp_subset [OF le_max_rank [OF U]])
  qed
  with U show ?thesis by blast
qed

text \<open>The largest ranks go down along \<open>R\<close>. Take a subset that gives \<open>y\<close> its largest rank and add \<open>x\<close>
  to it.\<close>

lemma max_rank_less:
  assumes x: "x \<in> A" and y: "y \<in> A" and xy: "\<langle>x,y\<rangle> \<in> R" shows "max_rank(y) < max_rank(x)"
proof -
  from max_rank_attained [OF y] obtain U where U: "U \<in> around(y)" and m: "max_rank(y) = rk(below(U), y)" ..
  let ?W = "cons(x,U)"
  from U have UA: "U \<subseteq> A" and yU: "y \<in> U" and "\<exists>s. well_ord(U,s)" unfolding around_def by blast+
  then have "\<exists>r. well_ord(?W, r)" using cons_well_orderable by blast
  with UA x have W: "?W \<in> around(x)" unfolding around_def by blast
  have "max_rank(y) \<le> rk(below(?W), y)" unfolding m
    using around_wf [OF W] below_mono by (rule rk_mono) blast
  also have "rk(below(?W), y) < rk(below(?W), x)"
    using around_wf [OF W] by (rule rk_less) (simp add: below_iff yU xy)
  also have "rk(below(?W), x) \<le> max_rank(x)" using W by (rule le_max_rank)
  finally show ?thesis .
qed

lemma A_empty: "A = 0"
proof (rule ccontr)
  assume "A \<noteq> 0"
  then obtain a where a: "a \<in> A" by blast
  let ?m = "\<mu> \<alpha>. \<exists>x\<in>A. \<alpha> = max_rank(x)"
  have "\<exists>x\<in>A. max_rank(a) = max_rank(x)" using a by blast
  then have "\<exists>x\<in>A. ?m = max_rank(x)" using Ord_max_rank
    by (rule LeastI [where P = "\<lambda>\<alpha>. \<exists>x\<in>A. \<alpha> = max_rank(x)"])
  then obtain x where x: "x \<in> A" and m: "?m = max_rank(x)" ..
  from step [OF x] obtain y where y: "y \<in> A" and xy: "\<langle>x,y\<rangle> \<in> R" ..
  have "\<exists>x\<in>A. max_rank(y) = max_rank(x)" using y by blast
  moreover have "max_rank(y) < ?m" unfolding m using x y xy by (rule max_rank_less)
  ultimately show False by (rule less_LeastE [where P = "\<lambda>\<alpha>. \<exists>x\<in>A. \<alpha> = max_rank(x)"])
qed

end

section \<open>Jensen's theorem\<close>

theorem WOC_implies_DC:
  assumes woc: "WOC" shows "DC"
  unfolding DC_def
proof (intro allI impI)
  fix A R assume a: "A \<noteq> 0 \<and> (\<forall>x\<in>A. \<exists>y\<in>A. \<langle>x,y\<rangle> \<in> R)"
  show "\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R"
  proof (rule ccontr)
    assume none: "\<not> (\<exists>f \<in> \<omega> \<rightarrow> A. \<forall>n\<in>\<omega>. \<langle>f`n, f`succ(n)\<rangle> \<in> R)"
    interpret DC_fails A R using woc a none by unfold_locales blast+
    from a have "A \<noteq> 0" ..
    with A_empty show False by contradiction
  qed
qed

end
