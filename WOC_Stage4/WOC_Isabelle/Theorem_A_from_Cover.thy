theory Theorem_A_from_Cover
  imports Lemma_5_5
begin

text \<open>
  The decreasing-sequence part of the second (combinatorial) proof of Theorem A in Mitchell
  Spector, "The Incompatibility of Infinite-Exponent Partition Relations with Well-Ordered
  Choice" (Hexagon 2612.06433):

    In ZF + WOC, if some set X has a covering function, then there is a well-orderable unbounded
    family of functions from \<omega> to \<omega>.

  The result is the theorem \<open>Theorem_A_from_cover\<close> at the end of the file. Every step is proved,
  and the theories imported do not include the axiom of choice. The covering function itself comes
  from Corollary 5.6 of the paper, which is proved in Corollary_5_6.thy.

  Lemma_3_1.thy and Lemma_5_5.thy have to be in the same folder. A subset of Z, called S in the
  paper, is called P here, because S already stands for the shift in Lemma 3.1.
\<close>

section \<open>Well-ordered choice and covering functions\<close>

text \<open>
  WOC, well-ordered choice: for each ordinal \<open>\<eta>\<close>, every family \<open>\<langle>A`\<xi> : \<xi> \<in> \<eta>\<rangle>\<close> of nonempty sets
  has a choice function. (\<open>A`\<xi>\<close> is the value of the function \<open>A\<close> at \<open>\<xi>\<close>, and \<open>0\<close> is the empty set.)
\<close>

definition WOC :: o
  where "WOC \<equiv> \<forall>\<eta> A. Ord(\<eta>) \<and> function(A) \<and> domain(A) = \<eta> \<and> (\<forall>\<xi>\<in>\<eta>. A`\<xi> \<noteq> 0)
                  \<longrightarrow> (\<exists>g. g \<in> (\<Prod>\<xi>\<in>\<eta>. A`\<xi>))"

text \<open>
  A covering function on \<open>X\<close>, as in Corollary 5.6. For each \<open>u \<in> X\<close>, \<open>C`u\<close> is a subset of
  \<open>Z = X \<times> (\<omega> \<rightarrow> \<omega>)\<close> that is well-ordered by \<open>Q`u\<close>. Every well-orderable \<open>W \<subseteq> Z\<close> is contained in
  some \<open>C`u\<close>. (So \<open>X\<close> is not empty: take \<open>W = 0\<close>.)
\<close>

definition covering_function :: "[i,i,i] \<Rightarrow> o"
  where "covering_function(X,C,Q) \<equiv>
    (\<forall>u\<in>X. C`u \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(C`u, Q`u)) \<and>
    (\<forall>W. W \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>) \<and> (\<exists>r. well_ord(W,r)) \<longrightarrow> (\<exists>u\<in>X. W \<subseteq> C`u))"

text \<open>A set indexed by an ordinal is well-orderable, by first occurrences.\<close>

lemma image_of_ordinal_well_orderable:
  assumes \<xi>: "Ord(\<xi>)" shows "\<exists>r. well_ord({h(\<alpha>). \<alpha> \<in> \<xi>}, r)"
proof -
  let ?W = "{h(\<alpha>). \<alpha> \<in> \<xi>}"
  let ?least = "\<lambda>w\<in>?W. \<mu> \<alpha>. \<alpha> \<in> \<xi> \<and> h(\<alpha>) = w"
  have least: "?least`w \<in> \<xi> \<and> h(?least`w) = w" if w: "w \<in> ?W" for w
  proof -
    from w obtain \<alpha> where \<alpha>: "\<alpha> \<in> \<xi> \<and> h(\<alpha>) = w" by blast
    then have "Ord(\<alpha>)" using Ord_in_Ord [OF \<xi>] by blast
    with \<alpha> have "(\<mu> \<alpha>. \<alpha> \<in> \<xi> \<and> h(\<alpha>) = w) \<in> \<xi> \<and> h(\<mu> \<alpha>. \<alpha> \<in> \<xi> \<and> h(\<alpha>) = w) = w"
      by (rule LeastI [where P = "\<lambda>\<alpha>. \<alpha> \<in> \<xi> \<and> h(\<alpha>) = w"])
    then show ?thesis using w by simp
  qed
  have "?least \<in> inj(?W, \<xi>)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?least \<in> ?W \<rightarrow> \<xi>" using least by (intro lam_type) simp
    fix w x assume w: "w \<in> ?W" and x: "x \<in> ?W" and e: "?least`w = ?least`x"
    from least [OF w] have "h(?least`w) = w" ..
    then have "h(?least`x) = w" unfolding e .
    moreover from least [OF x] have "h(?least`x) = x" ..
    ultimately show "w = x" by (rule trans [OF sym])
  qed
  then have "well_ord(?W, rvimage(?W, ?least, Memrel(\<xi>)))"
    using well_ord_Memrel [OF \<xi>] by (rule well_ord_rvimage)
  then show ?thesis ..
qed

section \<open>The construction\<close>

text \<open>Fix a covering function on \<open>X\<close>, and a function \<open>b\<close> as in Lemma 5.5.\<close>

locale cover_setup =
  fixes X C Q b :: i
  assumes cover: "covering_function(X,C,Q)"
    and b_type: "b \<in> (\<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)) \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    and b_prop: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>) \<Longrightarrow> \<not> (\<forall>n\<in>\<omega>. b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n)"
begin

abbreviation Z :: i where "Z \<equiv> X \<times> (\<omega> \<rightarrow> \<omega>)"

lemma cover_sub: "u \<in> X \<Longrightarrow> C`u \<subseteq> Z"
  using cover by (simp add: covering_function_def)

lemma cover_wo: "u \<in> X \<Longrightarrow> well_ord(C`u, Q`u)"
  using cover by (simp add: covering_function_def)

lemma cover_all: "W \<subseteq> Z \<Longrightarrow> well_ord(W,r) \<Longrightarrow> \<exists>u\<in>X. W \<subseteq> C`u"
  using cover unfolding covering_function_def by blast

text \<open>
  \<open>next_pair(P,u)\<close> is the paper's \<open>F_S(u)\<close> for \<open>S = P\<close>: the least member of \<open>C`u \<inter> P\<close> if there is
  one, otherwise \<open>(u,0)\<close>, where \<open>0\<close> is the zero function.
\<close>

definition next_pair :: "[i,i] \<Rightarrow> i"
  where "next_pair(P,u) \<equiv>
    if C`u \<inter> P \<noteq> 0 then THE z. first(z, C`u \<inter> P, Q`u) else \<langle>u, \<lambda>n\<in>\<omega>. 0\<rangle>"

text \<open>The points \<open>u_0 = u\<close>, \<open>u_(i+1) = first coordinate of F_S(u_i)\<close>, and the sequence
  \<open>y_S(u) = (e_0, e_1, \<dots>)\<close> of second coordinates\<close>

definition point :: "[i,i,i] \<Rightarrow> i"
  where "point(P,u,i) \<equiv> (\<lambda>u. fst(next_pair(P,u)))^i (u)"

definition y_of :: "[i,i] \<Rightarrow> i"
  where "y_of(P,u) \<equiv> \<lambda>i\<in>\<omega>. snd(next_pair(P, point(P,u,i)))"

text \<open>The paper's \<open>\<Phi>(S)\<close>: the pairs \<open>(u,d)\<close> in \<open>S\<close> such that \<open>C`u\<close> meets \<open>S\<close> and \<open>b(y_S(u)) \<le>\<^sup>* d\<close>\<close>

definition Phi :: "i \<Rightarrow> i"
  where "Phi(P) \<equiv> {z \<in> P. C`fst(z) \<inter> P \<noteq> 0 \<and> b`y_of(P,fst(z)) \<le>\<^sup>* snd(z)}"

text \<open>The stages: \<open>S_0 = Z\<close>, \<open>S_(\<alpha>+1) = \<Phi>(S_\<alpha>)\<close>, and intersections at limits\<close>

definition stage :: "i \<Rightarrow> i"
  where "stage(\<alpha>) \<equiv> transrec3(\<alpha>, Z, \<lambda>_ P. Phi(P), \<lambda>\<alpha> r. \<Inter>\<beta>\<in>\<alpha>. r`\<beta>)"

lemma stage_0: "stage(0) = Z"
  by (simp add: stage_def)

lemma stage_succ: "stage(succ(\<alpha>)) = Phi(stage(\<alpha>))"
  by (simp add: stage_def)

lemma stage_Limit: "Limit(\<alpha>) \<Longrightarrow> stage(\<alpha>) = (\<Inter>\<beta>\<in>\<alpha>. stage(\<beta>))"
  by (simp add: stage_def transrec3_Limit)

section \<open>Every nonempty set shrinks\<close>

lemma next_in: assumes u: "u \<in> X" and ne: "C`u \<inter> P \<noteq> 0" shows "next_pair(P,u) \<in> C`u \<inter> P"
proof -
  have "(THE z. first(z, C`u \<inter> P, Q`u)) \<in> C`u \<inter> P"
    using cover_wo [OF u] _ ne by (rule the_first_in) blast
  then show ?thesis using ne by (simp add: next_pair_def)
qed

lemma next_type: assumes u: "u \<in> X" shows "next_pair(P,u) \<in> Z"
proof (cases "C`u \<inter> P = 0")
  case True
  have "(\<lambda>n\<in>\<omega>. 0) \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
  then show ?thesis using True u by (simp add: next_pair_def)
next
  case False
  then show ?thesis using next_in [OF u] cover_sub [OF u] by blast
qed

lemma point_type: assumes u: "u \<in> X" and i: "i \<in> \<omega>" shows "point(P,u,i) \<in> X"
  using i
proof (induct i rule: nat_induct)
  case 0 show ?case using u by (simp add: point_def)
next
  case (succ i)
  then show ?case using next_type [OF succ(2), of P] by (auto simp: point_def)
qed

lemma y_type: assumes u: "u \<in> X" shows "y_of(P,u) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
  unfolding y_of_def
proof (rule lam_type)
  fix i assume i: "i \<in> \<omega>"
  show "snd(next_pair(P, point(P,u,i))) \<in> \<omega> \<rightarrow> \<omega>"
    using next_type [OF point_type [OF u i, of P], of P] by auto
qed

lemma Phi_subset: "Phi(P) \<subseteq> P"
  by (auto simp: Phi_def)

text \<open>If \<open>\<Phi>(S) = S\<close> and \<open>S\<close> had a member \<open>(u_0,d_0)\<close>, then the pairs \<open>(u_(n+1),d_(n+1)) = F_S(u_n)\<close>
  would all be in \<open>S\<close>, and \<open>y = (d_0, d_1, \<dots>)\<close> would contradict Lemma 5.5.\<close>

lemma Phi_shrinks:
  assumes P: "P \<subseteq> Z" and ne: "P \<noteq> 0" shows "Phi(P) \<noteq> P"
proof
  assume fix_P: "Phi(P) = P"
  from ne obtain z where z: "z \<in> P" by blast
  define w where "w \<equiv> \<lambda>n. (\<lambda>z. next_pair(P,fst(z)))^n (z)"
  have w0: "w(0) = z" by (simp add: w_def)
  have wS: "w(succ(n)) = next_pair(P, fst(w(n)))" for n by (simp add: w_def)
  have wP: "w(n) \<in> P" if "n \<in> \<omega>" for n
    using that
  proof (induct n rule: nat_induct)
    case 0 show ?case using z by (simp add: w0)
  next
    case (succ n)
    then have "w(n) \<in> Phi(P)" using fix_P by simp
    then have meet: "C`fst(w(n)) \<inter> P \<noteq> 0" by (simp add: Phi_def)
    have "fst(w(n)) \<in> X" using succ(2) P by auto
    from next_in [OF this meet] show ?case by (simp add: wS)
  qed
  have wZ: "fst(w(n)) \<in> X" "snd(w(n)) \<in> \<omega> \<rightarrow> \<omega>" if "n \<in> \<omega>" for n
    using subsetD [OF P wP [OF that]] by auto
  let ?y = "\<lambda>n\<in>\<omega>. snd(w(n))"
  have y: "?y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" by (rule lam_type) (rule wZ(2))
  have points: "point(P, fst(w(n)), i) = fst(w(n #+ i))" if n: "n \<in> \<omega>" and i: "i \<in> \<omega>" for n i
    using i
  proof (induct i rule: nat_induct)
    case 0 show ?case using n by (simp add: point_def)
  next
    case (succ i) then show ?case by (simp add: point_def wS)
  qed
  have tails: "y_of(P, fst(w(n))) = sh^(succ(n)) (?y)" if n: "n \<in> \<omega>" for n
  proof (rule fun_extension)
    show "y_of(P, fst(w(n))) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using wZ(1) [OF n] by (rule y_type)
    show "sh^(succ(n)) (?y) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using nat_succI [OF n] y by (rule sh_iter_type)
    fix i assume i: "i \<in> \<omega>"
    have shifted: "(sh^(succ(n)) (?y))`i = ?y`(succ(n) #+ i)"
      using sh_iter_apply [OF nat_succI [OF n]] i by (rule bspec)
    have "y_of(P, fst(w(n)))`i = snd(next_pair(P, point(P, fst(w(n)), i)))"
      using i by (simp add: y_of_def)
    also have "\<dots> = snd(w(succ(n #+ i)))" unfolding points [OF n i] wS ..
    also have "\<dots> = ?y`(succ(n) #+ i)" by simp
    also have "\<dots> = (sh^(succ(n)) (?y))`i" unfolding shifted ..
    finally show "y_of(P, fst(w(n)))`i = (sh^(succ(n)) (?y))`i" .
  qed
  have "\<forall>n\<in>\<omega>. b`(sh^(succ(n)) (?y)) \<le>\<^sup>* ?y`n"
  proof
    fix n assume n: "n \<in> \<omega>"
    have "w(n) \<in> Phi(P)" using wP [OF n] fix_P by simp
    then have "b`y_of(P, fst(w(n))) \<le>\<^sup>* snd(w(n))" by (simp add: Phi_def)
    then show "b`(sh^(succ(n)) (?y)) \<le>\<^sup>* ?y`n" unfolding tails [OF n] using n by simp
  qed
  with b_prop [OF y] show False ..
qed

section \<open>Some stage is empty\<close>

lemma stage_subset: "Ord(\<alpha>) \<Longrightarrow> stage(\<alpha>) \<subseteq> Z"
proof (induct \<alpha> rule: trans_induct3)
  case 0 show ?case by (simp add: stage_0)
next
  case (succ \<alpha>) then show ?case unfolding stage_succ using Phi_subset by blast
next
  case (limit \<alpha>)
  then have "0 \<in> \<alpha>" by (blast dest: Limit_has_0 ltD)
  then show ?case unfolding stage_Limit [OF limit(1)] using limit(2) by blast
qed

text \<open>Since \<open>\<Phi>(S) \<subseteq> S\<close>, the stages decrease. (No monotonicity of \<open>\<Phi>\<close> is needed.)\<close>

lemma stage_decreasing: "Ord(\<beta>) \<Longrightarrow> \<forall>\<alpha>. \<alpha> \<le> \<beta> \<longrightarrow> stage(\<beta>) \<subseteq> stage(\<alpha>)"
proof (induct \<beta> rule: trans_induct3)
  case 0 show ?case by simp
next
  case (succ \<beta>)
  show ?case
  proof (intro allI impI)
    fix \<alpha> assume "\<alpha> \<le> succ(\<beta>)"
    then consider "\<alpha> = succ(\<beta>)" | "\<alpha> \<le> \<beta>" by (blast elim: leE)
    then show "stage(succ(\<beta>)) \<subseteq> stage(\<alpha>)"
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2
      then have "stage(\<beta>) \<subseteq> stage(\<alpha>)" using succ(2) by blast
      then show ?thesis unfolding stage_succ using Phi_subset by blast
    qed
  qed
next
  case (limit \<beta>)
  show ?case
  proof (intro allI impI)
    fix \<alpha> assume "\<alpha> \<le> \<beta>"
    then consider "\<alpha> = \<beta>" | "\<alpha> < \<beta>" by (blast elim: leE)
    then show "stage(\<beta>) \<subseteq> stage(\<alpha>)"
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2
      then have "\<alpha> \<in> \<beta>" by (rule ltD)
      then show ?thesis unfolding stage_Limit [OF limit(1)] by blast
    qed
  qed
qed

text \<open>Until the stages become empty, they are distinct.\<close>

lemma stage_distinct:
  assumes \<beta>: "Ord(\<beta>)" and \<alpha>\<beta>: "\<alpha> < \<beta>" and ne: "stage(\<alpha>) \<noteq> 0" shows "stage(\<alpha>) \<noteq> stage(\<beta>)"
proof
  assume e: "stage(\<alpha>) = stage(\<beta>)"
  have \<alpha>: "Ord(\<alpha>)" using \<alpha>\<beta> by (rule lt_Ord)
  have "stage(\<beta>) \<subseteq> stage(succ(\<alpha>))" using stage_decreasing [OF \<beta>] succ_leI [OF \<alpha>\<beta>] by blast
  then have "stage(\<alpha>) \<subseteq> Phi(stage(\<alpha>))" unfolding stage_succ e .
  then have "Phi(stage(\<alpha>)) = stage(\<alpha>)" using Phi_subset by blast
  with Phi_shrinks [OF stage_subset [OF \<alpha>] ne] show False by blast
qed

text \<open>So some stage is empty. Otherwise Replacement would turn the set of stages, a subset of
  the power set of \<open>Z\<close>, into a set of all ordinals. (The paper uses the Hartogs number of the power
  set of \<open>Z\<close> here.)\<close>

lemma some_stage_empty: "\<exists>\<xi>. Ord(\<xi>) \<and> stage(\<xi>) = 0"
proof (rule ccontr)
  assume "\<not> (\<exists>\<xi>. Ord(\<xi>) \<and> stage(\<xi>) = 0)"
  then have ne: "stage(\<alpha>) \<noteq> 0" if "Ord(\<alpha>)" for \<alpha> using that by blast
  have unique: "\<alpha> = \<beta>" if \<alpha>: "Ord(\<alpha>)" and \<beta>: "Ord(\<beta>)" and e: "stage(\<alpha>) = stage(\<beta>)" for \<alpha> \<beta>
    using \<alpha> \<beta>
  proof (rule Ord_linear_lt)
    assume "\<alpha> < \<beta>" then show ?thesis using stage_distinct [OF \<beta> _ ne [OF \<alpha>]] e by blast
  next
    assume "\<alpha> = \<beta>" then show ?thesis .
  next
    assume "\<beta> < \<alpha>" then show ?thesis using stage_distinct [OF \<alpha> _ ne [OF \<beta>]] e by simp
  qed
  let ?O = "{\<alpha>. A \<in> Pow(Z), Ord(\<alpha>) \<and> stage(\<alpha>) = A}"
  have "\<alpha> \<in> ?O \<longleftrightarrow> Ord(\<alpha>)" for \<alpha>
  proof
    assume "\<alpha> \<in> ?O" then show "Ord(\<alpha>)" by blast
  next
    assume \<alpha>: "Ord(\<alpha>)"
    show "\<alpha> \<in> ?O"
    proof (rule ReplaceI)
      show "Ord(\<alpha>) \<and> stage(\<alpha>) = stage(\<alpha>)" using \<alpha> by simp
      show "stage(\<alpha>) \<in> Pow(Z)" using stage_subset [OF \<alpha>] by blast
      show "\<beta> = \<alpha>" if "Ord(\<beta>) \<and> stage(\<beta>) = stage(\<alpha>)" for \<beta> using unique that \<alpha> by blast
    qed
  qed
  then show False using ON_class [of ?O] by blast
qed

section \<open>The unbounded family\<close>

text \<open>Choose a pair \<open>z_\<alpha>\<close> at each stage \<open>\<alpha>\<close> before the first empty stage \<open>\<xi>\<close>, and let \<open>C`q\<close> cover all
  of them. If some \<open>d\<close> eventually dominated all the functions \<open>b(y_(S_\<alpha>)(q))\<close>, then \<open>(q,d)\<close> would
  survive every stage up to \<open>\<xi>\<close>.\<close>

lemma unbounded_family_from_WOC:
  assumes woc: "WOC" shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
proof -
  txt \<open>\<open>\<xi>\<close> is the first empty stage.\<close>
  let ?\<xi> = "\<mu> \<xi>. stage(\<xi>) = 0"
  from some_stage_empty obtain \<zeta> where \<zeta>: "stage(\<zeta>) = 0" "Ord(\<zeta>)" by blast
  have empty: "stage(?\<xi>) = 0" using \<zeta> by (rule LeastI [where P = "\<lambda>\<xi>. stage(\<xi>) = 0"])
  have \<xi>: "Ord(?\<xi>)" by (rule Ord_Least)
  have ne: "stage(\<alpha>) \<noteq> 0" if \<alpha>: "\<alpha> \<in> ?\<xi>" for \<alpha>
  proof
    assume "stage(\<alpha>) = 0"
    then show False using ltI [OF \<alpha> \<xi>] by (rule less_LeastE [where P = "\<lambda>\<xi>. stage(\<xi>) = 0"])
  qed
  txt \<open>By WOC choose a pair at each earlier stage.\<close>
  let ?A = "\<lambda>\<alpha>\<in>?\<xi>. stage(\<alpha>)"
  have family: "Ord(?\<xi>) \<and> function(?A) \<and> domain(?A) = ?\<xi> \<and> (\<forall>\<alpha>\<in>?\<xi>. ?A`\<alpha> \<noteq> 0)"
    using \<xi> ne by (simp add: function_lam)
  from woc have "\<forall>A. Ord(?\<xi>) \<and> function(A) \<and> domain(A) = ?\<xi> \<and> (\<forall>\<alpha>\<in>?\<xi>. A`\<alpha> \<noteq> 0)
      \<longrightarrow> (\<exists>g. g \<in> (\<Prod>\<alpha>\<in>?\<xi>. A`\<alpha>))" unfolding WOC_def ..
  then have "Ord(?\<xi>) \<and> function(?A) \<and> domain(?A) = ?\<xi> \<and> (\<forall>\<alpha>\<in>?\<xi>. ?A`\<alpha> \<noteq> 0)
      \<longrightarrow> (\<exists>g. g \<in> (\<Prod>\<alpha>\<in>?\<xi>. ?A`\<alpha>))" ..
  then have "\<exists>g. g \<in> (\<Prod>\<alpha>\<in>?\<xi>. ?A`\<alpha>)" using family ..
  then obtain g where g: "g \<in> (\<Prod>\<alpha>\<in>?\<xi>. ?A`\<alpha>)" ..
  have ga: "g`\<alpha> \<in> stage(\<alpha>)" if "\<alpha> \<in> ?\<xi>" for \<alpha> using apply_type [OF g that] that by simp
  txt \<open>One set \<open>C`q\<close> covers all the chosen pairs.\<close>
  let ?W = "{g`\<alpha>. \<alpha> \<in> ?\<xi>}"
  have W: "?W \<subseteq> Z" using ga stage_subset [OF Ord_in_Ord [OF \<xi>]] by blast
  from image_of_ordinal_well_orderable [OF \<xi>] obtain r where "well_ord(?W, r)" ..
  with W have "\<exists>q\<in>X. ?W \<subseteq> C`q" by (rule cover_all)
  then obtain q where q: "q \<in> X" and Wq: "?W \<subseteq> C`q" ..
  txt \<open>The functions \<open>b(y_(S_\<alpha>)(q))\<close> for \<open>\<alpha> < \<xi>\<close> form the family.\<close>
  let ?F = "{b`y_of(stage(\<alpha>), q). \<alpha> \<in> ?\<xi>}"
  have F: "?F \<subseteq> \<omega> \<rightarrow> \<omega>" using apply_type [OF b_type y_type [OF q]] by blast
  have "\<not> (\<exists>d \<in> \<omega> \<rightarrow> \<omega>. \<forall>f\<in>?F. f \<le>\<^sup>* d)"
  proof
    assume "\<exists>d \<in> \<omega> \<rightarrow> \<omega>. \<forall>f\<in>?F. f \<le>\<^sup>* d"
    then obtain d where d: "d \<in> \<omega> \<rightarrow> \<omega>" and dom: "\<forall>f\<in>?F. f \<le>\<^sup>* d" ..
    have "\<alpha> \<le> ?\<xi> \<longrightarrow> \<langle>q,d\<rangle> \<in> stage(\<alpha>)" if "Ord(\<alpha>)" for \<alpha>
      using that
    proof (induct \<alpha> rule: trans_induct3)
      case 0 show ?case using q d by (simp add: stage_0)
    next
      case (succ \<alpha>)
      show ?case
      proof
        assume "succ(\<alpha>) \<le> ?\<xi>"
        then have lt: "\<alpha> < ?\<xi>" by (rule succ_leE)
        then have in_\<xi>: "\<alpha> \<in> ?\<xi>" by (rule ltD)
        have "\<langle>q,d\<rangle> \<in> stage(\<alpha>)" using succ(2) leI [OF lt] by blast
        moreover have "g`\<alpha> \<in> C`q \<inter> stage(\<alpha>)" using ga [OF in_\<xi>] Wq in_\<xi> by blast
        then have "C`q \<inter> stage(\<alpha>) \<noteq> 0" by blast
        moreover have "b`y_of(stage(\<alpha>), q) \<le>\<^sup>* d" using dom in_\<xi> by blast
        ultimately show "\<langle>q,d\<rangle> \<in> stage(succ(\<alpha>))" unfolding stage_succ Phi_def by simp
      qed
    next
      case (limit \<alpha>)
      show ?case
      proof
        assume le: "\<alpha> \<le> ?\<xi>"
        have "0 \<in> \<alpha>" using limit(1) by (blast dest: Limit_has_0 ltD)
        moreover have "\<langle>q,d\<rangle> \<in> stage(\<beta>)" if \<beta>: "\<beta> \<in> \<alpha>" for \<beta>
        proof -
          have "\<beta> < \<alpha>" using \<beta> Limit_is_Ord [OF limit(1)] by (rule ltI)
          then have "\<beta> \<le> ?\<xi>" using le by (blast intro: leI lt_trans2)
          then show ?thesis using limit(2) [OF \<beta>] by blast
        qed
        ultimately show "\<langle>q,d\<rangle> \<in> stage(\<alpha>)" unfolding stage_Limit [OF limit(1)] by blast
      qed
    qed
    from this [OF \<xi>] have "\<langle>q,d\<rangle> \<in> stage(?\<xi>)" using \<xi> by simp
    then show False unfolding empty by blast
  qed
  with F have "unbounded_family(?F)" by (simp add: unbounded_family_def)
  moreover from image_of_ordinal_well_orderable [OF \<xi>] obtain R where "well_ord(?F, R)" ..
  ultimately show ?thesis by blast
qed

end

section \<open>The result\<close>

theorem Theorem_A_from_cover:
  assumes woc: "WOC" and cover: "covering_function(X,C,Q)"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
proof -
  from Lemma_5_5 obtain b where "b \<in> (\<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)) \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    and "\<forall>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<not> (\<forall>n\<in>\<omega>. b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n)" ..
  then interpret cover_setup X C Q b using cover by unfold_locales blast+
  show ?thesis using woc by (rule unbounded_family_from_WOC)
qed

end
