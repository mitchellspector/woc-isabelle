theory Ground_DC
  imports Stage5_Start
begin

text \<open>Jensen's implication in a ground model. ChatGPT's relative
  adaptation of the argument in Claude Opus 5.6's WOC_Implies_DC.
  We prove upward absoluteness of well-foundedness explicitly.\<close>

context ground
begin

section \<open>Rank functions and absolute well-foundedness\<close>

lemma FN_ground_rank:
  assumes r: "FN(V,R)" and w: "\<And>e. V(e) \<Longrightarrow> wf(R(e))" and x: "FN(V,X)"
  shows "FN(V,\<lambda>e. rk(R(e),X(e)))"
proof (rule FN_app2 [of "\<lambda>x e. rk(R(e),x)", OF _ x FN_id])
  show "FN(V,\<lambda>d. rk(R(snd(d)),fst(d)))"
  proof (rule wf_recursion [of R "\<lambda>x f e. \<Union>y\<in>R(e)-``{x}. succ(f`y)" "\<lambda>x e. rk(R(e),x)", OF r w])
    show "FN(V,\<lambda>d. \<Union>y\<in>R(snd(snd(d)))-``{fst(d)}. succ(fst(snd(d))`y))"
      by (intro closure FN_app1 [OF r])
    fix x e assume e: "V(e)"
    show "rk(R(e),x) = (\<Union>y\<in>R(e)-``{x}. succ((\<lambda>i\<in>R(e)-``{x}. rk(R(e),i))`y))"
      by (rule def_wfrec [OF rk_def w [OF e]])
  qed
qed

text \<open>An accessible point is covered by a predecessor-closed set W in V
  on which a map in V decreases along the relation. A strict membership
  decrease suffices. The rankings constructed below have ordinal values.\<close>

definition ranked_part :: "i \<Rightarrow> i" where
  "ranked_part(r) \<equiv> {x\<in>field(r). \<exists>W. V(W) \<and> (\<exists>h. V(h) \<and>
    (x\<in>W \<and> (\<forall>u\<in>W. \<forall>v\<in>r-``{u}. v\<in>W \<and> h`v \<in> h`u)))}"

lemma V_ranked_part: assumes r: "V(r)" shows "V(ranked_part(r))"
  unfolding ranked_part_def by (rule N_by, intro closure FN_const [OF r])

lemma ranked_down: assumes x: "x\<in>ranked_part(r)" and y: "\<langle>y,x\<rangle>\<in>r"
  shows "y\<in>ranked_part(r)"
  using x y fieldI1 [OF y] unfolding ranked_part_def by blast

lemma ranked_disjoint:
  assumes z: "x\<in>Z" and step: "\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r" and x: "x\<in>ranked_part(r)"
  shows False
proof -
  from x obtain W h where xW: "x\<in>W" and dec: "\<forall>u\<in>W. \<forall>v\<in>r-``{u}. v\<in>W \<and> h`v \<in> h`u"
    unfolding ranked_part_def by blast
  let ?D = "{h`u. u\<in>Z\<inter>W}"
  have ne: "?D \<noteq> 0" using z xW by blast
  from foundation [of ?D] ne obtain a where a: "a\<in>?D" "\<forall>y\<in>a. y\<notin>?D" by blast
  then obtain u where u: "u\<in>Z" "u\<in>W" "a=h`u" by blast
  from step u(1) obtain v where v: "v\<in>Z" "\<langle>v,u\<rangle>\<in>r" by blast
  from bspec [OF dec u(2)] v(2) have vh: "v\<in>W \<and> h`v \<in> h`u" by blast
  then have "h`v\<in>?D" using v(1) by blast
  with a(2) vh u(3) show False by blast
qed

lemma ranked_step:
  assumes r: "V(r)" and x: "x\<in>field(r)" and pred: "\<And>y. \<langle>y,x\<rangle>\<in>r \<Longrightarrow> y\<in>ranked_part(r)"
  shows "x\<in>ranked_part(r)"
proof -
  let ?W = "cons(x,ranked_part(r))" let ?s = "r \<inter> ?W \<times> ?W"
  have v: "V(x)" by (rule mem_N [OF x], rule N_by, intro closure FN_const [OF r])
  have w: "V(?W)" by (rule N_cons [OF v V_ranked_part [OF r]])
  have s: "V(?s)" by (rule N_by, intro closure FN_const [OF r] FN_const [OF w])
  have down: "y\<in>ranked_part(r)" if "z\<in>?W" "\<langle>y,z\<rangle>\<in>r" for z y using that pred ranked_down by blast
  have wf: "wf(?s)" unfolding wf_on_def [symmetric]
  proof (rule wf_onI)
    fix Z u assume sub: "Z\<subseteq>?W" and u: "u\<in>Z" and step: "\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r"
    from bspec [OF step u] obtain y where y: "y\<in>Z" "\<langle>y,u\<rangle>\<in>r" by blast
    show False by (rule ranked_disjoint [OF y(1) step down [OF subsetD [OF sub u] y(2)]])
  qed
  let ?h = "\<lambda>z\<in>?W. rk(?s,z)"
  have h: "V(?h)" by (rule N_by, rule FN_Lambda [OF FN_const [OF w]],
    rule FN_ground_rank [OF FN_const [OF s] wf FN_fst_0])
  have dec: "\<forall>u\<in>?W. \<forall>y\<in>r-``{u}. y\<in>?W \<and> ?h`y \<in> ?h`u"
  proof (intro ballI)
    fix u y assume u: "u\<in>?W" and y: "y\<in>r-``{u}"
    then have yu: "\<langle>y,u\<rangle>\<in>r" by blast
    have yw: "y\<in>?W" using down [OF u yu] by blast
    have "\<langle>y,u\<rangle>\<in>?s" using yw u yu by blast
    then have "rk(?s,y) \<in> rk(?s,u)" by (rule ltD [OF rk_less [OF wf]])
    then show "y\<in>?W \<and> ?h`y \<in> ?h`u" using yw u by simp
  qed
  show ?thesis unfolding ranked_part_def
    by (rule CollectI [OF x], rule exI [of _ ?W], rule conjI [OF w], rule exI [of _ ?h],
        rule conjI [OF h], rule conjI [OF consI1 dec])
qed

lemma ground_wf_iff:
  assumes r: "V(r)"
  shows "wf(r) \<longleftrightarrow> (\<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(r) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r) \<longrightarrow> Z=0)))"
proof
  assume wf: "wf(r)"
  show "(\<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(r) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r) \<longrightarrow> Z=0)))"
  proof (intro allI impI)
    fix Z assume st: "\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r"
    show "Z=0" using spec [OF wf [unfolded wf_def], of Z] st by blast
  qed
next
  assume all: "\<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(r) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r) \<longrightarrow> Z=0))"
  let ?B = "field(r) - ranked_part(r)"
  have b: "V(?B)" by (rule N_by, intro closure FN_const [OF r] FN_const [OF V_ranked_part [OF r]])
  have step: "\<forall>u\<in>?B. \<exists>v\<in>?B. \<langle>v,u\<rangle>\<in>r"
  proof
    fix u assume u: "u\<in>?B"
    show "\<exists>v\<in>?B. \<langle>v,u\<rangle>\<in>r"
    proof (rule ccontr)
      assume no: "\<not> (\<exists>v\<in>?B. \<langle>v,u\<rangle>\<in>r)"
      have "u\<in>ranked_part(r)" by (rule ranked_step [OF r DiffD1 [OF u]]) (use no fieldI1 in blast)
      with u show False by blast
    qed
  qed
  have empty: "?B=0" using spec [OF all, of ?B] b step by blast
  show "wf(r)"
  proof (rule wf_on_field_imp_wf, rule wf_onI)
    fix Z u assume z: "Z\<subseteq>field(r)" "u\<in>Z" and st: "\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r"
    show False by (rule ranked_disjoint [OF z(2) st]) (use z empty in blast)
  qed
qed

lemma SEP_ground_wf: assumes r: "FN(V,R)" shows "SEP(V,\<lambda>e. wf(R(e)))"
proof (rule SEP_cong [of "\<lambda>e. \<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(R(e)) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>R(e)) \<longrightarrow> Z=0))"])
  show "SEP(V,\<lambda>e. \<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(R(e)) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>R(e)) \<longrightarrow> Z=0)))"
    by (intro closure FN_app1 [OF r])
  fix e assume e: "V(e)"
  show "(\<forall>Z. V(Z) \<longrightarrow> (Z \<subseteq> field(R(e)) \<longrightarrow> ((\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>R(e)) \<longrightarrow> Z=0))) \<longleftrightarrow> wf(R(e))"
    by (rule iff_sym [OF ground_wf_iff [OF FN_N [OF r e]]])
qed

lemma SEP_ground_well_ord:
  assumes a: "FN(V,A)" and r: "FN(V,R)" shows "SEP(V,\<lambda>e. well_ord(A(e),R(e)))"
  unfolding well_ord_def wf_on_def tot_ord_def part_ord_def irrefl_def trans_on_def linear_def
  by (intro closure SEP_ground_wf FN_app1 [OF a] FN_app1 [OF r])

section \<open>Well-orderable unions with witnesses in V\<close>

lemma ground_union_order:
  assumes t: "Ord(t)" and wo: "\<And>i. well_ord(W(i), s(i))"
    and w: "FN(V,W)" and vs: "FN(V,s)"
  shows "\<exists>r. V(r) \<and> well_ord(\<Union>i\<in>t. W(i), r)"
proof -
  let ?U = "\<Union>i\<in>t. W(i)"
  let ?n = "\<lambda>u. \<mu> i. i \<in> t \<and> u \<in> W(i)"
  have n: "?n(u) \<in> t \<and> u \<in> W(?n(u))" if "u \<in> ?U" for u
  proof -
    from that obtain i where i: "i \<in> t \<and> u \<in> W(i)" by blast
    then have "Ord(i)" using Ord_in_Ord [OF t] by blast
    with i show ?thesis by (rule LeastI [where P = "\<lambda>i. i \<in> t \<and> u \<in> W(i)"])
  qed
  let ?b = "\<Union>i\<in>t. ordertype(W(i), s(i))"
  have b: "Ord(?b)" using wo by (intro Ord_UN Ord_ordertype)
  let ?h = "\<lambda>u\<in>?U. \<langle>?n(u), ordermap(W(?n(u)), s(?n(u)))`u\<rangle>"
  have "?h \<in> inj(?U, t \<times> ?b)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> ?U \<rightarrow> t \<times> ?b"
    proof (rule lam_type)
      fix u assume u: "u \<in> ?U"
      from n [OF u] have a: "?n(u) \<in> t" and b: "u \<in> W(?n(u))" by simp_all
      have "ordermap(W(?n(u)), s(?n(u)))`u \<in> ordertype(W(?n(u)), s(?n(u)))"
        using ordermap_type b by (rule apply_type)
      with a show "\<langle>?n(u), ordermap(W(?n(u)), s(?n(u)))`u\<rangle> \<in> t \<times> ?b" by blast
    qed
    fix u v assume u: "u \<in> ?U" and v: "v \<in> ?U" and e: "?h`u = ?h`v"
    then have nn: "?n(u) = ?n(v)"
      and oo: "ordermap(W(?n(u)), s(?n(u)))`u = ordermap(W(?n(v)), s(?n(v)))`v" by simp_all
    have "ordermap(W(?n(v)), s(?n(v))) \<in> inj(W(?n(v)), ordertype(W(?n(v)), s(?n(v))))"
      by (rule bij_is_inj [OF ordermap_bij [OF wo]])
    moreover have "ordermap(W(?n(v)), s(?n(v)))`u = ordermap(W(?n(v)), s(?n(v)))`v" using oo unfolding nn .
    moreover have "u \<in> W(?n(v))" using n [OF u] unfolding nn by blast
    moreover have "v \<in> W(?n(v))" using n [OF v] by blast
    ultimately show "u = v" by (rule inj_apply_equality)
  qed
  then have "well_ord(?U, rvimage(?U, ?h, rmult(t, Memrel(t), ?b, Memrel(?b))))"
    using well_ord_rmult [OF well_ord_Memrel [OF t] well_ord_Memrel [OF b]] by (rule well_ord_rvimage)
  moreover
  have vt: "V(t)" and vb: "V(?b)" by (rule N_Ord [OF t], rule N_Ord [OF b])
  have vu: "V(?U)" by (rule N_by, intro closure FN_const [OF vt] FN_app1 [OF w])
  have om: "FN(V,\<lambda>i. ordermap(W(i),s(i)))" by (rule FN_ordermap [OF w vs wo])
  have vh: "V(?h)" by (rule N_by, intro closure FN_const [OF vu] FN_const [OF vt] FN_app1 [OF om] FN_app1 [OF w])
  have "V(rvimage(?U,?h,rmult(t,Memrel(t),?b,Memrel(?b))))"
    by (rule N_by, intro closure FN_const [OF vu] FN_const [OF vh] FN_const [OF vt] FN_const [OF vb])
  ultimately show ?thesis by blast
qed

lemma ground_cons_order:
  assumes v: "V(x)" "V(W)" "V(s)" and s: "well_ord(W,s)"
  shows "\<exists>r. V(r) \<and> well_ord(cons(x,W), r)"
proof -
  have "\<exists>r. V(r) \<and> well_ord(\<Union>i\<in>2. if i = 0 then {x} else W, r)"
  proof (rule ground_union_order [where s = "\<lambda>i. if i = 0 then 0 else s"])
    show "Ord(2)" by simp
    show "well_ord(if i = 0 then {x} else W, if i = 0 then 0 else s)" for i
      using s well_ord_unit [of x] by simp
    show "FN(V,\<lambda>i. if i=0 then {x} else W)" "FN(V,\<lambda>i. if i=0 then 0 else s)"
      by (intro closure FN_const [OF v(1)] FN_const [OF v(2)] FN_const [OF v(3)])+
  qed
  moreover have "(\<Union>i\<in>2. if i = 0 then {x} else W) = cons(x,W)" by (auto split: split_if_asm)
  ultimately show ?thesis by simp
qed

end

section \<open>Jensen's argument on the well-orderable restrictions\<close>

locale ground_chain_free = ground V for V :: "i \<Rightarrow> o" +
  fixes r :: i
  assumes vr: "V(r)" and choices: "WOC_in(V)"
    and no_chain: "\<And>h. V(h) \<Longrightarrow> h \<in> nat \<rightarrow> field(r) \<Longrightarrow> (\<forall>n\<in>nat. \<langle>h`succ(n), h`n\<rangle>\<in>r) \<Longrightarrow> False"
begin

abbreviation base_set :: i where "base_set \<equiv> field(r)"
abbreviation restrict_rel :: "i \<Rightarrow> i" where "restrict_rel(W) \<equiv> r \<inter> W \<times> W"

lemma V_base: "V(base_set)" by (rule N_by, intro closure FN_const [OF vr])

lemma restricted_wf:
  assumes w: "V(W)" and s: "V(s)" and wo: "well_ord(W,s)" and sub: "W\<subseteq>base_set"
  shows "wf(restrict_rel(W))"
proof -
  have t: "V(restrict_rel(W))" by (rule N_by, intro closure FN_const [OF vr] FN_const [OF w])
  show ?thesis unfolding ground_wf_iff [OF t]
  proof (intro allI impI)
    fix Z assume z: "V(Z)" "Z\<subseteq>field(restrict_rel(W))" and st: "\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle>\<in>restrict_rel(W)"
    have zw: "Z\<subseteq>W" by (rule subset_trans [OF z(2) field_Int_square])
    show "Z=0"
    proof (rule equals0I)
      fix u assume u: "u\<in>Z"
      let ?p = "\<lambda>x. {y\<in>Z. \<langle>y,x\<rangle>\<in>r}"
      let ?f = "\<lambda>x. least_in(?p(x),s)"
      have nxt: "?f(x)\<in>?p(x)" if x: "x\<in>Z" for x
        by (rule least_in_mem [OF wo]) (use zw bspec [OF st x] in blast)+
      let ?h = "\<lambda>n\<in>nat. ?f^n (u)"
      have h: "V(?h)" by (rule N_by, rule FN_iterates [of "\<lambda>x e. ?f(x)"],
        intro closure FN_const [OF z(1)] FN_const [OF s] FN_const [OF vr],
        rule FN_const [OF mem_N [OF u z(1)]])
      have hn: "?f^n (u) \<in> Z" if "n\<in>nat" for n using that
        by (induct rule: nat_induct) (simp_all add: u CollectD1 [OF nxt])
      have ht: "?h \<in> nat \<rightarrow> base_set" by (rule lam_type) (use hn zw sub in blast)
      show False by (rule no_chain [OF h ht], intro ballI) (simp add: CollectD2 [OF nxt [OF hn]])
    qed
  qed
qed

definition presentations :: "i \<Rightarrow> i" where
  "presentations(x) \<equiv> {p\<in>{W\<in>Pow(base_set). V(W)} \<times> {s\<in>Pow(base_set \<times> base_set). V(s)}.
     x\<in>fst(p) \<and> well_ord(fst(p),snd(p))}"

lemma V_pres: assumes x: "V(x)" shows "V(presentations(x))"
  unfolding presentations_def by (rule N_by, intro closure SEP_ground_well_ord FN_const [OF V_base] FN_const [OF x])

lemma presD:
  assumes p: "p \<in> presentations(x)"
  shows "V(fst(p))" "V(snd(p))" "well_ord(fst(p),snd(p))" "fst(p) \<subseteq> base_set" "x\<in>fst(p)"
  using p unfolding presentations_def by auto

lemma presI:
  assumes w: "V(W)" and s: "V(s)" and wo: "well_ord(W,s)" and sub: "W \<subseteq> base_set" and x: "x\<in>W"
  shows "\<exists>p\<in>presentations(x). fst(p) = W"
proof -
  let ?t = "s \<inter> W \<times> W"
  have t: "V(?t)" by (rule N_by, intro closure FN_const [OF s] FN_const [OF w])
  have u: "?t\<subseteq>base_set \<times> base_set" using sub by blast
  have "well_ord(W,?t)" by (rule well_ord_Int_iff [THEN iffD2, OF wo])
  then have "\<langle>W,?t\<rangle>\<in>presentations(x)" using w t u sub x by (simp add: presentations_def)
  then show ?thesis by (rule bexI [rotated]) simp
qed

lemma pres_single:
  assumes x: "x\<in>base_set" shows "\<exists>p\<in>presentations(x). fst(p)={x}"
  by (rule presI [OF N_cons [OF mem_N [OF x V_base] N_0] N_0 well_ord_unit]) (use x in auto)

lemma pres_wf: assumes p: "p\<in>presentations(x)" shows "wf(restrict_rel(fst(p)))"
  by (rule restricted_wf [OF presD(1-4) [OF p]])

text \<open>Choose a presentation for each rank that occurs. Fill the gaps
  in the ordinal index set with arbitrary presentations.\<close>

lemma capture_values:
  assumes p: "V(P)" and ne: "P\<noteq>0" and h: "FN(V,H)" and o: "\<And>u. u\<in>P \<Longrightarrow> Ord(H(u))"
  shows "\<exists>t g. Ord(t) \<and> V(g) \<and> (\<forall>i\<in>t. g`i\<in>P) \<and> (\<forall>u\<in>P. \<exists>i\<in>t. H(g`i)=H(u))"
proof -
  let ?t = "\<Union>u\<in>P. succ(H(u))"
  have t: "Ord(?t)" by (intro Ord_UN Ord_succ o)
  let ?F = "\<lambda>i. {u\<in>P. (\<exists>v\<in>P. H(v)=i) \<longrightarrow> H(u)=i}"
  let ?A = "\<lambda>i\<in>?t. ?F(i)"
  have a: "V(?A)" by (rule N_by, intro closure FN_const [OF N_Ord [OF t]] FN_const [OF p] FN_app1 [OF h])
  have "\<forall>i\<in>?t. ?A`i\<noteq>0"
  proof
    fix i assume i: "i\<in>?t"
    have "?F(i)\<noteq>0" by (cases "\<exists>v\<in>P. H(v)=i") (use ne in blast)+
    then show "?A`i\<noteq>0" using i by simp
  qed
  with choices a t obtain g where vg: "V(g)" and g: "\<forall>i\<in>?t. g`i\<in>?A`i" unfolding WOC_in_def by blast
  have gi: "g`i\<in>?F(i)" if i: "i\<in>?t" for i using bspec [OF g i] i by simp
  have hit: "\<exists>i\<in>?t. H(g`i)=H(u)" if u: "u\<in>P" for u
  proof -
    have i: "H(u)\<in>?t" using u by blast
    show ?thesis by (rule bexI [OF _ i]) (use gi [OF i] u in blast)
  qed
  show ?thesis by (rule exI [of _ ?t], rule exI [of _ g], intro conjI t vg ballI hit CollectD1 [OF gi])
qed

abbreviation score :: "[i,i] \<Rightarrow> i" where "score(x,p) \<equiv> rk(restrict_rel(fst(p)),x)"

lemma capture_scores:
  assumes x: "x\<in>base_set"
  shows "\<exists>t g. Ord(t) \<and> V(g) \<and> (\<forall>i\<in>t. g`i\<in>presentations(x)) \<and>
    (\<forall>p\<in>presentations(x). \<exists>i\<in>t. score(x,g`i)=score(x,p))"
proof -
  let ?P = "presentations(x)"
  let ?R = "\<lambda>p. if p\<in>?P then restrict_rel(fst(p)) else 0"
  let ?H = "\<lambda>p. rk(?R(p),x)"
  have v: "V(x)" by (rule mem_N [OF x V_base])
  have vp: "V(?P)" using v by (rule V_pres)
  have ne: "?P\<noteq>0" using pres_single [OF x] by blast
  have zero: "wf(0)" unfolding wf_def by blast
  have w: "wf(?R(p))" for p by (cases "p\<in>?P") (simp_all add: pres_wf zero)
  have h: "FN(V,?H)" by (rule FN_ground_rank [OF _ w FN_const [OF v]], intro closure FN_const [OF vp] FN_const [OF vr])
  from capture_values [OF vp ne h Ord_rk [OF w]] obtain t g where t: "Ord(t)" and vg: "V(g)"
    and g: "\<forall>i\<in>t. g`i\<in>?P" and hit: "\<forall>p\<in>?P. \<exists>i\<in>t. ?H(g`i)=?H(p)" by blast
  have hits: "\<exists>i\<in>t. score(x,g`i)=score(x,p)" if p: "p\<in>?P" for p
  proof -
    from bspec [OF hit p] obtain i where i: "i\<in>t" "?H(g`i)=?H(p)" by blast
    show ?thesis by (rule bexI [OF _ i(1)]) (use i(2) p bspec [OF g i(1)] in simp)
  qed
  show ?thesis by (rule exI [of _ t], rule exI [of _ g], intro conjI t vg g ballI hits)
qed

definition highest :: "i \<Rightarrow> i" where
  "highest(x) \<equiv> \<Union>p\<in>presentations(x). score(x,p)"

lemma Ord_highest: "Ord(highest(x))" unfolding highest_def by (intro Ord_UN Ord_rk pres_wf)

lemma score_le: assumes p: "p\<in>presentations(x)" shows "score(x,p) \<le> highest(x)"
  by (rule subset_imp_le [OF _ Ord_highest Ord_rk [OF pres_wf [OF p]]])
    (unfold highest_def, use p in blast)

lemma highest_attained:
  assumes x: "x\<in>base_set"
  shows "\<exists>p\<in>presentations(x). highest(x) = score(x,p)"
proof -
  let ?P = "presentations(x)"
  from capture_scores [OF x] obtain t g where t: "Ord(t)" and vg: "V(g)"
    and g: "\<forall>i\<in>t. g`i\<in>?P" and hit: "\<forall>p\<in>?P. \<exists>i\<in>t. score(x,g`i)=score(x,p)" by blast
  let ?W = "\<lambda>i. if i\<in>t then fst(g`i) else 0"
  let ?S = "\<lambda>i. if i\<in>t then snd(g`i) else 0"
  let ?U = "\<Union>i\<in>t. ?W(i)"
  have vt: "V(t)" by (rule N_Ord [OF t])
  have fw: "FN(V,?W)" and fs: "FN(V,?S)" by (intro closure FN_const [OF vg] FN_const [OF vt])+
  have wo: "well_ord(?W(i),?S(i))" for i by (cases "i\<in>t") (simp_all add: presD(3) [OF bspec [OF g]] well_ord_0)
  from ground_union_order [OF t wo fw fs] obtain s where s: "V(s)" "well_ord(?U,s)" by blast
  have u: "V(?U)" by (rule N_by, rule FN_UN [OF FN_const [OF vt] FN_app1 [OF fw FN_fst_0]])
  have sub: "?U\<subseteq>base_set"
  proof (rule UN_least)
    fix i assume i: "i\<in>t"
    show "?W(i)\<subseteq>base_set" using presD(4) [OF bspec [OF g i]] i by simp
  qed
  have incl: "fst(g`i)\<subseteq>?U" if i: "i\<in>t" for i
  proof -
    have "?W(i)\<subseteq>?U" using i by blast
    then show ?thesis using i by simp
  qed
  from pres_single [OF x] obtain p where p: "p\<in>?P" by blast
  from bspec [OF hit p] obtain i where i: "i\<in>t" by blast
  have xu: "x\<in>?U" by (rule subsetD [OF incl [OF i] presD(5) [OF bspec [OF g i]]])
  from presI [OF u s sub xu] obtain q where q: "q\<in>?P" "fst(q)=?U" by blast
  have top: "score(x,p)\<le>score(x,q)" if p: "p\<in>?P" for p
  proof -
    from bspec [OF hit p] obtain j where j: "j\<in>t" "score(x,g`j)=score(x,p)" by blast
    have "restrict_rel(fst(g`j)) \<subseteq> restrict_rel(fst(q))" using incl [OF j(1)] unfolding q(2) by blast
    then have "score(x,g`j)\<le>score(x,q)" by (rule rk_mono [OF pres_wf [OF q(1)]])
    then show ?thesis unfolding j(2) .
  qed
  have "highest(x) = score(x,q)"
  proof (rule equalityI)
    show "highest(x) \<subseteq> score(x,q)" unfolding highest_def by (rule UN_least, rule le_imp_subset [OF top])
    show "score(x,q) \<subseteq> highest(x)" by (rule le_imp_subset [OF score_le [OF q(1)]])
  qed
  then show ?thesis by (rule bexI [OF _ q(1)])
qed

lemma highest_less: assumes yx: "\<langle>y,x\<rangle>\<in>r" shows "highest(y) < highest(x)"
proof -
  have x: "x\<in>base_set" by (rule fieldI2 [OF yx])
  from highest_attained [OF fieldI1 [OF yx]] obtain p where
    p: "p\<in>presentations(y)" and m: "highest(y)=score(y,p)" by blast
  let ?W = "cons(x,fst(p))"
  have vx: "V(x)" by (rule mem_N [OF x V_base])
  from ground_cons_order [OF vx presD(1-3) [OF p]] obtain s where s: "V(s)" "well_ord(?W,s)" by blast
  have w: "V(?W)" by (rule N_cons [OF vx presD(1) [OF p]])
  have sub: "?W\<subseteq>base_set" using presD(4) [OF p] x by blast
  from presI [OF w s sub consI1] obtain q where q: "q\<in>presentations(x)" "fst(q)=?W" by blast
  note wf = pres_wf [OF q(1)]
  have "highest(y) \<le> score(y,q)" unfolding m by (rule rk_mono [OF wf]) (unfold q(2), blast)
  also have "score(y,q) < score(x,q)" by (rule rk_less [OF wf]) (use yx q(2) presD(5) [OF p] in auto)
  also have "score(x,q) \<le> highest(x)" by (rule score_le [OF q(1)])
  finally show ?thesis .
qed

lemma well_founded: "wf(r)"
proof (rule wf_on_field_imp_wf, rule wf_onI)
  fix Z x assume x: "x\<in>Z" and step: "\<forall>u\<in>Z. \<exists>v\<in>Z. \<langle>v,u\<rangle>\<in>r"
  let ?D = "{highest(u). u\<in>Z}"
  have ne: "?D\<noteq>0" using x by blast
  from foundation [of ?D] ne obtain a where a: "a\<in>?D" "\<forall>y\<in>a. y\<notin>?D" by blast
  then obtain u where u: "u\<in>Z" "a=highest(u)" by blast
  from bspec [OF step u(1)] obtain v where v: "v\<in>Z" "\<langle>v,u\<rangle>\<in>r" by blast
  have "highest(v)\<in>a" unfolding u(2) by (rule ltD [OF highest_less [OF v(2)]])
  with a(2) v(1) show False by blast
qed

end

context ground
begin

theorem ground_wf:
  assumes w: "WOC_in(V)" and r: "V(r)"
    and no_chain: "\<And>h. V(h) \<Longrightarrow> h \<in> nat \<rightarrow> field(r) \<Longrightarrow> (\<forall>n\<in>nat. \<langle>h`succ(n),h`n\<rangle>\<in>r) \<Longrightarrow> False"
  shows "wf(r)"
proof -
  interpret ground_chain_free V r by unfold_locales (rule r, rule w, rule no_chain)
  show ?thesis by (rule well_founded)
qed

end

end
