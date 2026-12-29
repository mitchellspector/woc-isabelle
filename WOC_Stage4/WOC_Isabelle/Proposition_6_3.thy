theory Proposition_6_3
  imports WOC_Main_Theorem
begin

text \<open>
  Proposition 6.3 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433):

    Assume WOC and SVC(T) for some set T. Then there is a well-orderable unbounded family of functions
    from \<omega> to \<omega>.

  The proof here differs from the paper's, which uses ordinal definability. SVC(T) gives a covering
  function on T directly, so that the theorem \<open>Theorem_A_from_cover\<close> applies. Here is the covering
  function. Let F map \<eta> \<times> T onto the set of all well-ordered subsets of Z = T \<times> (\<omega> \<rightarrow> \<omega>). For x \<in> T let
  C_x be the union of the sets F(\<xi>,x) for \<xi> < \<eta>, ordered first by the least \<xi> and then by F(\<xi>,x). Every
  well-orderable W \<subseteq> Z is some F(\<xi>,x), so W \<subseteq> C_x.

  The paper's set S is called T here, because S already stands for the shift. Every step is proved, and
  the theories imported do not include the axiom of choice.
\<close>

text \<open>Blass's axiom of small violations of choice, with witness \<open>T\<close>: every nonempty set is the image of
  \<open>\<eta> \<times> T\<close> under some function, for some ordinal \<open>\<eta>\<close>.\<close>

definition SVC :: "i \<Rightarrow> o"
  where "SVC(T) \<equiv> \<forall>a. a \<noteq> 0 \<longrightarrow> (\<exists>\<eta> f. Ord(\<eta>) \<and> f \<in> surj(\<eta> \<times> T, a))"

section \<open>Unions of well-ordered sets, with an explicit order\<close>

definition union_order :: "[i, i\<Rightarrow>i, i\<Rightarrow>i] \<Rightarrow> i"
  where "union_order(\<sigma>,W,s) \<equiv>
    rvimage(\<Union>\<beta>\<in>\<sigma>. W(\<beta>),
      \<lambda>u \<in> (\<Union>\<beta>\<in>\<sigma>. W(\<beta>)). \<langle>\<mu> \<beta>. \<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>),
        ordermap(W(\<mu> \<beta>. \<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>)), s(\<mu> \<beta>. \<beta> \<in> \<sigma> \<and> u \<in> W(\<beta>)))`u\<rangle>,
      rmult(\<sigma>, Memrel(\<sigma>), \<Union>\<beta>\<in>\<sigma>. ordertype(W(\<beta>), s(\<beta>)), Memrel(\<Union>\<beta>\<in>\<sigma>. ordertype(W(\<beta>), s(\<beta>)))))"

lemma union_order_wo:
  assumes \<sigma>: "Ord(\<sigma>)" and wo: "\<And>\<beta>. \<beta> \<in> \<sigma> \<Longrightarrow> well_ord(W(\<beta>), s(\<beta>))"
  shows "well_ord(\<Union>\<beta>\<in>\<sigma>. W(\<beta>), union_order(\<sigma>,W,s))"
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
  then show ?thesis unfolding union_order_def
    using well_ord_rmult [OF well_ord_Memrel [OF \<sigma>] well_ord_Memrel [OF \<rho>]] by (rule well_ord_rvimage)
qed

section \<open>A covering function from SVC\<close>

lemma covering_from_SVC:
  assumes svc: "SVC(T)" shows "\<exists>C Q. covering_function(T,C,Q)"
proof -
  let ?Z = "T \<times> (\<omega> \<rightarrow> \<omega>)"
  let ?U = "{p \<in> Pow(?Z) \<times> Pow(?Z \<times> ?Z). well_ord(fst(p), snd(p))}"
  have "\<langle>0,0\<rangle> \<in> ?U" by (simp add: well_ord_0)
  then have "?U \<noteq> 0" by blast
  with svc obtain \<eta> f where \<eta>: "Ord(\<eta>)" and f: "f \<in> surj(\<eta> \<times> T, ?U)" unfolding SVC_def by blast
  let ?A = "\<lambda>x \<xi>. fst(f`\<langle>\<xi>,x\<rangle>)" and ?r = "\<lambda>x \<xi>. snd(f`\<langle>\<xi>,x\<rangle>)"
  have fU: "f`\<langle>\<xi>,x\<rangle> \<in> ?U" if "\<xi> \<in> \<eta>" "x \<in> T" for \<xi> x
    by (rule apply_type [OF surj_is_fun [OF f] SigmaI [OF that]])
  have sub: "?A(x,\<xi>) \<subseteq> ?Z" if "\<xi> \<in> \<eta>" "x \<in> T" for x \<xi> using CollectD1 [OF fU [OF that]] by auto
  have wo: "well_ord(?A(x,\<xi>), ?r(x,\<xi>))" if "\<xi> \<in> \<eta>" "x \<in> T" for x \<xi> by (rule CollectD2 [OF fU [OF that]])
  let ?C = "\<lambda>x\<in>T. \<Union>\<xi>\<in>\<eta>. ?A(x,\<xi>)" and ?Q = "\<lambda>x\<in>T. union_order(\<eta>, ?A(x), ?r(x))"
  have "covering_function(T, ?C, ?Q)" unfolding covering_function_def
  proof (intro conjI ballI allI impI)
    fix x assume x: "x \<in> T"
    show "?C`x \<subseteq> ?Z" unfolding beta [OF x] using sub [OF _ x] by (rule UN_least)
    show "well_ord(?C`x, ?Q`x)" unfolding beta [OF x] using \<eta> wo [OF _ x] by (rule union_order_wo)
  next
    fix W assume "W \<subseteq> ?Z \<and> (\<exists>r. well_ord(W,r))"
    then obtain r where W: "W \<subseteq> ?Z" and r: "well_ord(W,r)" by blast
    have "well_ord(W, r \<inter> W \<times> W)" using r by (rule well_ord_Int_iff [THEN iffD2])
    then have "\<langle>W, r \<inter> W \<times> W\<rangle> \<in> ?U" using W by auto
    then obtain z where z: "z \<in> \<eta> \<times> T" and fz: "f`z = \<langle>W, r \<inter> W \<times> W\<rangle>" using f unfolding surj_def by blast
    from z obtain \<xi> x where \<xi>: "\<xi> \<in> \<eta>" and x: "x \<in> T" and zz: "z = \<langle>\<xi>,x\<rangle>" by blast
    have "?A(x,\<xi>) = W" using fz unfolding zz by simp
    then have "W \<subseteq> ?C`x" unfolding beta [OF x] using \<xi> by blast
    then show "\<exists>x\<in>T. W \<subseteq> ?C`x" using x ..
  qed
  then show ?thesis by blast
qed

section \<open>Proposition 6.3\<close>

theorem Proposition_6_3:
  assumes woc: "WOC" and svc: "SVC(T)"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
proof -
  from covering_from_SVC [OF svc] obtain C Q where "covering_function(T,C,Q)" by blast
  with woc show ?thesis by (rule Theorem_A_from_cover)
qed

end
