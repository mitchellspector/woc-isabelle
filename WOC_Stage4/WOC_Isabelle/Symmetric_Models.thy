theory Symmetric_Models
  imports Symmetric_Systems
begin

text \<open>
  Symmetric systems and symmetric extensions.

  Let \<open>M\<close> be an inner model, \<open>(P,leq,top)\<close> a forcing notion in \<open>M\<close> with a group \<open>Gr\<close> of automorphisms in \<open>M\<close> and a normal
  filter \<open>Fl\<close> of subgroups in \<open>M\<close>, and let \<open>G\<close> be generic over \<open>M\<close>. The values of the hereditarily symmetric names of \<open>M\<close>
  form an inner model that includes \<open>M\<close>. For the group whose only element is the identity this is \<open>M[G]\<close>.

  This is the symmetric model theorem that the paper takes from the literature. It is proved here directly, with a
  forcing relation for first-order formulas in which the quantifiers range over a set of names.
\<close>

section \<open>The truth lemma for equality and membership\<close>

text \<open>A set of conditions is open if it contains all extensions of its members.\<close>

definition open_set :: "[i,i,i] \<Rightarrow> o"
  where "open_set(P,leq,A) \<equiv> A \<subseteq> P \<and> (\<forall>p\<in>A. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<in> A)"

lemma open_D: "open_set(P,leq,A) \<Longrightarrow> p \<in> A \<Longrightarrow> q \<in> P \<Longrightarrow> \<langle>q,p\<rangle> \<in> leq \<Longrightarrow> q \<in> A" "open_set(P,leq,A) \<Longrightarrow> p \<in> A \<Longrightarrow> p \<in> P"
  unfolding open_set_def by blast+

lemma forcing_notionD:
  assumes "forcing_notion(P,leq,top)"
  shows "top \<in> P" "p \<in> P \<Longrightarrow> \<langle>p,p\<rangle> \<in> leq" "p \<in> P \<Longrightarrow> \<langle>p,top\<rangle> \<in> leq"
    "p \<in> P \<Longrightarrow> q \<in> P \<Longrightarrow> r \<in> P \<Longrightarrow> \<langle>p,q\<rangle> \<in> leq \<Longrightarrow> \<langle>q,r\<rangle> \<in> leq \<Longrightarrow> \<langle>p,r\<rangle> \<in> leq" "leq \<subseteq> P \<times> P"
  using assms unfolding forcing_notion_def by blast+

lemma open_none_below: assumes P: "forcing_notion(P,leq,top)" shows "open_set(P,leq,none_below(P,leq,A))"
  unfolding open_set_def none_below_def
proof (intro conjI ballI impI CollectI)
  fix p q r assume p: "p \<in> {p\<in>P. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<notin> A}" and q: "q \<in> P" "\<langle>q,p\<rangle> \<in> leq" and r: "r \<in> P" "\<langle>r,q\<rangle> \<in> leq"
  have "\<langle>r,p\<rangle> \<in> leq" using r(1) q(1) CollectD1 [OF p] r(2) q(2) by (rule forcing_notionD(4) [OF P])
  then show "r \<notin> A" using CollectD2 [OF p] r(1) by blast
qed blast+

lemma open_forces_equal: "forcing_notion(P,leq,top) \<Longrightarrow> open_set(P,leq,forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>))"
  by (subst forces_equal_none) (rule open_none_below)

lemma open_forces_member: "forcing_notion(P,leq,top) \<Longrightarrow> open_set(P,leq,forces_member(P,leq,\<tau>,\<sigma>))"
  unfolding forces_member_none by (rule open_none_below)

lemma open_Un: "open_set(P,leq,A) \<Longrightarrow> open_set(P,leq,B) \<Longrightarrow> open_set(P,leq,A \<union> B)"
  unfolding open_set_def by blast

lemma open_Int: "open_set(P,leq,A) \<Longrightarrow> open_set(P,leq,B) \<Longrightarrow> open_set(P,leq,A \<inter> B)"
  unfolding open_set_def by blast

lemma open_UN: "(\<And>x. x \<in> I \<Longrightarrow> open_set(P,leq,A(x))) \<Longrightarrow> open_set(P,leq,\<Union>x\<in>I. A(x))"
  unfolding open_set_def by blast

lemma open_cone:
  assumes P: "forcing_notion(P,leq,top)" and s: "s \<in> P" and A: "open_set(P,leq,A)"
  shows "open_set(P,leq,{q\<in>P. \<langle>q,s\<rangle> \<in> leq \<and> q \<in> A})"
  using A forcing_notionD(4) [OF P _ _ s] unfolding open_set_def by blast

locale generic = inner M for M :: "i \<Rightarrow> o" +
  fixes P leq top G
  assumes PM: "M(P)" and leqM: "M(leq)" and notion: "forcing_notion(P,leq,top)" and gen: "generic_over(M,P,leq,G)"
begin

lemma G_P: "p \<in> G \<Longrightarrow> p \<in> P"
  using gen unfolding generic_over_def filter_on_def by blast

lemma G_up: "p \<in> G \<Longrightarrow> q \<in> P \<Longrightarrow> \<langle>p,q\<rangle> \<in> leq \<Longrightarrow> q \<in> G"
  using gen unfolding generic_over_def filter_on_def by blast

lemma G_common: "p \<in> G \<Longrightarrow> q \<in> G \<Longrightarrow> \<exists>r\<in>G. \<langle>r,p\<rangle> \<in> leq \<and> \<langle>r,q\<rangle> \<in> leq"
  using gen unfolding generic_over_def filter_on_def by blast

lemma G_dense: "M(D) \<Longrightarrow> dense_in(P,leq,D) \<Longrightarrow> \<exists>p\<in>G. p \<in> D"
  using gen unfolding generic_over_def by blast

lemma G_top: "top \<in> G"
proof -
  from gen obtain p where p: "p \<in> G" unfolding generic_over_def filter_on_def by blast
  show ?thesis using p forcing_notionD(1) [OF notion] forcing_notionD(3) [OF notion G_P [OF p]] by (rule G_up)
qed

lemmas FN_P = FN_const [OF PM] and FN_leq = FN_const [OF leqM]

text \<open>\<open>G\<close> meets the set of conditions that have no extension in \<open>A\<close> if and only if it does not meet \<open>A\<close>.\<close>

lemma meets_none:
  assumes A: "M(A)" "open_set(P,leq,A)" shows "(\<exists>p\<in>G. p \<in> none_below(P,leq,A)) \<longleftrightarrow> \<not> (\<exists>p\<in>G. p \<in> A)"
proof
  assume "\<exists>p\<in>G. p \<in> none_below(P,leq,A)"
  then obtain p where p: "p \<in> G" "p \<in> none_below(P,leq,A)" ..
  show "\<not> (\<exists>p\<in>G. p \<in> A)"
  proof
    assume "\<exists>p\<in>G. p \<in> A"
    then obtain q where q: "q \<in> G" "q \<in> A" ..
    from G_common [OF p(1) q(1)] obtain r where r: "r \<in> G" "\<langle>r,p\<rangle> \<in> leq" "\<langle>r,q\<rangle> \<in> leq" by blast
    have "r \<in> A" using A(2) q(2) G_P [OF r(1)] r(3) by (rule open_D(1))
    then show False using p(2) G_P [OF r(1)] r(2) unfolding none_below_def by blast
  qed
next
  assume n: "\<not> (\<exists>p\<in>G. p \<in> A)"
  let ?D = "none_below(P,leq,A) \<union> A"
  have "M(?D)" by (rule N_by, intro closure FN_P FN_leq FN_const [OF A(1)])
  moreover have "dense_in(P,leq,?D)" unfolding dense_in_def
  proof (intro conjI ballI)
    show "?D \<subseteq> P" using A(2) unfolding open_set_def none_below_def by blast
    fix p assume p: "p \<in> P"
    show "\<exists>d\<in>?D. \<langle>d,p\<rangle> \<in> leq"
    proof (cases "\<exists>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> q \<in> A")
      case True then show ?thesis by blast
    next
      case False
      then have "p \<in> ?D" using p unfolding none_below_def by blast
      then show ?thesis using forcing_notionD(2) [OF notion p] by blast
    qed
  qed
  ultimately have "\<exists>p\<in>G. p \<in> ?D" by (rule G_dense)
  then show "\<exists>p\<in>G. p \<in> none_below(P,leq,A)" using n by blast
qed

lemma meets_Int: assumes A: "open_set(P,leq,A)" and B: "open_set(P,leq,B)"
  shows "(\<exists>p\<in>G. p \<in> A \<inter> B) \<longleftrightarrow> (\<exists>p\<in>G. p \<in> A) \<and> (\<exists>p\<in>G. p \<in> B)"
proof (intro iffI conjI)
  assume "(\<exists>p\<in>G. p \<in> A) \<and> (\<exists>p\<in>G. p \<in> B)"
  then obtain p q where p: "p \<in> G" "p \<in> A" and q: "q \<in> G" "q \<in> B" by blast
  from G_common [OF p(1) q(1)] obtain r where r: "r \<in> G" "\<langle>r,p\<rangle> \<in> leq" "\<langle>r,q\<rangle> \<in> leq" by blast
  have "r \<in> A" using A p(2) G_P [OF r(1)] r(2) by (rule open_D(1))
  moreover have "r \<in> B" using B q(2) G_P [OF r(1)] r(3) by (rule open_D(1))
  ultimately show "\<exists>p\<in>G. p \<in> A \<inter> B" using r(1) by blast
qed blast+

lemma meets_cone: assumes s: "s \<in> P" and A: "open_set(P,leq,A)"
  shows "(\<exists>p\<in>G. p \<in> {q\<in>P. \<langle>q,s\<rangle> \<in> leq \<and> q \<in> A}) \<longleftrightarrow> s \<in> G \<and> (\<exists>p\<in>G. p \<in> A)"
proof (intro iffI conjI)
  assume "s \<in> G \<and> (\<exists>p\<in>G. p \<in> A)"
  then obtain p where p: "p \<in> G" "p \<in> A" and s: "s \<in> G" by blast
  from G_common [OF p(1) s] obtain r where r: "r \<in> G" "\<langle>r,p\<rangle> \<in> leq" "\<langle>r,s\<rangle> \<in> leq" by blast
  have "r \<in> A" using A p(2) G_P [OF r(1)] r(2) by (rule open_D(1))
  then show "\<exists>p\<in>G. p \<in> {q\<in>P. \<langle>q,s\<rangle> \<in> leq \<and> q \<in> A}" using r G_P by blast
next
  assume "\<exists>p\<in>G. p \<in> {q\<in>P. \<langle>q,s\<rangle> \<in> leq \<and> q \<in> A}"
  then obtain p where p: "p \<in> G" "\<langle>p,s\<rangle> \<in> leq" "p \<in> A" by blast
  show "s \<in> G" using p(1) s p(2) by (rule G_up)
  show "\<exists>p\<in>G. p \<in> A" using p by blast
qed

lemma name_D: assumes n: "P_name(P,\<tau>)" "M(\<tau>)" and u: "u \<in> \<tau>"
  shows "u = \<langle>fst(u),snd(u)\<rangle>" "snd(u) \<in> P" "P_name(P,fst(u))" "M(fst(u))"
proof -
  from P_name_mem [OF n(1) u] obtain \<sigma> p where "u = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "P_name(P,\<sigma>)" by blast
  then show "u = \<langle>fst(u),snd(u)\<rangle>" "snd(u) \<in> P" "P_name(P,fst(u))" by simp_all
  show "M(fst(u))" using mem_N [OF u n(2)] by (rule N_fst)
qed

lemma val_iff: assumes n: "P_name(P,\<tau>)" shows "x \<in> val(G,\<tau>) \<longleftrightarrow> (\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> x = val(G,fst(u)))"
proof
  assume "x \<in> val(G,\<tau>)"
  then obtain \<sigma> p where "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "p \<in> G" "x = val(G,\<sigma>)" unfolding val_mem by blast
  then show "\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> x = val(G,fst(u))" by (intro bexI [of _ "\<langle>\<sigma>,p\<rangle>"]) simp_all
next
  assume "\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> x = val(G,fst(u))"
  then obtain u where u: "u \<in> \<tau>" "snd(u) \<in> G" "x = val(G,fst(u))" by blast
  from P_name_mem [OF n u(1)] obtain \<sigma> p where "u = \<langle>\<sigma>,p\<rangle>" by blast
  with u show "x \<in> val(G,\<tau>)" unfolding val_mem by auto
qed

text \<open>The open sets that occur in the definition\<close>

lemma meets_family:
  assumes \<sigma>: "P_name(P,\<sigma>)" "M(\<sigma>)"
    and E: "\<And>v. v \<in> \<sigma> \<Longrightarrow> open_set(P,leq,E(v))" "\<And>v. v \<in> \<sigma> \<Longrightarrow> (\<exists>p\<in>G. p \<in> E(v)) \<longleftrightarrow> x = val(G,fst(v))"
  shows "open_set(P,leq,\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})"
    "(\<exists>p\<in>G. p \<in> (\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})) \<longleftrightarrow> x \<in> val(G,\<sigma>)"
proof -
  show "open_set(P,leq,\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})"
    using name_D(2) [OF \<sigma>] E(1) by (intro open_UN open_cone [OF notion])
  have "(\<exists>p\<in>G. p \<in> (\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})) \<longleftrightarrow> (\<exists>v\<in>\<sigma>. \<exists>p\<in>G. p \<in> {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})"
    by blast
  also have "\<dots> \<longleftrightarrow> (\<exists>v\<in>\<sigma>. snd(v) \<in> G \<and> x = val(G,fst(v)))"
    using meets_cone [OF name_D(2) [OF \<sigma>] E(1)] E(2) by (intro bex_cong refl) simp
  also have "\<dots> \<longleftrightarrow> x \<in> val(G,\<sigma>)" by (rule iff_sym [OF val_iff [OF \<sigma>(1)]])
  finally show "(\<exists>p\<in>G. p \<in> (\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> E(v)})) \<longleftrightarrow> x \<in> val(G,\<sigma>)" .
qed

lemma meets_not_family:
  assumes \<tau>: "P_name(P,\<tau>)" "M(\<tau>)"
    and B: "\<And>u. u \<in> \<tau> \<Longrightarrow> open_set(P,leq,B(u))" "\<And>u. u \<in> \<tau> \<Longrightarrow> M(B(u))" "\<And>u. u \<in> \<tau> \<Longrightarrow> (\<exists>p\<in>G. p \<in> B(u)) \<longleftrightarrow> val(G,fst(u)) \<in> y"
  shows "open_set(P,leq,\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})"
    "(\<exists>p\<in>G. p \<in> (\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})) \<longleftrightarrow> \<not> val(G,\<tau>) \<subseteq> y"
proof -
  show "open_set(P,leq,\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})"
    using name_D(2) [OF \<tau>] by (intro open_UN open_cone [OF notion] open_none_below [OF notion])
  have "(\<exists>p\<in>G. p \<in> (\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})) \<longleftrightarrow>
      (\<exists>u\<in>\<tau>. \<exists>p\<in>G. p \<in> {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})" by blast
  also have "\<dots> \<longleftrightarrow> (\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> \<not> val(G,fst(u)) \<in> y)"
    using meets_cone [OF name_D(2) [OF \<tau>] open_none_below [OF notion]] meets_none [OF B(2,1)] B(3)
    by (intro bex_cong refl) simp
  also have "\<dots> \<longleftrightarrow> \<not> val(G,\<tau>) \<subseteq> y"
  proof
    assume "\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> \<not> val(G,fst(u)) \<in> y"
    then obtain u where u: "u \<in> \<tau>" "snd(u) \<in> G" "val(G,fst(u)) \<notin> y" by blast
    have "val(G,fst(u)) \<in> val(G,\<tau>)" unfolding val_iff [OF \<tau>(1)] using u(1,2) by blast
    then show "\<not> val(G,\<tau>) \<subseteq> y" using u(3) by blast
  next
    assume "\<not> val(G,\<tau>) \<subseteq> y"
    then obtain x where x: "x \<in> val(G,\<tau>)" "x \<notin> y" by blast
    from x(1) obtain u where "u \<in> \<tau>" "snd(u) \<in> G" "x = val(G,fst(u))" unfolding val_iff [OF \<tau>(1)] by blast
    then show "\<exists>u\<in>\<tau>. snd(u) \<in> G \<and> \<not> val(G,fst(u)) \<in> y" using x(2) by blast
  qed
  finally show "(\<exists>p\<in>G. p \<in> (\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,B(u))})) \<longleftrightarrow> \<not> val(G,\<tau>) \<subseteq> y" .
qed

lemma meets_Un: "(\<exists>p\<in>G. p \<in> A \<union> B) \<longleftrightarrow> (\<exists>p\<in>G. p \<in> A) \<or> (\<exists>p\<in>G. p \<in> B)"
  by blast

lemma subset_both: "\<not> (\<not> a \<subseteq> b \<or> \<not> b \<subseteq> a) \<longleftrightarrow> a = b"
  by blast

lemma truth_equal_all:
  "\<forall>\<sigma>. M(\<tau>) \<and> M(\<sigma>) \<and> P_name(P,\<tau>) \<and> P_name(P,\<sigma>) \<longrightarrow>
    ((\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)) \<longleftrightarrow> val(G,\<tau>) = val(G,\<sigma>))"
proof (rule name_induct [of _ \<tau>], intro allI impI, elim conjE)
  fix \<tau> \<sigma>
  assume IH: "\<And>\<rho> p. \<langle>\<rho>,p\<rangle> \<in> \<tau> \<Longrightarrow> \<forall>\<sigma>. M(\<rho>) \<and> M(\<sigma>) \<and> P_name(P,\<rho>) \<and> P_name(P,\<sigma>) \<longrightarrow>
      ((\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<rho>,\<sigma>\<rangle>)) \<longleftrightarrow> val(G,\<rho>) = val(G,\<sigma>))"
    and M: "M(\<tau>)" "M(\<sigma>)" and n: "P_name(P,\<tau>)" "P_name(P,\<sigma>)"
  let ?E = "\<lambda>u v. forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)"
  have E: "(\<exists>p\<in>G. p \<in> ?E(u,v)) \<longleftrightarrow> val(G,fst(u)) = val(G,fst(v))" if u: "u \<in> \<tau>" and v: "v \<in> \<sigma>" for u v
  proof -
    have "\<langle>fst(u),snd(u)\<rangle> \<in> \<tau>" using u name_D(1) [OF n(1) M(1) u] by simp
    from IH [OF this] show ?thesis using name_D(3,4) [OF n(1) M(1) u] name_D(3,4) [OF n(2) M(2) v] by blast
  qed
  have Eo: "open_set(P,leq,?E(u,v))" for u v by (rule open_forces_equal [OF notion])
  let ?B = "\<lambda>u. \<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)}"
  let ?C = "\<lambda>v. \<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)}"
  have B: "open_set(P,leq,?B(u))" "(\<exists>p\<in>G. p \<in> ?B(u)) \<longleftrightarrow> val(G,fst(u)) \<in> val(G,\<sigma>)" if u: "u \<in> \<tau>" for u
    by (rule meets_family [OF n(2) M(2)], rule Eo, erule E [OF u])+
  have C: "open_set(P,leq,?C(v))" "(\<exists>p\<in>G. p \<in> ?C(v)) \<longleftrightarrow> val(G,fst(v)) \<in> val(G,\<tau>)" if v: "v \<in> \<sigma>" for v
    by (rule meets_family [OF n(1) M(1)], rule Eo, rule iff_trans [OF E [OF _ v] eq_commute], assumption)+
  have uM: "M(u)" if "u \<in> \<tau>" for u using that M(1) by (rule mem_N)
  have vM: "M(v)" if "v \<in> \<sigma>" for v using that M(2) by (rule mem_N)
  note c = FN_P FN_leq FN_const [OF M(1)] FN_const [OF M(2)]
  have BM: "M(?B(u))" if "u \<in> \<tau>" for u by (rule N_by, intro closure c FN_const [OF uM [OF that]])
  have CM: "M(?C(v))" if "v \<in> \<sigma>" for v by (rule N_by, intro closure c FN_const [OF vM [OF that]])
  let ?A1 = "\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,?B(u))}"
  let ?A2 = "\<Union>v\<in>\<sigma>. {q\<in>P. \<langle>q,snd(v)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,?C(v))}"
  note A1 = meets_not_family [OF n(1) M(1) B(1) BM B(2)]
  note A2 = meets_not_family [OF n(2) M(2) C(1) CM C(2)]
  have o: "open_set(P,leq,?A1 \<union> ?A2)" using A1(1) A2(1) by (rule open_Un)
  have AM: "M(?A1 \<union> ?A2)" by (rule N_by, intro closure c)
  have "(\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)) \<longleftrightarrow> (\<exists>p\<in>G. p \<in> none_below(P,leq,?A1 \<union> ?A2))"
    by (subst forces_equal_none) (rule iff_refl)
  also have "\<dots> \<longleftrightarrow> \<not> (\<exists>p\<in>G. p \<in> ?A1 \<union> ?A2)" using AM o by (rule meets_none)
  also have "\<dots> \<longleftrightarrow> \<not> (\<not> val(G,\<tau>) \<subseteq> val(G,\<sigma>) \<or> \<not> val(G,\<sigma>) \<subseteq> val(G,\<tau>))"
    by (simp only: meets_Un A1(2) A2(2))
  also have "\<dots> \<longleftrightarrow> val(G,\<tau>) = val(G,\<sigma>)" by (rule subset_both)
  finally show "(\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)) \<longleftrightarrow> val(G,\<tau>) = val(G,\<sigma>)" .
qed

theorem truth_equal:
  "M(\<tau>) \<Longrightarrow> M(\<sigma>) \<Longrightarrow> P_name(P,\<tau>) \<Longrightarrow> P_name(P,\<sigma>) \<Longrightarrow>
    (\<exists>p\<in>G. p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)) \<longleftrightarrow> val(G,\<tau>) = val(G,\<sigma>)"
  using truth_equal_all by blast

theorem truth_member:
  assumes M: "M(\<tau>)" "M(\<sigma>)" and n: "P_name(P,\<tau>)" "P_name(P,\<sigma>)"
  shows "(\<exists>p\<in>G. p \<in> forces_member(P,leq,\<tau>,\<sigma>)) \<longleftrightarrow> val(G,\<tau>) \<in> val(G,\<sigma>)"
proof -
  let ?B = "\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<tau>,fst(v)\<rangle>)}"
  have B: "open_set(P,leq,?B)" "(\<exists>p\<in>G. p \<in> ?B) \<longleftrightarrow> val(G,\<tau>) \<in> val(G,\<sigma>)"
    by (rule meets_family [OF n(2) M(2)], rule open_forces_equal [OF notion],
      rule truth_equal [OF M(1) name_D(4) [OF n(2) M(2)] n(1) name_D(3) [OF n(2) M(2)]], assumption+)+
  have BM: "M(?B)" by (rule N_by, intro closure FN_P FN_leq FN_const [OF M(1)] FN_const [OF M(2)])
  have NM: "M(none_below(P,leq,?B))" by (rule N_by, intro closure FN_P FN_leq FN_const [OF BM])
  have "(\<exists>p\<in>G. p \<in> forces_member(P,leq,\<tau>,\<sigma>)) \<longleftrightarrow> \<not> (\<exists>p\<in>G. p \<in> none_below(P,leq,?B))"
    unfolding forces_member_none using NM open_none_below [OF notion] by (rule meets_none)
  also have "\<dots> \<longleftrightarrow> (\<exists>p\<in>G. p \<in> ?B)" using meets_none [OF BM B(1)] by blast
  also have "\<dots> \<longleftrightarrow> val(G,\<tau>) \<in> val(G,\<sigma>)" by (rule B(2))
  finally show ?thesis .
qed

end

section \<open>A forcing relation for first-order formulas\<close>

text \<open>\<open>forces_in(P,leq,T,p)`e\<close> is the set of all conditions that force the formula \<open>p\<close> of the names in the list \<open>e\<close>, when all
  quantifiers range over the set \<open>T\<close> of names.\<close>

consts forces_in :: "[i,i,i,i] \<Rightarrow> i"
primrec
  "forces_in(P,leq,T,Member(x,y)) = (\<lambda>e\<in>list(T). forces_member(P,leq,nth(x,e),nth(y,e)))"
  "forces_in(P,leq,T,Equal(x,y)) = (\<lambda>e\<in>list(T). forces_equal(P,leq,\<langle>nth(x,e),nth(y,e)\<rangle>))"
  "forces_in(P,leq,T,Nand(p,q)) = (\<lambda>e\<in>list(T). none_below(P,leq, forces_in(P,leq,T,p)`e \<inter> forces_in(P,leq,T,q)`e))"
  "forces_in(P,leq,T,Forall(p)) = (\<lambda>e\<in>list(T). none_below(P,leq, \<Union>\<tau>\<in>T. none_below(P,leq, forces_in(P,leq,T,p)`Cons(\<tau>,e))))"

lemma open_forces_in:
  assumes P: "forcing_notion(P,leq,top)" and p: "p \<in> formula" and e: "e \<in> list(T)"
  shows "open_set(P,leq,forces_in(P,leq,T,p)`e)"
  using p by cases (simp_all add: e open_none_below [OF P] open_forces_equal [OF P] open_forces_member [OF P])

lemma nth_map_0:
  assumes f: "f(0) = 0" and e: "e \<in> list(A)" shows "n \<in> nat \<Longrightarrow> nth(n,map(f,e)) = f(nth(n,e))"
  using e
proof (induct arbitrary: n set: list)
  case Nil then show ?case by (simp add: nth_def f)
next
  case (Cons a l)
  from \<open>n \<in> nat\<close> show ?case by (cases rule: natE) (simp_all add: Cons.hyps)
qed

context generic
begin

lemma forces_in_M: assumes T: "M(T)" shows "p \<in> formula \<Longrightarrow> M(forces_in(P,leq,T,p))"
proof (induct set: formula)
  case (Member x y)
  let ?t = "\<lambda>l\<in>list(T). \<lambda>n\<in>nat. nth(n,l)"
  have t: "M(?t)" using FN_N [OF FN_nth_table [OF FN_const [OF T]] N_0] .
  have "forces_in(P,leq,T,Member(x,y)) = (\<lambda>e\<in>list(T). forces_member(P,leq,?t`e`x,?t`e`y))"
    unfolding forces_in.simps by (rule lam_cong [OF refl]) (simp add: Member)
  also have "M(\<dots>)" by (rule N_by, intro closure FN_P FN_leq FN_const [OF T] FN_const [OF t]
      FN_const [OF nat_K [OF Member(1)]] FN_const [OF nat_K [OF Member(2)]])
  finally show ?case .
next
  case (Equal x y)
  let ?t = "\<lambda>l\<in>list(T). \<lambda>n\<in>nat. nth(n,l)"
  have t: "M(?t)" using FN_N [OF FN_nth_table [OF FN_const [OF T]] N_0] .
  have "forces_in(P,leq,T,Equal(x,y)) = (\<lambda>e\<in>list(T). forces_equal(P,leq,\<langle>?t`e`x,?t`e`y\<rangle>))"
    unfolding forces_in.simps by (rule lam_cong [OF refl]) (simp add: Equal)
  also have "M(\<dots>)" by (rule N_by, intro closure FN_P FN_leq FN_const [OF T] FN_const [OF t]
      FN_const [OF nat_K [OF Equal(1)]] FN_const [OF nat_K [OF Equal(2)]])
  finally show ?case .
next
  case (Nand p q)
  show ?case unfolding forces_in.simps
    by (rule N_by, intro closure FN_P FN_leq FN_const [OF T] FN_const [OF Nand(2)] FN_const [OF Nand(4)])
next
  case (Forall p)
  show ?case unfolding forces_in.simps
    by (rule N_by, intro closure FN_P FN_leq FN_const [OF T] FN_const [OF Forall(2)])
qed

lemma list_name: assumes T: "M(T)" "\<forall>\<tau>\<in>T. P_name(P,\<tau>)" and e: "e \<in> list(T)" and n: "n \<in> nat"
  shows "M(nth(n,e))" "P_name(P,nth(n,e))"
proof -
  have "nth(n,e) = 0 \<or> nth(n,e) \<in> T" using e n
  proof (induct arbitrary: n set: list)
    case Nil then show ?case by (simp add: nth_def)
  next
    case (Cons a l)
    from \<open>n \<in> nat\<close> show ?case by (cases rule: natE) (use Cons in simp_all)
  qed
  moreover have "P_name(P,0)" by (rule P_name_I) simp
  ultimately show "M(nth(n,e))" "P_name(P,nth(n,e))" using T(2) mem_N [OF _ T(1)] N_0 by auto
qed

text \<open>The truth lemma\<close>

theorem truth_formula:
  assumes T: "M(T)" "\<forall>\<tau>\<in>T. P_name(P,\<tau>)" and p: "p \<in> formula"
  shows "\<forall>e\<in>list(T). (\<exists>q\<in>G. q \<in> forces_in(P,leq,T,p)`e) \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, p, map(val(G),e))"
  using p
proof (induct set: formula)
  case (Member x y)
  have v0: "val(G,0) = 0" using val_mem [of _ G 0] by blast
  show ?case
  proof
    fix e assume e: "e \<in> list(T)"
    have l: "map(val(G),e) \<in> list({val(G,\<tau>). \<tau> \<in> T})" using e by (rule map_type) blast
    have "(\<exists>q\<in>G. q \<in> forces_in(P,leq,T,Member(x,y))`e) \<longleftrightarrow> val(G,nth(x,e)) \<in> val(G,nth(y,e))"
      using truth_member [OF list_name(1) [OF T e Member(1)] list_name(1) [OF T e Member(2)]
        list_name(2) [OF T e Member(1)] list_name(2) [OF T e Member(2)]] e by simp
    then show "(\<exists>q\<in>G. q \<in> forces_in(P,leq,T,Member(x,y))`e) \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Member(x,y), map(val(G),e))"
      using Member l e by (simp add: nth_map_0 [of "val(G)", OF v0 e])
  qed
next
  case (Equal x y)
  have v0: "val(G,0) = 0" using val_mem [of _ G 0] by blast
  show ?case
  proof
    fix e assume e: "e \<in> list(T)"
    have l: "map(val(G),e) \<in> list({val(G,\<tau>). \<tau> \<in> T})" using e by (rule map_type) blast
    have "(\<exists>q\<in>G. q \<in> forces_in(P,leq,T,Equal(x,y))`e) \<longleftrightarrow> val(G,nth(x,e)) = val(G,nth(y,e))"
      using truth_equal [OF list_name(1) [OF T e Equal(1)] list_name(1) [OF T e Equal(2)]
        list_name(2) [OF T e Equal(1)] list_name(2) [OF T e Equal(2)]] e by simp
    then show "(\<exists>q\<in>G. q \<in> forces_in(P,leq,T,Equal(x,y))`e) \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Equal(x,y), map(val(G),e))"
      using Equal l e by (simp add: nth_map_0 [of "val(G)", OF v0 e])
  qed
next
  case (Nand p q)
  show ?case
  proof
    fix e assume e: "e \<in> list(T)"
    let ?F = "\<lambda>p. forces_in(P,leq,T,p)`e"
    have l: "map(val(G),e) \<in> list({val(G,\<tau>). \<tau> \<in> T})" using e by (rule map_type) blast
    note o = open_forces_in [OF notion Nand(1) e] open_forces_in [OF notion Nand(3) e]
    have m: "M(?F(p) \<inter> ?F(q))"
      by (rule N_by, intro closure FN_const [OF forces_in_M [OF T(1) Nand(1)]] FN_const [OF forces_in_M [OF T(1) Nand(3)]]
        FN_const [OF list_N [OF T(1) e]])
    have "(\<exists>r\<in>G. r \<in> ?F(Nand(p,q))) \<longleftrightarrow> (\<exists>r\<in>G. r \<in> none_below(P,leq,?F(p) \<inter> ?F(q)))" using e by simp
    also have "\<dots> \<longleftrightarrow> \<not> (\<exists>r\<in>G. r \<in> ?F(p) \<inter> ?F(q))" using m open_Int [OF o] by (rule meets_none)
    also have "\<dots> \<longleftrightarrow> \<not> (sats({val(G,\<tau>). \<tau> \<in> T}, p, map(val(G),e)) \<and> sats({val(G,\<tau>). \<tau> \<in> T}, q, map(val(G),e)))"
      using meets_Int [OF o] Nand(2) [THEN bspec, OF e] Nand(4) [THEN bspec, OF e] by simp
    also have "\<dots> \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Nand(p,q), map(val(G),e))" using l by simp
    finally show "(\<exists>r\<in>G. r \<in> ?F(Nand(p,q))) \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Nand(p,q), map(val(G),e))" .
  qed
next
  case (Forall p)
  show ?case
  proof
    fix e assume e: "e \<in> list(T)"
    let ?F = "\<lambda>\<tau>. forces_in(P,leq,T,p)`Cons(\<tau>,e)"
    have l: "map(val(G),e) \<in> list({val(G,\<tau>). \<tau> \<in> T})" using e by (rule map_type) blast
    have o: "open_set(P,leq,?F(\<tau>))" if "\<tau> \<in> T" for \<tau> using that e by (intro open_forces_in [OF notion Forall(1)]) simp
    note F = forces_in_M [OF T(1) Forall(1)]
    have m: "M(?F(\<tau>))" if "\<tau> \<in> T" for \<tau>
      by (rule N_by, intro closure FN_const [OF F] FN_const [OF mem_N [OF that T(1)]] FN_const [OF list_N [OF T(1) e]])
    let ?A = "\<Union>\<tau>\<in>T. none_below(P,leq,?F(\<tau>))"
    have mA: "M(?A)"
      by (rule N_by, intro closure FN_P FN_leq FN_const [OF T(1)] FN_const [OF F] FN_const [OF list_N [OF T(1) e]])
    have oA: "open_set(P,leq,?A)" by (intro open_UN open_none_below [OF notion])
    have "(\<exists>r\<in>G. r \<in> forces_in(P,leq,T,Forall(p))`e) \<longleftrightarrow> (\<exists>r\<in>G. r \<in> none_below(P,leq,?A))" using e by simp
    also have "\<dots> \<longleftrightarrow> \<not> (\<exists>r\<in>G. r \<in> ?A)" using mA oA by (rule meets_none)
    also have "\<dots> \<longleftrightarrow> \<not> (\<exists>\<tau>\<in>T. \<exists>r\<in>G. r \<in> none_below(P,leq,?F(\<tau>)))" by blast
    also have "\<dots> \<longleftrightarrow> (\<forall>\<tau>\<in>T. \<exists>r\<in>G. r \<in> ?F(\<tau>))" using meets_none [OF m o] by simp
    also have "\<dots> \<longleftrightarrow> (\<forall>\<tau>\<in>T. sats({val(G,\<tau>). \<tau> \<in> T}, p, Cons(val(G,\<tau>),map(val(G),e))))"
      using Forall(2) e by (intro ball_cong refl) simp
    also have "\<dots> \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Forall(p), map(val(G),e))" using l by simp
    finally show "(\<exists>r\<in>G. r \<in> forces_in(P,leq,T,Forall(p))`e) \<longleftrightarrow> sats({val(G,\<tau>). \<tau> \<in> T}, Forall(p), map(val(G),e))" .
  qed
qed

end

section \<open>The forcing relation and automorphisms\<close>

lemma none_below_act:
  assumes a: "automorphism(P,leq,top,a)" and A: "\<And>q. q \<in> P \<Longrightarrow> a`q \<in> A' \<longleftrightarrow> q \<in> A" and p: "p \<in> P"
  shows "a`p \<in> none_below(P,leq,A') \<longleftrightarrow> p \<in> none_below(P,leq,A)"
proof -
  note d = automorphismD [OF a]
  have ap: "a`q \<in> P" if "q \<in> P" for q using d(2) that by (rule apply_type)
  have "(\<forall>q\<in>P. \<langle>q,a`p\<rangle> \<in> leq \<longrightarrow> q \<notin> A') \<longleftrightarrow> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<notin> A)"
  proof
    assume h: "\<forall>q\<in>P. \<langle>q,a`p\<rangle> \<in> leq \<longrightarrow> q \<notin> A'"
    show "\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<notin> A"
    proof (intro ballI impI)
      fix q assume q: "q \<in> P" "\<langle>q,p\<rangle> \<in> leq"
      then have "\<langle>a`q,a`p\<rangle> \<in> leq" using d(5) [OF q(1) p] by blast
      then have "a`q \<notin> A'" using h ap [OF q(1)] by blast
      then show "q \<notin> A" using A [OF q(1)] by blast
    qed
  next
    assume h: "\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<notin> A"
    show "\<forall>q\<in>P. \<langle>q,a`p\<rangle> \<in> leq \<longrightarrow> q \<notin> A'"
    proof (intro ballI impI)
      fix q assume q: "q \<in> P" "\<langle>q,a`p\<rangle> \<in> leq"
      let ?q = "converse(a)`q"
      have q': "?q \<in> P" "a`?q = q" using apply_type [OF d(3) q(1)] d(7) [OF q(1)] by blast+
      then have "\<langle>?q,p\<rangle> \<in> leq" using d(5) [OF q'(1) p] q(2) by simp
      then have "?q \<notin> A" using h q'(1) by blast
      then show "q \<notin> A'" using A [OF q'(1)] q'(2) by simp
    qed
  qed
  then show ?thesis unfolding none_below_def using p ap [OF p] by simp
qed

lemma cone_act:
  assumes a: "automorphism(P,leq,top,a)" and A: "\<And>q. q \<in> P \<Longrightarrow> a`q \<in> A' \<longleftrightarrow> q \<in> A" and s: "s \<in> P" and q: "q \<in> P"
  shows "a`q \<in> {q\<in>P. \<langle>q,a`s\<rangle> \<in> leq \<and> q \<in> A'} \<longleftrightarrow> q \<in> {q\<in>P. \<langle>q,s\<rangle> \<in> leq \<and> q \<in> A}"
  using automorphismD(5) [OF a q s] apply_type [OF automorphismD(2) [OF a] q] A [OF q] q by simp

lemma UN_act: "(\<Union>u\<in>act(a,\<tau>). F(u)) = (\<Union>u\<in>\<tau>. F(\<langle>act(a,fst(u)),a`snd(u)\<rangle>))"
  by (subst act_eq) blast

lemma UN_iff_act: "(\<And>u. u \<in> \<tau> \<Longrightarrow> x \<in> F(u) \<longleftrightarrow> y \<in> H(u)) \<Longrightarrow> x \<in> (\<Union>u\<in>\<tau>. F(u)) \<longleftrightarrow> y \<in> (\<Union>u\<in>\<tau>. H(u))"
  by blast

lemma forces_equal_act:
  assumes a: "automorphism(P,leq,top,a)"
  shows "\<forall>\<sigma>. P_name(P,\<tau>) \<and> P_name(P,\<sigma>) \<longrightarrow>
    (\<forall>p\<in>P. a`p \<in> forces_equal(P,leq,\<langle>act(a,\<tau>),act(a,\<sigma>)\<rangle>) \<longleftrightarrow> p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>))"
proof (rule name_induct [of _ \<tau>], intro allI impI ballI, elim conjE)
  fix \<tau> \<sigma> p
  assume IH: "\<And>\<rho> p. \<langle>\<rho>,p\<rangle> \<in> \<tau> \<Longrightarrow> \<forall>\<sigma>. P_name(P,\<rho>) \<and> P_name(P,\<sigma>) \<longrightarrow>
      (\<forall>p\<in>P. a`p \<in> forces_equal(P,leq,\<langle>act(a,\<rho>),act(a,\<sigma>)\<rangle>) \<longleftrightarrow> p \<in> forces_equal(P,leq,\<langle>\<rho>,\<sigma>\<rangle>))"
    and n: "P_name(P,\<tau>)" "P_name(P,\<sigma>)" and p: "p \<in> P"
  let ?E = "\<lambda>u v. forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)"
  let ?E' = "\<lambda>u v. forces_equal(P,leq,\<langle>act(a,fst(u)),act(a,fst(v))\<rangle>)"
  have sP: "snd(u) \<in> P" "P_name(P,fst(u))" "\<langle>fst(u),snd(u)\<rangle> = u" if "u \<in> \<rho>" "P_name(P,\<rho>)" for u \<rho>
    using P_name_mem [OF that(2,1)] by auto
  have E: "a`q \<in> ?E'(u,v) \<longleftrightarrow> q \<in> ?E(u,v)" if u: "u \<in> \<tau>" and v: "v \<in> \<sigma>" and q: "q \<in> P" for u v q
  proof -
    have "\<langle>fst(u),snd(u)\<rangle> \<in> \<tau>" using u sP(3) [OF u n(1)] by simp
    from IH [OF this] show ?thesis using sP(2) [OF u n(1)] sP(2) [OF v n(2)] q by blast
  qed
  have B: "a`q \<in> (\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,a`snd(v)\<rangle> \<in> leq \<and> r \<in> ?E'(u,v)}) \<longleftrightarrow> q \<in> (\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)})"
    if u: "u \<in> \<tau>" and q: "q \<in> P" for u q
    by (rule UN_iff_act, rule cone_act [OF a E [OF u] sP(1) [OF _ n(2)] q]; assumption)
  have C: "a`q \<in> (\<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,a`snd(u)\<rangle> \<in> leq \<and> r \<in> ?E'(u,v)}) \<longleftrightarrow> q \<in> (\<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)})"
    if v: "v \<in> \<sigma>" and q: "q \<in> P" for v q
    by (rule UN_iff_act, rule cone_act [OF a E [OF _ v] sP(1) [OF _ n(1)] q]; assumption)
  let ?A1' = "\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,a`snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq, \<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,a`snd(v)\<rangle> \<in> leq \<and> r \<in> ?E'(u,v)})}"
  let ?A1 = "\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq, \<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)})}"
  let ?A2' = "\<Union>v\<in>\<sigma>. {q\<in>P. \<langle>q,a`snd(v)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq, \<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,a`snd(u)\<rangle> \<in> leq \<and> r \<in> ?E'(u,v)})}"
  let ?A2 = "\<Union>v\<in>\<sigma>. {q\<in>P. \<langle>q,snd(v)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq, \<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> ?E(u,v)})}"
  have A1: "a`q \<in> ?A1' \<longleftrightarrow> q \<in> ?A1" if q: "q \<in> P" for q
    by (rule UN_iff_act, rule cone_act [OF a none_below_act [OF a B] sP(1) [OF _ n(1)] q]; assumption)
  have A2: "a`q \<in> ?A2' \<longleftrightarrow> q \<in> ?A2" if q: "q \<in> P" for q
    by (rule UN_iff_act, rule cone_act [OF a none_below_act [OF a C] sP(1) [OF _ n(2)] q]; assumption)
  have e': "forces_equal(P,leq,\<langle>act(a,\<tau>),act(a,\<sigma>)\<rangle>) = none_below(P,leq,?A1' \<union> ?A2')"
    by (subst forces_equal_none) (simp only: UN_act fst_conv snd_conv)
  have e: "forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>) = none_below(P,leq,?A1 \<union> ?A2)" by (rule forces_equal_none)
  show "a`p \<in> forces_equal(P,leq,\<langle>act(a,\<tau>),act(a,\<sigma>)\<rangle>) \<longleftrightarrow> p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)"
    unfolding e' e
  proof (rule none_below_act [OF a _ p])
    fix q assume q: "q \<in> P"
    show "a`q \<in> ?A1' \<union> ?A2' \<longleftrightarrow> q \<in> ?A1 \<union> ?A2" using A1 [OF q] A2 [OF q] by (simp only: Un_iff)
  qed
qed

lemma forces_member_act:
  assumes a: "automorphism(P,leq,top,a)" and n: "P_name(P,\<tau>)" "P_name(P,\<sigma>)" and p: "p \<in> P"
  shows "a`p \<in> forces_member(P,leq,act(a,\<tau>),act(a,\<sigma>)) \<longleftrightarrow> p \<in> forces_member(P,leq,\<tau>,\<sigma>)"
proof -
  have sP: "snd(u) \<in> P" "P_name(P,fst(u))" if "u \<in> \<sigma>" for u using P_name_mem [OF n(2) that] by auto
  let ?B' = "\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,a`snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>act(a,\<tau>),act(a,fst(v))\<rangle>)}"
  let ?B = "\<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<tau>,fst(v)\<rangle>)}"
  have E: "a`q \<in> forces_equal(P,leq,\<langle>act(a,\<tau>),act(a,fst(v))\<rangle>) \<longleftrightarrow> q \<in> forces_equal(P,leq,\<langle>\<tau>,fst(v)\<rangle>)"
    if "v \<in> \<sigma>" "q \<in> P" for v q using forces_equal_act [OF a, of \<tau>] n(1) sP(2) that by blast
  have B: "a`q \<in> ?B' \<longleftrightarrow> q \<in> ?B" if q: "q \<in> P" for q
    by (rule UN_iff_act, rule cone_act [OF a E sP(1) q]; assumption)
  have e: "forces_member(P,leq,act(a,\<tau>),act(a,\<sigma>)) = none_below(P,leq,none_below(P,leq,?B'))"
    unfolding forces_member_none by (simp only: UN_act fst_conv snd_conv)
  show ?thesis
    by (subst e, subst forces_member_none) (rule none_below_act [OF a none_below_act [OF a B] p])
qed

lemma P_name_0: "P_name(P,0)"
  by (rule P_name_I) simp

lemma list_P_name: assumes T: "\<forall>\<tau>\<in>T. P_name(P,\<tau>)" and e: "e \<in> list(T)" shows "n \<in> nat \<Longrightarrow> P_name(P,nth(n,e))"
  using e
proof (induct arbitrary: n set: list)
  case Nil then show ?case by (simp add: nth_def P_name_0)
next
  case (Cons b l)
  from \<open>n \<in> nat\<close> show ?case by (cases rule: natE) (use Cons T in simp_all)
qed

lemma act_0: "act(a,0) = 0"
  by (subst act_eq) simp

lemma forces_in_act:
  assumes a: "automorphism(P,leq,top,a)" and T: "\<forall>\<tau>\<in>T. P_name(P,\<tau>)"
    and aT: "\<And>\<tau>. \<tau> \<in> T \<Longrightarrow> act(a,\<tau>) \<in> T" "\<And>\<tau>. \<tau> \<in> T \<Longrightarrow> act(converse(a),\<tau>) \<in> T" and p: "p \<in> formula"
  shows "\<forall>e\<in>list(T). \<forall>q\<in>P. a`q \<in> forces_in(P,leq,T,p)`map(act(a),e) \<longleftrightarrow> q \<in> forces_in(P,leq,T,p)`e"
  using p
proof (induct set: formula)
  case (Member x y)
  show ?case
  proof (intro ballI)
    fix e q assume e: "e \<in> list(T)" and q: "q \<in> P"
    have l: "map(act(a),e) \<in> list(T)" using e aT(1) by (rule map_type)
    note n = list_P_name [OF T e]
    show "a`q \<in> forces_in(P,leq,T,Member(x,y))`map(act(a),e) \<longleftrightarrow> q \<in> forces_in(P,leq,T,Member(x,y))`e"
      using forces_member_act [OF a n [OF Member(1)] n [OF Member(2)] q] e l Member
      by (simp add: nth_map_0 [of "act(a)", OF act_0 e])
  qed
next
  case (Equal x y)
  show ?case
  proof (intro ballI)
    fix e q assume e: "e \<in> list(T)" and q: "q \<in> P"
    have l: "map(act(a),e) \<in> list(T)" using e aT(1) by (rule map_type)
    note n = list_P_name [OF T e]
    show "a`q \<in> forces_in(P,leq,T,Equal(x,y))`map(act(a),e) \<longleftrightarrow> q \<in> forces_in(P,leq,T,Equal(x,y))`e"
      using forces_equal_act [OF a, of "nth(x,e)"] n [OF Equal(1)] n [OF Equal(2)] q e l Equal
      by (simp add: nth_map_0 [of "act(a)", OF act_0 e])
  qed
next
  case (Nand p r)
  show ?case
  proof (intro ballI)
    fix e q assume e: "e \<in> list(T)" and q: "q \<in> P"
    have l: "map(act(a),e) \<in> list(T)" using e aT(1) by (rule map_type)
    have "a`q \<in> none_below(P,leq,forces_in(P,leq,T,p)`map(act(a),e) \<inter> forces_in(P,leq,T,r)`map(act(a),e)) \<longleftrightarrow>
        q \<in> none_below(P,leq,forces_in(P,leq,T,p)`e \<inter> forces_in(P,leq,T,r)`e)"
      using Nand(2,4) e by (intro none_below_act [OF a _ q]) simp
    then show "a`q \<in> forces_in(P,leq,T,Nand(p,r))`map(act(a),e) \<longleftrightarrow> q \<in> forces_in(P,leq,T,Nand(p,r))`e"
      using e l by simp
  qed
next
  case (Forall p)
  show ?case
  proof (intro ballI)
    fix e q assume e: "e \<in> list(T)" and q: "q \<in> P"
    have l: "map(act(a),e) \<in> list(T)" using e aT(1) by (rule map_type)
    let ?F = "\<lambda>e \<tau>. none_below(P,leq,forces_in(P,leq,T,p)`Cons(\<tau>,e))"
    have s: "a`r \<in> ?F(map(act(a),e),act(a,\<tau>)) \<longleftrightarrow> r \<in> ?F(e,\<tau>)" if \<tau>: "\<tau> \<in> T" and r: "r \<in> P" for \<tau> r
      using Forall(2) [THEN bspec, of "Cons(\<tau>,e)"] \<tau> e by (intro none_below_act [OF a _ r]) simp
    have "a`r \<in> (\<Union>\<tau>\<in>T. ?F(map(act(a),e),\<tau>)) \<longleftrightarrow> r \<in> (\<Union>\<tau>\<in>T. ?F(e,\<tau>))" if r: "r \<in> P" for r
    proof
      assume "a`r \<in> (\<Union>\<tau>\<in>T. ?F(map(act(a),e),\<tau>))"
      then obtain \<tau> where \<tau>: "\<tau> \<in> T" "a`r \<in> ?F(map(act(a),e),\<tau>)" by blast
      have "act(a,act(converse(a),\<tau>)) = \<tau>" using a T \<tau>(1) by (blast intro: act_inverse)
      then have "r \<in> ?F(e,act(converse(a),\<tau>))" using s [OF aT(2) [OF \<tau>(1)] r] \<tau>(2) by simp
      then show "r \<in> (\<Union>\<tau>\<in>T. ?F(e,\<tau>))" using aT(2) [OF \<tau>(1)] by blast
    next
      assume "r \<in> (\<Union>\<tau>\<in>T. ?F(e,\<tau>))"
      then obtain \<tau> where \<tau>: "\<tau> \<in> T" "r \<in> ?F(e,\<tau>)" by blast
      then have "a`r \<in> ?F(map(act(a),e),act(a,\<tau>))" using s [OF \<tau>(1) r] by blast
      then show "a`r \<in> (\<Union>\<tau>\<in>T. ?F(map(act(a),e),\<tau>))" using aT(1) [OF \<tau>(1)] by blast
    qed
    then have "a`q \<in> none_below(P,leq,\<Union>\<tau>\<in>T. ?F(map(act(a),e),\<tau>)) \<longleftrightarrow> q \<in> none_below(P,leq,\<Union>\<tau>\<in>T. ?F(e,\<tau>))"
      by (rule none_below_act [OF a _ q])
    then show "a`q \<in> forces_in(P,leq,T,Forall(p))`map(act(a),e) \<longleftrightarrow> q \<in> forces_in(P,leq,T,Forall(p))`e"
      using e l by simp
  qed
qed

section \<open>The levels of the class of hereditarily symmetric names\<close>

definition HN :: "[i \<Rightarrow> o,i,i,i,i] \<Rightarrow> i"
  where "HN(M,P,Gr,Fl,\<xi>) \<equiv> transrec(\<xi>, \<lambda>x f. \<Union>y\<in>x. {\<tau>\<in>Pow(f`y \<times> P). M(\<tau>) \<and> stabilizer(Gr,\<tau>) \<in> Fl})"

lemma HN_eq: "HN(M,P,Gr,Fl,\<xi>) = (\<Union>\<alpha>\<in>\<xi>. {\<tau>\<in>Pow(HN(M,P,Gr,Fl,\<alpha>) \<times> P). M(\<tau>) \<and> stabilizer(Gr,\<tau>) \<in> Fl})"
  unfolding HN_def by (subst transrec) simp

lemma HN_mono: "\<alpha> \<subseteq> \<xi> \<Longrightarrow> HN(M,P,Gr,Fl,\<alpha>) \<subseteq> HN(M,P,Gr,Fl,\<xi>)"
  unfolding HN_eq [of M P Gr Fl \<alpha>] HN_eq [of M P Gr Fl \<xi>] by blast

lemma HN_sub: assumes o: "Ord(\<xi>)" and \<tau>: "\<tau> \<in> HN(M,P,Gr,Fl,\<xi>)"
  shows "\<tau> \<subseteq> HN(M,P,Gr,Fl,\<xi>) \<times> P" "M(\<tau>)" "stabilizer(Gr,\<tau>) \<in> Fl"
proof -
  from \<tau> obtain \<alpha> where \<alpha>: "\<alpha> \<in> \<xi>" "\<tau> \<subseteq> HN(M,P,Gr,Fl,\<alpha>) \<times> P" "M(\<tau>)" "stabilizer(Gr,\<tau>) \<in> Fl"
    unfolding HN_eq [of M P Gr Fl \<xi>] by blast
  have "\<alpha> \<subseteq> \<xi>" using o \<alpha>(1) unfolding Ord_def Transset_def by blast
  then have "HN(M,P,Gr,Fl,\<alpha>) \<times> P \<subseteq> HN(M,P,Gr,Fl,\<xi>) \<times> P" by (intro Sigma_mono HN_mono subset_refl)
  with \<alpha>(2) show "\<tau> \<subseteq> HN(M,P,Gr,Fl,\<xi>) \<times> P" by (rule subset_trans)
  show "M(\<tau>)" "stabilizer(Gr,\<tau>) \<in> Fl" by (rule \<alpha>)+
qed

lemma HN_HS: "Ord(\<xi>) \<Longrightarrow> \<tau> \<in> HN(M,P,Gr,Fl,\<xi>) \<Longrightarrow> HS_name(P,Gr,Fl,\<tau>)"
  unfolding HS_name_def by (rule exI [of _ "HN(M,P,Gr,Fl,\<xi>)"]) (blast dest: HN_sub)

lemma HS_P_name: "HS_name(P,Gr,Fl,\<tau>) \<Longrightarrow> P_name(P,\<tau>)"
  unfolding HS_name_def P_name_def by blast

lemma HN_I: "Ord(\<xi>) \<Longrightarrow> \<tau> \<subseteq> HN(M,P,Gr,Fl,\<xi>) \<times> P \<Longrightarrow> M(\<tau>) \<Longrightarrow> stabilizer(Gr,\<tau>) \<in> Fl \<Longrightarrow> \<tau> \<in> HN(M,P,Gr,Fl,succ(\<xi>))"
  unfolding HN_eq [of M P Gr Fl "succ(\<xi>)"] by blast

section \<open>The symmetric model theorem\<close>

locale symmetric_generic = generic M P leq top G for M :: "i \<Rightarrow> o" and P leq top G +
  fixes Gr Fl
  assumes sys: "symmetric_system_in(M,P,leq,top,Gr,Fl)"
begin

abbreviation (input) "HS_level \<equiv> HN(M,P,Gr,Fl)"

lemma GrM: "M(Gr)" and FlM: "M(Fl)" and Gr_group: "automorphism_group(P,leq,top,Gr)"
  and Fl_normal: "normal_filter_in(M,P,leq,top,Gr,Fl)"
  using sys unfolding symmetric_system_in_def by blast+

lemma Gr_aut: "a \<in> Gr \<Longrightarrow> automorphism(P,leq,top,a)" and Gr_id: "id(P) \<in> Gr" and Gr_converse: "a \<in> Gr \<Longrightarrow> converse(a) \<in> Gr"
  and Gr_comp: "a \<in> Gr \<Longrightarrow> b \<in> Gr \<Longrightarrow> a O b \<in> Gr"
  using Gr_group unfolding automorphism_group_def by blast+

lemma Fl_Gr: "Gr \<in> Fl" and Fl_sub: "K \<in> Fl \<Longrightarrow> K \<subseteq> Gr" and Fl_Int: "K \<in> Fl \<Longrightarrow> K' \<in> Fl \<Longrightarrow> K \<inter> K' \<in> Fl"
  and Fl_conj: "K \<in> Fl \<Longrightarrow> a \<in> Gr \<Longrightarrow> {a O (k O converse(a)). k \<in> K} \<in> Fl"
  using Fl_normal unfolding normal_filter_in_def by blast+

lemma Fl_up: "K \<in> Fl \<Longrightarrow> M(K') \<Longrightarrow> K \<subseteq> K' \<Longrightarrow> K' \<subseteq> Gr \<Longrightarrow> automorphism_group(P,leq,top,K') \<Longrightarrow> K' \<in> Fl"
  using Fl_normal unfolding normal_filter_in_def by blast

lemmas stabilizer_group = stabilizer_is_group [OF Gr_group]

lemma FN_stabilizer: "FN(M,A) \<Longrightarrow> FN(M, \<lambda>e. stabilizer(Gr,A(e)))"
  by (rule FN_app1 [of "stabilizer(Gr)"], unfold stabilizer_def, intro closure FN_const [OF GrM])

lemma HN_M: assumes \<xi>: "Ord(\<xi>)" shows "M(HS_level(\<xi>))"
proof -
  have "FN(M, \<lambda>d. HS_level(fst(d)))"
  proof (rule eps_recursion [of "\<lambda>x f e. \<Union>y\<in>x. {\<tau>\<in>Pow(f`y \<times> P). M(\<tau>) \<and> stabilizer(Gr,\<tau>) \<in> Fl}" "\<lambda>x e. HS_level(x)"])
    have "FN(M, \<lambda>d. \<Union>y\<in>fst(d). {\<tau>\<in>{\<tau>\<in>Pow(fst(snd(d))`y \<times> P). M(\<tau>)}. stabilizer(Gr,\<tau>) \<in> Fl})"
      by (intro closure FN_stabilizer FN_P FN_const [OF FlM])
    then show "FN(M, \<lambda>d. \<Union>y\<in>fst(d). {\<tau>\<in>Pow(fst(snd(d))`y \<times> P). M(\<tau>) \<and> stabilizer(Gr,\<tau>) \<in> Fl})"
      by (rule FN_cong) (intro UN_cong refl, blast)
    show "HS_level(x) = (\<Union>y\<in>x. {\<tau>\<in>Pow((\<lambda>y\<in>x. HS_level(y))`y \<times> P). M(\<tau>) \<and> stabilizer(Gr,\<tau>) \<in> Fl})" for x
      by (subst HN_eq) simp
  qed
  from FN_N [OF this N_pair [OF N_Ord [OF \<xi>] N_0]] show ?thesis by simp
qed

lemma HN_names: "Ord(\<xi>) \<Longrightarrow> \<forall>\<tau>\<in>HS_level(\<xi>). P_name(P,\<tau>)"
  by (intro ballI, rule HS_P_name, rule HN_HS)

lemma HS_HN_all: assumes T: "\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl"
  shows "\<tau> \<in> T \<and> M(\<tau>) \<longrightarrow> (\<exists>\<xi>. Ord(\<xi>) \<and> \<tau> \<in> HS_level(\<xi>))"
proof (rule name_induct [of _ \<tau>], intro impI, elim conjE)
  fix \<tau> assume IH: "\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> \<sigma> \<in> T \<and> M(\<sigma>) \<longrightarrow> (\<exists>\<xi>. Ord(\<xi>) \<and> \<sigma> \<in> HS_level(\<xi>))" and \<tau>: "\<tau> \<in> T" "M(\<tau>)"
  have s: "\<tau> \<subseteq> T \<times> P" "stabilizer(Gr,\<tau>) \<in> Fl" using T \<tau>(1) by blast+
  let ?f = "\<lambda>z. \<mu> \<xi>. fst(z) \<in> HS_level(\<xi>)"
  let ?\<xi> = "\<Union>z\<in>\<tau>. ?f(z)"
  have o: "Ord(?f(z))" for z by (rule Ord_Least)
  then have o\<xi>: "Ord(?\<xi>)" by (auto intro: Ord_UN)
  have "z \<in> HS_level(?\<xi>) \<times> P" if z: "z \<in> \<tau>" for z
  proof -
    from z s(1) obtain \<sigma> p where zp: "z = \<langle>\<sigma>,p\<rangle>" "\<sigma> \<in> T" "p \<in> P" by blast
    have "M(\<sigma>)" using N_pairD(1) mem_N [OF z \<tau>(2)] unfolding zp(1) by blast
    then obtain \<xi> where \<xi>: "Ord(\<xi>)" "\<sigma> \<in> HS_level(\<xi>)" using IH z zp(1,2) by blast
    have "fst(z) \<in> HS_level(\<xi>)" using \<xi>(2) zp(1) by simp
    then have "fst(z) \<in> HS_level(?f(z))" using \<xi>(1) by (rule LeastI)
    moreover have "?f(z) \<subseteq> ?\<xi>" using z by blast
    ultimately have "fst(z) \<in> HS_level(?\<xi>)" by (blast dest: HN_mono [of "?f(z)" ?\<xi> M P Gr Fl])
    then show ?thesis using zp by simp
  qed
  then have "\<tau> \<in> HS_level(succ(?\<xi>))" using o\<xi> \<tau>(2) s(2) by (intro HN_I) blast+
  then show "\<exists>\<xi>. Ord(\<xi>) \<and> \<tau> \<in> HS_level(\<xi>)" using Ord_succ [OF o\<xi>] by blast
qed

lemma HS_HN: "HS_name(P,Gr,Fl,\<tau>) \<Longrightarrow> M(\<tau>) \<Longrightarrow> \<exists>\<xi>. Ord(\<xi>) \<and> \<tau> \<in> HS_level(\<xi>)"
  using HS_HN_all unfolding HS_name_def by blast

lemma act_M: "M(a) \<Longrightarrow> M(\<tau>) \<Longrightarrow> M(act(a,\<tau>))"
  by (rule N_by, intro closure FN_const)

lemma HN_act: assumes a: "a \<in> Gr" shows "Ord(\<xi>) \<Longrightarrow> \<forall>\<tau>\<in>HS_level(\<xi>). act(a,\<tau>) \<in> HS_level(\<xi>)"
proof (induct \<xi> rule: trans_induct)
  case (step \<xi>)
  show ?case
  proof
    fix \<tau> assume \<tau>: "\<tau> \<in> HS_level(\<xi>)"
    from \<tau> obtain \<alpha> where \<alpha>: "\<alpha> \<in> \<xi>" "\<tau> \<subseteq> HS_level(\<alpha>) \<times> P" "M(\<tau>)" "stabilizer(Gr,\<tau>) \<in> Fl"
      unfolding HN_eq [of M P Gr Fl \<xi>] by blast
    have n: "P_name(P,\<tau>)" using HN_names [OF step(1)] \<tau> by blast
    have "act(a,\<tau>) \<subseteq> HS_level(\<alpha>) \<times> P"
    proof
      fix z assume "z \<in> act(a,\<tau>)"
      from act_pair_D [OF n this] obtain \<sigma> p where s: "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "p \<in> P" "z = \<langle>act(a,\<sigma>),a`p\<rangle>" by blast
      then have "act(a,\<sigma>) \<in> HS_level(\<alpha>)" using step(2) [OF \<alpha>(1)] \<alpha>(2) by blast
      moreover have "a`p \<in> P" using automorphismD(2) [OF Gr_aut [OF a]] s(2) by (rule apply_type)
      ultimately show "z \<in> HS_level(\<alpha>) \<times> P" using s(3) by blast
    qed
    moreover have "M(act(a,\<tau>))" using mem_N [OF a GrM] \<alpha>(3) by (rule act_M)
    moreover have "stabilizer(Gr,act(a,\<tau>)) \<in> Fl"
      unfolding stabilizer_act [OF Gr_group a n] using \<alpha>(4) a by (rule Fl_conj)
    ultimately show "act(a,\<tau>) \<in> HS_level(\<xi>)" unfolding HN_eq [of M P Gr Fl \<xi>] using \<alpha>(1) by blast
  qed
qed

text \<open>Finitely many hereditarily symmetric names are fixed by a common member of the filter.\<close>

lemma list_stabilizer: assumes \<xi>: "Ord(\<xi>)" and e: "e \<in> list(HS_level(\<xi>))" shows "\<exists>K\<in>Fl. \<forall>a\<in>K. map(act(a),e) = e"
  using e
proof (induct set: list)
  case Nil show ?case using Fl_Gr by auto
next
  case (Cons \<tau> l)
  from Cons(3) obtain K where K: "K \<in> Fl" "\<forall>a\<in>K. map(act(a),l) = l" by blast
  have s: "stabilizer(Gr,\<tau>) \<in> Fl" using HN_sub(3) [OF \<xi> Cons(1)] .
  show ?case
  proof (rule bexI [OF _ Fl_Int [OF s K(1)]], intro ballI)
    fix a assume "a \<in> stabilizer(Gr,\<tau>) \<inter> K"
    then show "map(act(a),Cons(\<tau>,l)) = Cons(\<tau>,l)" using K(2) unfolding stabilizer_def by simp
  qed
qed

text \<open>A name for a definable subset of the set of values of the names in one level\<close>

definition def_name :: "[i,i,i] \<Rightarrow> i"
  where "def_name(T,p,e) \<equiv> {z\<in>T \<times> P. snd(z) \<in> forces_in(P,leq,T,p)`Cons(fst(z),e)}"

lemma def_name_level:
  assumes \<xi>: "Ord(\<xi>)" and p: "p \<in> formula" and e: "e \<in> list(HS_level(\<xi>))"
  shows "def_name(HS_level(\<xi>),p,e) \<in> HS_level(succ(\<xi>))"
proof (rule HN_I [OF \<xi>])
  let ?T = "HS_level(\<xi>)" let ?\<tau> = "def_name(?T,p,e)"
  note T = HN_M [OF \<xi>] HN_names [OF \<xi>]
  show "?\<tau> \<subseteq> ?T \<times> P" unfolding def_name_def by blast
  show m: "M(?\<tau>)" unfolding def_name_def
    by (rule N_by, intro closure FN_P FN_const [OF T(1)] FN_const [OF forces_in_M [OF T(1) p]] FN_const [OF list_N [OF T(1) e]])
  have n: "P_name(P,?\<tau>)"
  proof (rule P_name_I)
    fix z assume "z \<in> ?\<tau>"
    then obtain \<sigma> q where "z = \<langle>\<sigma>,q\<rangle>" "\<sigma> \<in> ?T" "q \<in> P" unfolding def_name_def by blast
    then show "\<exists>\<sigma> q. z = \<langle>\<sigma>,q\<rangle> \<and> q \<in> P \<and> P_name(P,\<sigma>)" using T(2) by blast
  qed
  from list_stabilizer [OF \<xi> e] obtain K where K: "K \<in> Fl" "\<forall>a\<in>K. map(act(a),e) = e" by blast
  have sub: "act(a,?\<tau>) \<subseteq> ?\<tau>" if a: "a \<in> Gr" "map(act(a),e) = e" for a
  proof
    fix z assume "z \<in> act(a,?\<tau>)"
    from act_pair_D [OF n this] obtain \<sigma> q where s: "\<langle>\<sigma>,q\<rangle> \<in> ?\<tau>" "q \<in> P" "z = \<langle>act(a,\<sigma>),a`q\<rangle>" by blast
    then have \<sigma>: "\<sigma> \<in> ?T" "q \<in> forces_in(P,leq,?T,p)`Cons(\<sigma>,e)" unfolding def_name_def by auto
    note at = HN_act [OF a(1) \<xi>, THEN bspec] HN_act [OF Gr_converse [OF a(1)] \<xi>, THEN bspec]
    have "Cons(\<sigma>,e) \<in> list(?T)" using \<sigma>(1) e by simp
    then have "a`q \<in> forces_in(P,leq,?T,p)`map(act(a),Cons(\<sigma>,e))"
      using forces_in_act [OF Gr_aut [OF a(1)] T(2) at p] s(2) \<sigma>(2) by blast
    then have "a`q \<in> forces_in(P,leq,?T,p)`Cons(act(a,\<sigma>),e)" using a(2) by simp
    moreover have "a`q \<in> P" using automorphismD(2) [OF Gr_aut [OF a(1)]] s(2) by (rule apply_type)
    ultimately show "z \<in> ?\<tau>" using at(1) [OF \<sigma>(1)] unfolding s(3) def_name_def by simp
  qed
  show "stabilizer(Gr,?\<tau>) \<in> Fl"
  proof (rule Fl_up [OF K(1)])
    show "M(stabilizer(Gr,?\<tau>))" by (rule N_by, intro FN_stabilizer FN_const [OF m])
    show "stabilizer(Gr,?\<tau>) \<subseteq> Gr" unfolding stabilizer_def by blast
    show "automorphism_group(P,leq,top,stabilizer(Gr,?\<tau>))" using n by (rule stabilizer_group)
    show "K \<subseteq> stabilizer(Gr,?\<tau>)"
    proof
      fix a assume a: "a \<in> K"
      have aG: "a \<in> Gr" using Fl_sub [OF K(1)] a by blast
      have ae: "map(act(a),e) = e" using K(2) a by blast
      have c: "map(act(converse(a)),e) = e"
      proof -
        have "map(act(converse(a)),map(act(a),l)) = l" if "l \<in> list(?T)" for l
          using that by (induct set: list) (use act_inverse(1) [OF Gr_aut [OF aG]] T(2) in simp_all)
        from this [OF e] show ?thesis unfolding ae .
      qed
      have "act(a,act(converse(a),?\<tau>)) \<subseteq> act(a,?\<tau>)"
        using sub [OF Gr_converse [OF aG] c] by (subst act_eq, subst act_eq [of a ?\<tau>]) blast
      then have "?\<tau> \<subseteq> act(a,?\<tau>)" using act_inverse(2) [OF Gr_aut [OF aG] n] by simp
      with sub [OF aG ae] have "act(a,?\<tau>) = ?\<tau>" by (rule equalityI)
      then show "a \<in> stabilizer(Gr,?\<tau>)" unfolding stabilizer_def using aG by blast
    qed
  qed
qed

lemma val_def_name:
  assumes \<xi>: "Ord(\<xi>)" and p: "p \<in> formula" and e: "e \<in> list(HS_level(\<xi>))"
  shows "val(G,def_name(HS_level(\<xi>),p,e)) =
    {y \<in> {val(G,\<rho>). \<rho> \<in> HS_level(\<xi>)}. sats({val(G,\<rho>). \<rho> \<in> HS_level(\<xi>)}, p, Cons(y,map(val(G),e)))}"
proof -
  let ?T = "HS_level(\<xi>)"
  note T = HN_M [OF \<xi>] HN_names [OF \<xi>]
  have t: "(\<exists>q\<in>G. q \<in> forces_in(P,leq,?T,p)`Cons(\<rho>,e)) \<longleftrightarrow> sats({val(G,\<rho>). \<rho> \<in> ?T}, p, Cons(val(G,\<rho>),map(val(G),e)))"
    if "\<rho> \<in> ?T" for \<rho> using truth_formula [OF T p, THEN bspec, of "Cons(\<rho>,e)"] that e by simp
  show ?thesis
  proof (rule equality_iffI)
    fix y
    have "y \<in> val(G,def_name(?T,p,e)) \<longleftrightarrow> (\<exists>\<rho> q. \<langle>\<rho>,q\<rangle> \<in> def_name(?T,p,e) \<and> q \<in> G \<and> y = val(G,\<rho>))" by (rule val_mem)
    also have "\<dots> \<longleftrightarrow> (\<exists>\<rho>\<in>?T. y = val(G,\<rho>) \<and> (\<exists>q\<in>G. q \<in> forces_in(P,leq,?T,p)`Cons(\<rho>,e)))"
      unfolding def_name_def using G_P by auto
    also have "\<dots> \<longleftrightarrow> (\<exists>\<rho>\<in>?T. y = val(G,\<rho>) \<and> sats({val(G,\<rho>). \<rho> \<in> ?T}, p, Cons(y,map(val(G),e))))"
      using t by (intro bex_cong refl) auto
    also have "\<dots> \<longleftrightarrow> y \<in> {y \<in> {val(G,\<rho>). \<rho> \<in> ?T}. sats({val(G,\<rho>). \<rho> \<in> ?T}, p, Cons(y,map(val(G),e)))}" by blast
    finally show "y \<in> val(G,def_name(?T,p,e)) \<longleftrightarrow> \<dots>" .
  qed
qed

lemma SE_I: assumes "Ord(\<xi>)" "\<tau> \<in> HS_level(\<xi>)" shows "Symmetric_extension(M,P,Gr,Fl,G,val(G,\<tau>))"
  unfolding Symmetric_extension_def
  by (intro exI conjI, rule HN_sub(2) [OF assms], rule HN_HS [OF assms], rule refl)

lemma SE_D: assumes "Symmetric_extension(M,P,Gr,Fl,G,x)" shows "\<exists>\<xi>. Ord(\<xi>) \<and> x \<in> {val(G,\<tau>). \<tau> \<in> HS_level(\<xi>)}"
proof -
  from assms obtain \<tau> where \<tau>: "M(\<tau>)" "HS_name(P,Gr,Fl,\<tau>)" "x = val(G,\<tau>)" unfolding Symmetric_extension_def by blast
  from HS_HN [OF \<tau>(2,1)] obtain \<xi> where "Ord(\<xi>)" "\<tau> \<in> HS_level(\<xi>)" by blast
  then show ?thesis using \<tau>(3) by blast
qed

text \<open>A name that is mapped into itself by all automorphisms in \<open>Gr\<close>\<close>

lemma invariant_name:
  assumes \<xi>: "Ord(\<xi>)" and \<tau>: "\<tau> \<subseteq> HS_level(\<xi>) \<times> P" "M(\<tau>)" and i: "\<And>a. a \<in> Gr \<Longrightarrow> act(a,\<tau>) \<subseteq> \<tau>"
  shows "\<tau> \<in> HS_level(succ(\<xi>))" "a \<in> Gr \<Longrightarrow> act(a,\<tau>) = \<tau>"
proof -
  have n: "P_name(P,\<tau>)"
  proof (rule P_name_I)
    fix z assume "z \<in> \<tau>"
    then obtain \<sigma> q where "z = \<langle>\<sigma>,q\<rangle>" "\<sigma> \<in> HS_level(\<xi>)" "q \<in> P" using \<tau>(1) by blast
    then show "\<exists>\<sigma> q. z = \<langle>\<sigma>,q\<rangle> \<and> q \<in> P \<and> P_name(P,\<sigma>)" using HN_names [OF \<xi>] by blast
  qed
  have e: "act(a,\<tau>) = \<tau>" if a: "a \<in> Gr" for a
  proof -
    have "act(a,act(converse(a),\<tau>)) \<subseteq> act(a,\<tau>)"
      using i [OF Gr_converse [OF a]] by (subst act_eq, subst act_eq [of a \<tau>]) blast
    then have "\<tau> \<subseteq> act(a,\<tau>)" using act_inverse(2) [OF Gr_aut [OF a] n] by simp
    with i [OF a] show ?thesis by (rule equalityI)
  qed
  then show "a \<in> Gr \<Longrightarrow> act(a,\<tau>) = \<tau>" .
  have "stabilizer(Gr,\<tau>) = Gr" unfolding stabilizer_def using e by blast
  then show "\<tau> \<in> HS_level(succ(\<xi>))" using \<xi> \<tau> Fl_Gr by (intro HN_I) simp_all
qed

lemma level_name:
  assumes \<xi>: "Ord(\<xi>)"
  shows "HS_level(\<xi>) \<times> {top} \<in> HS_level(succ(\<xi>))" "val(G,HS_level(\<xi>) \<times> {top}) = {val(G,\<tau>). \<tau> \<in> HS_level(\<xi>)}"
proof -
  let ?T = "HS_level(\<xi>)"
  have t: "top \<in> P" by (rule forcing_notionD(1) [OF notion])
  show "?T \<times> {top} \<in> HS_level(succ(\<xi>))"
  proof (rule invariant_name(1) [OF \<xi>])
    show "?T \<times> {top} \<subseteq> ?T \<times> P" using t by blast
    show "M(?T \<times> {top})" by (rule N_by, intro closure FN_const [OF HN_M [OF \<xi>]] FN_const [OF mem_N [OF t PM]])
    fix a assume a: "a \<in> Gr"
    show "act(a,?T \<times> {top}) \<subseteq> ?T \<times> {top}"
    proof
      fix z assume "z \<in> act(a,?T \<times> {top})"
      then obtain w where w: "w \<in> ?T \<times> {top}" "z = \<langle>act(a,fst(w)),a`snd(w)\<rangle>" by (subst (asm) act_eq) blast
      then show "z \<in> ?T \<times> {top}" using HN_act [OF a \<xi>] automorphismD(4) [OF Gr_aut [OF a]] by auto
    qed
  qed
  show "val(G,?T \<times> {top}) = {val(G,\<tau>). \<tau> \<in> ?T}"
    using G_top by (intro equality_iffI) (auto simp: val_mem)
qed

lemma list_lift: "l \<in> list({f(x). x \<in> A}) \<Longrightarrow> \<exists>k\<in>list(A). l = map(f,k)"
proof (induct set: list)
  case Nil show ?case by (rule bexI [of _ "[]"]) simp_all
next
  case (Cons a l)
  then obtain k x where "k \<in> list(A)" "l = map(f,k)" "x \<in> A" "a = f(x)" by blast
  then show ?case by (intro bexI [of _ "Cons(x,k)"]) simp_all
qed

theorem symmetric_model: "inner_model(Symmetric_extension(M,P,Gr,Fl,G))"
proof (rule inner_model_I)
  let ?S = "Symmetric_extension(M,P,Gr,Fl,G)"
  show "?S(y)" if x: "?S(x)" and y: "y \<in> x" for x y
  proof -
    from SE_D [OF x] obtain \<xi> \<tau> where \<tau>: "Ord(\<xi>)" "\<tau> \<in> HS_level(\<xi>)" "x = val(G,\<tau>)" by blast
    from y obtain \<sigma> p where s: "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "y = val(G,\<sigma>)" unfolding \<tau>(3) val_mem by blast
    have "\<sigma> \<in> HS_level(\<xi>)" using HN_sub(1) [OF \<tau>(1,2)] s(1) by blast
    then show ?thesis unfolding s(2) by (rule SE_I [OF \<tau>(1)])
  qed
  show "\<exists>Y. ?S(Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). ?S(Z))" if A: "\<And>x. x \<in> A \<Longrightarrow> ?S(x)" for A
  proof -
    let ?V = "\<lambda>\<xi>. {val(G,\<tau>). \<tau> \<in> HS_level(\<xi>)}"
    let ?f = "\<lambda>x. \<mu> \<xi>. x \<in> ?V(\<xi>)"
    let ?\<xi> = "\<Union>x\<in>A. ?f(x)"
    have o: "Ord(?f(x))" for x by (rule Ord_Least)
    then have \<xi>: "Ord(?\<xi>)" by (auto intro: Ord_UN)
    have "x \<in> ?V(?\<xi>)" if x: "x \<in> A" for x
    proof -
      from SE_D [OF A [OF x]] obtain \<xi> where "Ord(\<xi>)" "x \<in> ?V(\<xi>)" by blast
      then have "x \<in> ?V(?f(x))" by (rule LeastI [rotated])
      moreover have "?f(x) \<subseteq> ?\<xi>" using x by blast
      then have "HS_level(?f(x)) \<subseteq> HS_level(?\<xi>)" by (rule HN_mono)
      ultimately show ?thesis by blast
    qed
    then have 1: "A \<subseteq> ?V(?\<xi>)" by blast
    have 2: "?S(?V(?\<xi>))" using SE_I [OF Ord_succ [OF \<xi>] level_name(1) [OF \<xi>]] unfolding level_name(2) [OF \<xi>] .
    have 3: "Transset(?V(?\<xi>))" unfolding Transset_def
    proof (intro ballI subsetI)
      fix x y assume "x \<in> ?V(?\<xi>)" "y \<in> x"
      then obtain \<tau> where \<tau>: "\<tau> \<in> HS_level(?\<xi>)" "y \<in> val(G,\<tau>)" by blast
      then obtain \<sigma> p where s: "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "y = val(G,\<sigma>)" unfolding val_mem by blast
      have "\<sigma> \<in> HS_level(?\<xi>)" using HN_sub(1) [OF \<xi> \<tau>(1)] s(1) by blast
      then show "y \<in> ?V(?\<xi>)" using s(2) by blast
    qed
    have 4: "?S(Z)" if Z: "Z \<in> DPow'(?V(?\<xi>))" for Z
    proof -
      from Z obtain l p where l: "l \<in> list(?V(?\<xi>))" and p: "p \<in> formula" and Ze: "Z = {x\<in>?V(?\<xi>). sats(?V(?\<xi>), p, Cons(x,l))}"
        unfolding DPow'_def by blast
      from list_lift [OF l] obtain e where e: "e \<in> list(HS_level(?\<xi>))" "l = map(val(G),e)" by blast
      have "Z = val(G,def_name(HS_level(?\<xi>),p,e))" unfolding Ze e(2) by (rule val_def_name [OF \<xi> p e(1), symmetric])
      then show ?thesis using SE_I [OF Ord_succ [OF \<xi>] def_name_level [OF \<xi> p e(1)]] by simp
    qed
    show ?thesis using 1 2 3 4 by blast
  qed
qed

text \<open>The extension includes the ground model.\<close>

lemma check_level: "M(x) \<longrightarrow> (\<exists>\<xi>. Ord(\<xi>) \<and> check(top,x) \<in> HS_level(\<xi>))"
proof (rule impI)
  assume x: "M(x)"
  let ?T = "{check(top,y). y \<in> eclose({x})}"
  have t: "top \<in> P" by (rule forcing_notionD(1) [OF notion])
  have tM: "M(top)" using t PM by (rule mem_N)
  have sa: "stabilizer(Gr,check(top,y)) = Gr" for y
    unfolding stabilizer_def using check_act [OF automorphismD(4) [OF Gr_aut]] by blast
  have "HS_name(P,Gr,Fl,check(top,x))" unfolding HS_name_def
  proof (intro exI conjI ballI)
    show "check(top,x) \<in> ?T" using arg_in_eclose_sing [of x] by blast
    fix \<rho> assume "\<rho> \<in> ?T"
    then obtain y where y: "y \<in> eclose({x})" "\<rho> = check(top,y)" by blast
    show "stabilizer(Gr,\<rho>) \<in> Fl" unfolding y(2) sa by (rule Fl_Gr)
    show "\<rho> \<subseteq> ?T \<times> P"
    proof
      fix z assume "z \<in> \<rho>"
      then obtain w where "w \<in> y" "z = \<langle>check(top,w),top\<rangle>" unfolding y(2) by (subst (asm) check_eq) blast
      then show "z \<in> ?T \<times> P" using ecloseD [OF y(1)] t by blast
    qed
  qed
  moreover have "M(check(top,x))" by (rule N_by, intro closure FN_const [OF tM] FN_const [OF x])
  ultimately show "\<exists>\<xi>. Ord(\<xi>) \<and> check(top,x) \<in> HS_level(\<xi>)" by (rule HS_HN)
qed

theorem ground_in_extension: assumes x: "M(x)" shows "Symmetric_extension(M,P,Gr,Fl,G,x)"
proof -
  from check_level [of x] x obtain \<xi> where "Ord(\<xi>)" "check(top,x) \<in> HS_level(\<xi>)" by blast
  from SE_I [OF this] show ?thesis unfolding check_val [OF G_top] .
qed

end

section \<open>The full extension \<open>M[G]\<close>\<close>

text \<open>For the group whose only element is the identity, every name is hereditarily symmetric.\<close>

lemma trivial_system:
  assumes M: "inner_model(M)" and P: "M(P)" "M(leq)" "forcing_notion(P,leq,top)"
  shows "symmetric_system_in(M,P,leq,top,{id(P)},{{id(P)}})"
proof -
  interpret inner M using M by unfold_locales
  have t: "top \<in> P" by (rule forcing_notionD(1) [OF P(3)])
  have i: "id(P) O id(P) = id(P)" by (rule left_comp_id [OF id_type [THEN fun_is_rel]])
  have c: "converse(id(P)) = id(P)" unfolding id_def lam_def by blast
  have g: "automorphism_group(P,leq,top,{id(P)})"
    unfolding automorphism_group_def automorphism_def using t by (simp add: id_bij i c)
  have idM: "M(id(P))" unfolding id_def by (rule N_by, intro closure FN_const [OF P(1)])
  have GM: "M({id(P)})" "M({{id(P)}})" by (rule N_by, intro closure FN_const [OF idM])+
  have "normal_filter_in(M,P,leq,top,{id(P)},{{id(P)}})"
    unfolding normal_filter_in_def using g i c by auto
  then show ?thesis unfolding symmetric_system_in_def using P GM g by blast
qed

lemma HS_trivial: "HS_name(P,{id(P)},{{id(P)}},\<tau>) \<longleftrightarrow> P_name(P,\<tau>)"
proof
  assume "P_name(P,\<tau>)"
  then obtain T where T: "\<tau> \<in> T" "\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> P" unfolding P_name_def by blast
  have "stabilizer({id(P)},\<rho>) = {id(P)}" if \<rho>: "\<rho> \<in> T" for \<rho>
  proof -
    have "P_name(P,\<rho>)" unfolding P_name_def using T(2) \<rho> by blast
    then have "act(id(P),\<rho>) = \<rho>" using act_id [of P \<rho>] by blast
    then show ?thesis unfolding stabilizer_def by blast
  qed
  then show "HS_name(P,{id(P)},{{id(P)}},\<tau>)" unfolding HS_name_def using T by auto
qed (rule HS_P_name)

lemma Extension_symmetric: "Extension(M,P,G,x) \<longleftrightarrow> Symmetric_extension(M,P,{id(P)},{{id(P)}},G,x)"
  unfolding Extension_def Symmetric_extension_def HS_trivial ..

lemma inner_model_cong: assumes e: "\<And>x. M(x) \<longleftrightarrow> N(x)" and m: "inner_model(M)" shows "inner_model(N)"
  using m unfolding inner_model_def transitive_class_def almost_universal_def Goedel_closed_def e .

context generic
begin

lemma trivial_generic: "symmetric_generic(M,P,leq,top,G,{id(P)},{{id(P)}})"
  by (rule symmetric_generic.intro [OF generic_axioms], unfold_locales, rule trivial_system [OF inner PM leqM notion])

theorem extension_model: "inner_model(Extension(M,P,G))"
  by (rule inner_model_cong [OF iff_sym [OF Extension_symmetric] symmetric_generic.symmetric_model [OF trivial_generic]])

theorem extension_ground: "M(x) \<Longrightarrow> Extension(M,P,G,x)"
  unfolding Extension_symmetric by (rule symmetric_generic.ground_in_extension [OF trivial_generic])

text \<open>The pairs of the canonical name of \<open>p\<close> and \<open>p\<close>, for \<open>p \<in> P\<close>, form a name for the generic filter.\<close>

theorem extension_generic: "Extension(M,P,G,G)"
proof -
  let ?\<tau> = "{\<langle>check(top,p),p\<rangle>. p \<in> P}"
  have t: "top \<in> P" by (rule forcing_notionD(1) [OF notion])
  have 1: "M(?\<tau>)" by (rule N_by, intro closure FN_P FN_const [OF mem_N [OF t PM]])
  have 2: "P_name(P,?\<tau>)" by (rule P_name_I) (use check_name [OF t] in blast)
  have 3: "G = val(G,?\<tau>)"
  proof (rule equality_iffI)
    fix z
    have "z \<in> val(G,?\<tau>) \<longleftrightarrow> (\<exists>p\<in>P. p \<in> G \<and> z = val(G,check(top,p)))" unfolding val_mem by blast
    also have "\<dots> \<longleftrightarrow> z \<in> G" unfolding check_val [OF G_top] using G_P by blast
    finally show "z \<in> G \<longleftrightarrow> z \<in> val(G,?\<tau>)" by (rule iff_sym)
  qed
  show ?thesis unfolding Extension_def by (rule exI [of _ ?\<tau>], intro conjI 1 2 3)
qed

theorem extension_least:
  assumes N: "inner_model(N)" "\<And>x. M(x) \<Longrightarrow> N(x)" "N(G)" and x: "Extension(M,P,G,x)"
  shows "N(x)"
proof -
  interpret N: inner N using N(1) by unfold_locales
  from x obtain \<tau> where \<tau>: "M(\<tau>)" "x = val(G,\<tau>)" unfolding Extension_def by blast
  show ?thesis unfolding \<tau>(2) by (rule N.N_by, intro N.FN_val N.FN_const [OF N(3)] N.FN_const [OF N(2) [OF \<tau>(1)]])
qed

end

context symmetric_generic
begin

lemma symmetric_in_full: "Symmetric_extension(M,P,Gr,Fl,G,x) \<Longrightarrow> Extension(M,P,G,x)"
  unfolding Symmetric_extension_def Extension_def using HS_P_name by blast

end

end
