theory Lemma_7_1
  imports Finite_Conditions
begin

text \<open>
  Lemma 7.1: deciding a name from a support.

  Let \<open>X\<close> be nonempty and let \<open>\<rho>\<close> be a hereditarily supported name for the forcing notion \<open>Fn(X)\<close> of finite partial functions
  from \<open>\<omega>\<close> to \<open>X\<close>. If \<open>s\<close> supports \<open>\<rho>\<close>, then every condition whose domain includes \<open>s\<close> forces \<open>\<rho>\<close> to be equal to some set of
  the ground model, and the rank of this set is at most the name rank of \<open>\<rho>\<close>.
\<close>

section \<open>Definitions\<close>

text \<open>The name rank: \<open>nrk(\<rho>) = sup {nrk(\<nu>) + 1 : \<langle>\<nu>,r\<rangle> \<in> \<rho>}\<close>\<close>

definition name_rank :: "i \<Rightarrow> i"
  where "name_rank \<equiv> Vrecursor(\<lambda>f \<rho>. \<Union>z\<in>\<rho>. succ(f`fst(z)))"

text \<open>A permutation \<open>f\<close> acts on the conditions by \<open>(f p)(f i) = p(i)\<close>, and on names through this automorphism.\<close>

definition supports :: "[i,i,i] \<Rightarrow> o"
  where "supports(X,s,\<rho>) \<equiv> \<forall>f\<in>Perms. (\<forall>i\<in>s. f`i = i) \<longrightarrow> act(Fn_auto(X,f),\<rho>) = \<rho>"

text \<open>A name is hereditarily supported if it and all its iterated subnames have finite supports. Equivalently, it is a
  member of a set \<open>T\<close> of names with finite supports such that every subname of a member of \<open>T\<close> is in \<open>T\<close>.\<close>

definition hereditarily_supported :: "[i,i] \<Rightarrow> o"
  where "hereditarily_supported(X,\<rho>) \<equiv> \<exists>T. \<rho> \<in> T \<and> (\<forall>\<nu>\<in>T. \<nu> \<subseteq> T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>)))"

text \<open>\<open>p\<close> forces \<open>\<rho> = \<sigma>\<close>. See the definition of \<open>forces_equal\<close>.\<close>

definition forces_eq :: "[i,i,i,i] \<Rightarrow> o"
  where "forces_eq(X,p,\<rho>,\<sigma>) \<equiv> p \<in> forces_equal(Fn(X),Fn_order(X),\<langle>\<rho>,\<sigma>\<rangle>)"

lemma name_rank_eq: "name_rank(\<rho>) = (\<Union>z\<in>\<rho>. succ(name_rank(fst(z))))"
proof -
  have "name_rank(\<rho>) = (\<Union>z\<in>\<rho>. succ((\<lambda>x\<in>Vset(rank(\<rho>)). name_rank(x))`fst(z)))"
    by (rule def_Vrecursor [OF name_rank_def])
  also have "\<dots> = (\<Union>z\<in>\<rho>. succ(name_rank(fst(z))))"
    by (rule UN_cong [OF refl]) (simp add: fst_rank)
  finally show ?thesis .
qed


text \<open>The definition of hereditarily supported names, as a recursion\<close>

lemma hereditarily_supported_iff:
  "hereditarily_supported(X,\<rho>) \<longleftrightarrow>
    (\<exists>s\<in>Fin(nat). supports(X,s,\<rho>)) \<and> (\<forall>z\<in>\<rho>. \<exists>\<nu> r. z = \<langle>\<nu>,r\<rangle> \<and> r \<in> Fn(X) \<and> hereditarily_supported(X,\<nu>))"
proof
  assume "hereditarily_supported(X,\<rho>)"
  then obtain T where T: "\<rho> \<in> T" "\<forall>\<nu>\<in>T. \<nu> \<subseteq> T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))" unfolding hereditarily_supported_def by blast
  have "\<exists>\<nu> r. z = \<langle>\<nu>,r\<rangle> \<and> r \<in> Fn(X) \<and> hereditarily_supported(X,\<nu>)" if z: "z \<in> \<rho>" for z
  proof -
    have "z \<in> T \<times> Fn(X)" using T z by blast
    then obtain \<nu> r where "z = \<langle>\<nu>,r\<rangle>" "\<nu> \<in> T" "r \<in> Fn(X)" by blast
    then show ?thesis unfolding hereditarily_supported_def using T(2) by blast
  qed
  then show "(\<exists>s\<in>Fin(nat). supports(X,s,\<rho>)) \<and> (\<forall>z\<in>\<rho>. \<exists>\<nu> r. z = \<langle>\<nu>,r\<rangle> \<and> r \<in> Fn(X) \<and> hereditarily_supported(X,\<nu>))" using T by blast
next
  assume h: "(\<exists>s\<in>Fin(nat). supports(X,s,\<rho>)) \<and> (\<forall>z\<in>\<rho>. \<exists>\<nu> r. z = \<langle>\<nu>,r\<rangle> \<and> r \<in> Fn(X) \<and> hereditarily_supported(X,\<nu>))"
  let ?T = "{\<nu> \<in> eclose({\<rho>}). hereditarily_supported(X,\<nu>)}"
  have pr: "\<sigma> \<in> eclose({\<rho>})" if "\<langle>\<sigma>,p\<rangle> \<in> \<nu>" "\<nu> \<in> eclose({\<rho>})" for \<sigma> p \<nu>
  proof -
    have "\<langle>\<sigma>,p\<rangle> \<in> eclose({\<rho>})" using that(2,1) by (rule ecloseD)
    then have "{\<sigma>,\<sigma>} \<in> eclose({\<rho>})" by (rule ecloseD) (simp add: Pair_def)
    then show ?thesis by (rule ecloseD) simp
  qed
  have s: "\<nu> \<subseteq> ?T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))" if \<nu>: "\<nu> \<in> ?T" for \<nu>
  proof -
    from \<nu> obtain T where T: "\<nu> \<in> T" "\<forall>\<nu>\<in>T. \<nu> \<subseteq> T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))" unfolding hereditarily_supported_def by blast
    have "z \<in> ?T \<times> Fn(X)" if z: "z \<in> \<nu>" for z
    proof -
      have "z \<in> T \<times> Fn(X)" using T z by blast
      then obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "\<sigma> \<in> T" "p \<in> Fn(X)" by blast
      have "hereditarily_supported(X,\<sigma>)" unfolding hereditarily_supported_def using s(2) T(2) by blast
      moreover have "\<sigma> \<in> eclose({\<rho>})" using z \<nu> unfolding s(1) by (blast intro: pr)
      ultimately show ?thesis using s by blast
    qed
    then show ?thesis using T by blast
  qed
  have t: "\<rho> \<subseteq> ?T \<times> Fn(X)"
  proof
    fix z assume z: "z \<in> \<rho>"
    then obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "p \<in> Fn(X)" "hereditarily_supported(X,\<sigma>)" using h by blast
    have "\<sigma> \<in> eclose({\<rho>})" by (rule pr [OF z [unfolded s(1)] arg_in_eclose_sing])
    then show "z \<in> ?T \<times> Fn(X)" using s by blast
  qed
  have c: "\<forall>\<nu>\<in>cons(\<rho>,?T). \<nu> \<subseteq> cons(\<rho>,?T) \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))"
  proof
    fix \<nu> assume "\<nu> \<in> cons(\<rho>,?T)"
    then have "\<nu> = \<rho> \<or> \<nu> \<in> ?T" by blast
    then have "\<nu> \<subseteq> ?T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))" using t h s by blast
    then show "\<nu> \<subseteq> cons(\<rho>,?T) \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))" by blast
  qed
  show "hereditarily_supported(X,\<rho>)" unfolding hereditarily_supported_def by (rule exI [of _ "cons(\<rho>,?T)"], rule conjI [OF consI1 c])
qed

section \<open>Properties of the forcing relation\<close>

lemma forces_eq_mono:
  assumes "forces_eq(X,p,\<rho>,\<sigma>)" "q \<in> Fn(X)" "p \<subseteq> q" shows "forces_eq(X,q,\<rho>,\<sigma>)"
proof -
  have p: "p \<in> Fn(X)" using open_D(2) [OF open_forces_equal [OF Fn_notion]] assms(1) unfolding forces_eq_def by blast
  have "\<langle>q,p\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using assms(2,3) p by blast
  then show ?thesis using open_D(1) [OF open_forces_equal [OF Fn_notion] _ assms(2)] assms(1) unfolding forces_eq_def by blast
qed

text \<open>The clauses of the definition for a name \<open>\<rho>\<close> and a canonical name\<close>

lemma forces_check_I:
  assumes p: "p \<in> Fn(X)" and n: "P_name(Fn(X),\<rho>)"
    and 1: "\<And>\<nu> r q. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<Longrightarrow> q \<in> Fn(X) \<Longrightarrow> p \<subseteq> q \<Longrightarrow> r \<subseteq> q \<Longrightarrow> \<exists>t\<in>Fn(X). q \<subseteq> t \<and> (\<exists>y\<in>z. forces_eq(X,t,\<nu>,check(0,y)))"
    and 2: "\<And>y q. y \<in> z \<Longrightarrow> q \<in> Fn(X) \<Longrightarrow> p \<subseteq> q \<Longrightarrow> \<exists>t\<in>Fn(X). q \<subseteq> t \<and> (\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> r \<subseteq> t \<and> forces_eq(X,t,\<nu>,check(0,y)))"
  shows "forces_eq(X,p,\<rho>,check(0,z))"
proof (unfold forces_eq_def, subst forces_equal_eq, intro CollectI conjI ballI impI p)
  fix u q assume u: "u \<in> \<rho>" and q: "q \<in> Fn(X)" and h: "\<langle>q,p\<rangle> \<in> Fn_order(X) \<and> \<langle>q,snd(u)\<rangle> \<in> Fn_order(X)"
  from P_name_mem [OF n u] obtain \<nu> r where nr: "u = \<langle>\<nu>,r\<rangle>" by blast
  from h have "p \<subseteq> q" "r \<subseteq> q" unfolding Fn_order_iff nr by simp_all
  from 1 [OF _ q this] u obtain t y where t: "t \<in> Fn(X)" "q \<subseteq> t" "y \<in> z" "forces_eq(X,t,\<nu>,check(0,y))" unfolding nr by blast
  show "\<exists>r\<in>Fn(X). \<langle>r,q\<rangle> \<in> Fn_order(X) \<and> (\<exists>v\<in>check(0,z). \<langle>r,snd(v)\<rangle> \<in> Fn_order(X) \<and> r \<in> forces_equal(Fn(X),Fn_order(X),\<langle>fst(u),fst(v)\<rangle>))"
  proof (rule bexI [OF _ t(1)], intro conjI)
    show "\<langle>t,q\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using t(1,2) q by blast
    have "\<langle>check(0,y),0\<rangle> \<in> check(0,z)" by (subst check_eq [of 0 z]) (use t(3) in blast)
    moreover have "\<langle>t,0\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using t(1) Fn_0 by blast
    ultimately show "\<exists>v\<in>check(0,z). \<langle>t,snd(v)\<rangle> \<in> Fn_order(X) \<and> t \<in> forces_equal(Fn(X),Fn_order(X),\<langle>fst(u),fst(v)\<rangle>)"
      using t(4) unfolding forces_eq_def nr by (intro bexI [of _ "\<langle>check(0,y),0\<rangle>"]) simp_all
  qed
next
  fix v q assume v: "v \<in> check(0,z)" and q: "q \<in> Fn(X)" and h: "\<langle>q,p\<rangle> \<in> Fn_order(X) \<and> \<langle>q,snd(v)\<rangle> \<in> Fn_order(X)"
  from v obtain y where y: "y \<in> z" "v = \<langle>check(0,y),0\<rangle>" by (subst (asm) check_eq) blast
  have "p \<subseteq> q" using h unfolding Fn_order_iff by blast
  from 2 [OF y(1) q this] obtain t \<nu> r where t: "t \<in> Fn(X)" "q \<subseteq> t" "\<langle>\<nu>,r\<rangle> \<in> \<rho>" "r \<subseteq> t" "forces_eq(X,t,\<nu>,check(0,y))" by blast
  have rF: "r \<in> Fn(X)" using P_name_pair [OF n t(3)] by blast
  show "\<exists>r\<in>Fn(X). \<langle>r,q\<rangle> \<in> Fn_order(X) \<and> (\<exists>u\<in>\<rho>. \<langle>r,snd(u)\<rangle> \<in> Fn_order(X) \<and> r \<in> forces_equal(Fn(X),Fn_order(X),\<langle>fst(u),fst(v)\<rangle>))"
  proof (rule bexI [OF _ t(1)], intro conjI)
    show "\<langle>t,q\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using t(1,2) q by blast
    show "\<exists>u\<in>\<rho>. \<langle>t,snd(u)\<rangle> \<in> Fn_order(X) \<and> t \<in> forces_equal(Fn(X),Fn_order(X),\<langle>fst(u),fst(v)\<rangle>)"
      by (rule bexI [OF _ t(3)]) (use t(1,4,5) rF in \<open>simp add: Fn_order_iff forces_eq_def y(2)\<close>)
  qed
qed

section \<open>The action of permutations on names\<close>

abbreviation pact :: "[i,i,i] \<Rightarrow> i"
  where "pact(X,f,\<rho>) \<equiv> act(Fn_auto(X,f),\<rho>)"

lemma Fn_auto_type: "f \<in> Perms \<Longrightarrow> Fn_auto(X,f) \<in> Fn(X) \<rightarrow> Fn(X)"
  by (rule automorphismD(2) [OF Fn_auto])

lemma Fn_auto_comp: assumes f: "f \<in> Perms" and g: "g \<in> Perms" shows "Fn_auto(X,f O g) = Fn_auto(X,f) O Fn_auto(X,g)"
proof (rule fun_extension [OF Fn_auto_type [OF Perms_comp [OF f g]] comp_fun [OF Fn_auto_type [OF g] Fn_auto_type [OF f]]])
  fix p assume p: "p \<in> Fn(X)"
  have "(Fn_auto(X,f) O Fn_auto(X,g))`p = Fn_auto(X,f)`(Fn_auto(X,g)`p)" using Fn_auto_type [OF g] p by (rule comp_fun_apply)
  also have "\<dots> = shift(f,shift(g,p))" unfolding Fn_auto_def using p shift_Fn [OF g p] by simp
  also have "\<dots> = Fn_auto(X,f O g)`p" unfolding Fn_auto_def using shift_comp [OF FnD(1) [OF p] PermsD(2) [OF g]] p by simp
  finally show "Fn_auto(X,f O g)`p = (Fn_auto(X,f) O Fn_auto(X,g))`p" ..
qed

lemma pact_comp: "f \<in> Perms \<Longrightarrow> g \<in> Perms \<Longrightarrow> P_name(Fn(X),\<rho>) \<Longrightarrow> pact(X,f O g,\<rho>) = pact(X,f,pact(X,g,\<rho>))"
  using act_comp [OF Fn_auto_type] Fn_auto_comp by simp

lemma pact_name: "f \<in> Perms \<Longrightarrow> P_name(Fn(X),\<rho>) \<Longrightarrow> P_name(Fn(X),pact(X,f,\<rho>))"
  using act_name [OF Fn_auto_type] by blast

lemma pact_id: assumes "P_name(Fn(X),\<rho>)" shows "pact(X,id(nat),\<rho>) = \<rho>"
proof -
  have "Fn_auto(X,id(nat)) = id(Fn(X))" unfolding Fn_auto_def id_def [of "Fn(X)"]
    by (rule lam_cong [OF refl]) (rule shift_id [OF FnD(1)])
  then show ?thesis using act_id [of "Fn(X)" \<rho>] assms by simp
qed

lemma pact_inverse: assumes f: "f \<in> Perms" and n: "P_name(Fn(X),\<rho>)" shows "pact(X,converse(f),pact(X,f,\<rho>)) = \<rho>"
  using pact_comp [OF Perms_converse [OF f] f n] pact_id [OF n] left_comp_inverse [OF bij_is_inj [OF PermsD(1) [OF f]]] by simp

text \<open>A permutation that fixes the image of \<open>s\<close> under \<open>f\<close> is conjugate to one that fixes \<open>s\<close>.\<close>

lemma conj_perm:
  assumes f: "f \<in> Perms" and g: "g \<in> Perms" and s: "s \<subseteq> nat" and fix_s: "\<forall>i\<in>{f`i. i \<in> s}. g`i = i"
  shows "\<exists>h\<in>Perms. (\<forall>i\<in>s. h`i = i) \<and> f O h = g O f"
proof
  note c = Perms_converse [OF f]
  let ?h = "converse(f) O (g O f)"
  have gf: "g O f \<in> Perms" by (rule Perms_comp [OF g f])
  show h: "?h \<in> Perms" by (rule Perms_comp [OF c gf])
  have "?h`i = i" if i: "i \<in> s" for i
  proof -
    have iN: "i \<in> nat" using i s by blast
    have "?h`i = converse(f)`(g`(f`i))"
      using comp_fun_apply [OF PermsD(2) [OF gf] iN] comp_fun_apply [OF PermsD(2) [OF f] iN] by simp
    also have "\<dots> = converse(f)`(f`i)" using fix_s i by auto
    also have "\<dots> = i" using f iN by (rule Perms_inverse(1))
    finally show ?thesis .
  qed
  moreover have "f O ?h = g O f"
  proof -
    have "f O ?h = (f O converse(f)) O (g O f)" by (simp only: comp_assoc)
    also have "\<dots> = g O f" unfolding right_comp_inverse [OF bij_is_surj [OF PermsD(1) [OF f]]]
      by (rule left_comp_id [OF fun_is_rel [OF PermsD(2) [OF gf]]])
    finally show ?thesis .
  qed
  ultimately show "(\<forall>i\<in>s. ?h`i = i) \<and> f O ?h = g O f" by blast
qed

lemma supports_mono: "supports(X,s,\<rho>) \<Longrightarrow> s \<subseteq> t \<Longrightarrow> supports(X,t,\<rho>)"
  unfolding supports_def by blast

lemma supports_act:
  assumes f: "f \<in> Perms" and n: "P_name(Fn(X),\<rho>)" and s: "s \<subseteq> nat"
  shows "supports(X,{f`i. i \<in> s},pact(X,f,\<rho>)) \<longleftrightarrow> supports(X,s,\<rho>)"
proof -
  have one: "supports(X,{f`i. i \<in> s},pact(X,f,\<rho>))"
    if f: "f \<in> Perms" and n: "P_name(Fn(X),\<rho>)" and s: "s \<subseteq> nat" and h: "supports(X,s,\<rho>)" for f \<rho> s
    unfolding supports_def
  proof (intro ballI impI)
    fix g assume g: "g \<in> Perms" "\<forall>i\<in>{f`i. i \<in> s}. g`i = i"
    from conj_perm [OF f g(1) s g(2)] obtain k where k: "k \<in> Perms" "\<forall>i\<in>s. k`i = i" "f O k = g O f" by blast
    have "pact(X,g,pact(X,f,\<rho>)) = pact(X,f O k,\<rho>)" unfolding k(3) by (rule pact_comp [OF g(1) f n, symmetric])
    also have "\<dots> = pact(X,f,pact(X,k,\<rho>))" by (rule pact_comp [OF f k(1) n])
    also have "pact(X,k,\<rho>) = \<rho>" using h k(1,2) unfolding supports_def by blast
    finally show "pact(X,g,pact(X,f,\<rho>)) = pact(X,f,\<rho>)" .
  qed
  show ?thesis
  proof
    assume h: "supports(X,{f`i. i \<in> s},pact(X,f,\<rho>))"
    have fs: "{f`i. i \<in> s} \<subseteq> nat" using PermsD(4) [OF f] s by blast
    have "{converse(f)`i. i \<in> {f`i. i \<in> s}} = {i. i \<in> s}" unfolding RepFun_twice
      by (rule RepFun_cong [OF refl]) (use Perms_inverse(1) [OF f] s in blast)
    then show "supports(X,s,\<rho>)" using one [OF Perms_converse [OF f] pact_name [OF f n] fs h] pact_inverse [OF f n] by simp
  qed (rule one [OF f n s])
qed

section \<open>Hereditarily supported names\<close>

lemma hs_name: "hereditarily_supported(X,\<rho>) \<Longrightarrow> P_name(Fn(X),\<rho>)"
  unfolding hereditarily_supported_def P_name_def by blast

lemma hs_support: "hereditarily_supported(X,\<rho>) \<Longrightarrow> \<exists>s\<in>Fin(nat). supports(X,s,\<rho>)"
  unfolding hereditarily_supported_def by blast

lemma hs_sub: "hereditarily_supported(X,\<rho>) \<Longrightarrow> \<langle>\<nu>,r\<rangle> \<in> \<rho> \<Longrightarrow> hereditarily_supported(X,\<nu>) \<and> r \<in> Fn(X)"
  unfolding hereditarily_supported_def by blast

lemma hs_act: assumes f: "f \<in> Perms" and h: "hereditarily_supported(X,\<rho>)" shows "hereditarily_supported(X,pact(X,f,\<rho>))"
proof -
  from h obtain T where T: "\<rho> \<in> T" "\<forall>\<nu>\<in>T. \<nu> \<subseteq> T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,\<nu>))"
    unfolding hereditarily_supported_def by blast
  let ?T = "{pact(X,f,\<nu>). \<nu> \<in> T}"
  have "pact(X,f,\<nu>) \<subseteq> ?T \<times> Fn(X) \<and> (\<exists>s\<in>Fin(nat). supports(X,s,pact(X,f,\<nu>)))" if \<nu>: "\<nu> \<in> T" for \<nu>
  proof
    have h\<nu>: "hereditarily_supported(X,\<nu>)" unfolding hereditarily_supported_def using \<nu> T(2) by blast
    note n = hs_name [OF h\<nu>]
    show "pact(X,f,\<nu>) \<subseteq> ?T \<times> Fn(X)"
    proof
      fix z assume "z \<in> pact(X,f,\<nu>)"
      from act_pair_D [OF n this] obtain \<sigma> r where s: "\<langle>\<sigma>,r\<rangle> \<in> \<nu>" "r \<in> Fn(X)" "z = \<langle>pact(X,f,\<sigma>),Fn_auto(X,f)`r\<rangle>" by blast
      have "\<sigma> \<in> T" using T(2) \<nu> s(1) by blast
      then show "z \<in> ?T \<times> Fn(X)" unfolding s(3) using apply_type [OF Fn_auto_type [OF f] s(2)] by blast
    qed
    from hs_support [OF h\<nu>] obtain s where s: "s \<in> Fin(nat)" "supports(X,s,\<nu>)" by blast
    have "{f`i. i \<in> s} \<in> Fin(nat)" using s(1) by (induct set: Fin) (use PermsD(4) [OF f] in simp_all)
    moreover have "supports(X,{f`i. i \<in> s},pact(X,f,\<nu>))" using supports_act [OF f n FinD [OF s(1)]] s(2) by blast
    ultimately show "\<exists>s\<in>Fin(nat). supports(X,s,pact(X,f,\<nu>))" by blast
  qed
  then show ?thesis unfolding hereditarily_supported_def using T(1) by (intro exI [of _ ?T]) blast
qed

section \<open>The decided value\<close>

text \<open>The value of \<open>\<rho>\<close> that is decided by \<open>p\<close> consists of the values of the subnames \<open>\<nu>\<close>, for \<open>\<langle>\<nu>,r\<rangle> \<in> \<rho>\<close>, that are decided by
  extensions \<open>q\<close> of \<open>p\<close> and \<open>r\<close> whose domain is a support of \<open>\<nu>\<close>.\<close>

definition decided :: "[i,i] \<Rightarrow> i"
  where "decided(X) \<equiv> Vrecursor(\<lambda>h \<rho>. \<lambda>p\<in>Fn(X). \<Union>z\<in>\<rho>.
    {(h`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> snd(z) \<subseteq> q \<and> supports(X,domain(q),fst(z))}})"

lemma decided_eq: "decided(X,\<rho>) = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<rho>.
    {decided(X,fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> snd(z) \<subseteq> q \<and> supports(X,domain(q),fst(z))}})"
proof -
  let ?h = "\<lambda>x\<in>Vset(rank(\<rho>)). decided(X,x)"
  have h: "?h`fst(z) = decided(X,fst(z))" if "z \<in> \<rho>" for z using fst_rank [OF that] by simp
  have "decided(X,\<rho>) = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<rho>. {(?h`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> snd(z) \<subseteq> q \<and> supports(X,domain(q),fst(z))}})"
    by (rule def_Vrecursor [OF decided_def])
  also have "\<dots> = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<rho>. {decided(X,fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> snd(z) \<subseteq> q \<and> supports(X,domain(q),fst(z))}})"
    by (rule lam_cong [OF refl], rule UN_cong [OF refl]) (simp only: h)
  finally show ?thesis .
qed

lemma decided_mem:
  assumes p: "p \<in> Fn(X)" and n: "P_name(Fn(X),\<rho>)"
  shows "y \<in> decided(X,\<rho>)`p \<longleftrightarrow> (\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> (\<exists>q\<in>Fn(X). p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q))"
proof -
  have e: "decided(X,\<rho>)`p = (\<Union>z\<in>\<rho>. {decided(X,fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> snd(z) \<subseteq> q \<and> supports(X,domain(q),fst(z))}})"
    by (subst decided_eq) (rule beta [OF p])
  show ?thesis
  proof
    assume "y \<in> decided(X,\<rho>)`p"
    then obtain z q where z: "z \<in> \<rho>" and q: "q \<in> Fn(X)" "p \<subseteq> q" "snd(z) \<subseteq> q" "supports(X,domain(q),fst(z))" "y = decided(X,fst(z))`q"
      unfolding e by blast
    from P_name_mem [OF n z] obtain \<nu> r where nr: "z = \<langle>\<nu>,r\<rangle>" by blast
    show "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> (\<exists>q\<in>Fn(X). p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
      using z q unfolding nr fst_conv snd_conv by blast
  next
    assume "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> (\<exists>q\<in>Fn(X). p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
    then obtain \<nu> r q where z: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q: "q \<in> Fn(X)" "p \<subseteq> q" "r \<subseteq> q" "supports(X,domain(q),\<nu>)" "y = decided(X,\<nu>)`q" by blast
    show "y \<in> decided(X,\<rho>)`p" unfolding e by (rule UN_I [OF z], unfold fst_conv snd_conv) (use q in blast)
  qed
qed

lemma decided_shift:
  assumes f: "f \<in> Perms" shows "P_name(Fn(X),\<rho>) \<longrightarrow> (\<forall>p\<in>Fn(X). decided(X,pact(X,f,\<rho>))`shift(f,p) = decided(X,\<rho>)`p)"
proof (rule name_induct [of _ \<rho>], intro impI ballI)
  fix \<rho> p
  assume IH: "\<And>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<Longrightarrow> P_name(Fn(X),\<nu>) \<longrightarrow> (\<forall>p\<in>Fn(X). decided(X,pact(X,f,\<nu>))`shift(f,p) = decided(X,\<nu>)`p)"
    and n: "P_name(Fn(X),\<rho>)" and p: "p \<in> Fn(X)"
  have fp: "shift(f,p) \<in> Fn(X)" by (rule shift_Fn [OF f p])
  note fn = pact_name [OF f n]
  have sub: "p \<subseteq> q \<longleftrightarrow> shift(f,p) \<subseteq> shift(f,q)" if "p \<in> Fn(X)" "q \<in> Fn(X)" for p q
    using automorphismD(5) [OF Fn_auto [OF f] that(2,1)] that shift_Fn [OF f] unfolding Fn_auto_def Fn_order_iff by simp
  have key: "(p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q) \<longleftrightarrow>
      (shift(f,p) \<subseteq> shift(f,q) \<and> shift(f,r) \<subseteq> shift(f,q) \<and> supports(X,domain(shift(f,q)),pact(X,f,\<nu>)) \<and>
        y = decided(X,pact(X,f,\<nu>))`shift(f,q))"
    if s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q: "q \<in> Fn(X)" for \<nu> r q y
  proof -
    have nr: "r \<in> Fn(X)" "P_name(Fn(X),\<nu>)" using P_name_pair [OF n s] by blast+
    have 1: "supports(X,domain(q),\<nu>) \<longleftrightarrow> supports(X,domain(shift(f,q)),pact(X,f,\<nu>))"
      unfolding shift_domain [OF FnD(1) [OF q]] using supports_act [OF f nr(2) FinD [OF Fn_domain [OF q]]] by blast
    have 2: "decided(X,pact(X,f,\<nu>))`shift(f,q) = decided(X,\<nu>)`q" using IH [OF s] nr(2) q by blast
    show ?thesis unfolding 2 using sub [OF p q] sub [OF nr(1) q] 1 by blast
  qed
  have ap: "Fn_auto(X,f)`r = shift(f,r)" if "r \<in> Fn(X)" for r unfolding Fn_auto_def using that by simp
  show "decided(X,pact(X,f,\<rho>))`shift(f,p) = decided(X,\<rho>)`p"
  proof (rule equality_iffI)
    fix y
    show "y \<in> decided(X,pact(X,f,\<rho>))`shift(f,p) \<longleftrightarrow> y \<in> decided(X,\<rho>)`p" unfolding decided_mem [OF fp fn] decided_mem [OF p n]
    proof
      assume "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> pact(X,f,\<rho>) \<and> (\<exists>q\<in>Fn(X). shift(f,p) \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
      then obtain \<sigma> t q where z: "\<langle>\<sigma>,t\<rangle> \<in> pact(X,f,\<rho>)" and q: "q \<in> Fn(X)"
        and h: "shift(f,p) \<subseteq> q" "t \<subseteq> q" "supports(X,domain(q),\<sigma>)" "y = decided(X,\<sigma>)`q" by blast
      from act_pair_D [OF n z] obtain \<nu> r where s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" "r \<in> Fn(X)" "\<sigma> = pact(X,f,\<nu>)" "t = Fn_auto(X,f)`r" by blast
      let ?q = "shift(converse(f),q)"
      have q': "?q \<in> Fn(X)" "shift(f,?q) = q" using shift_Fn [OF Perms_converse [OF f] q] shift_inverse(2) [OF f q] by blast+
      have "p \<subseteq> ?q \<and> r \<subseteq> ?q \<and> supports(X,domain(?q),\<nu>) \<and> y = decided(X,\<nu>)`?q"
        unfolding key [OF s(1) q'(1)] q'(2) using h unfolding s(3,4) ap [OF s(2)] by blast
      then show "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> (\<exists>q\<in>Fn(X). p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
        using s(1) q'(1) by blast
    next
      assume "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> (\<exists>q\<in>Fn(X). p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
      then obtain \<nu> r q where s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q: "q \<in> Fn(X)"
        and h: "p \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q" by blast
      have r: "r \<in> Fn(X)" using P_name_pair [OF n s] by blast
      have m: "\<langle>pact(X,f,\<nu>),shift(f,r)\<rangle> \<in> pact(X,f,\<rho>)" using act_pair_I [OF s, of "Fn_auto(X,f)"] unfolding ap [OF r] .
      from h have "shift(f,p) \<subseteq> shift(f,q) \<and> shift(f,r) \<subseteq> shift(f,q) \<and> supports(X,domain(shift(f,q)),pact(X,f,\<nu>)) \<and>
          y = decided(X,pact(X,f,\<nu>))`shift(f,q)" unfolding key [OF s q] .
      then show "\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> pact(X,f,\<rho>) \<and> (\<exists>q\<in>Fn(X). shift(f,p) \<subseteq> q \<and> r \<subseteq> q \<and> supports(X,domain(q),\<nu>) \<and> y = decided(X,\<nu>)`q)"
        using m shift_Fn [OF f q] by blast
    qed
  qed
qed

section \<open>The rank of the decided value\<close>

lemma name_rank_Ord: "Ord(name_rank(\<rho>))"
proof -
  have "\<forall>\<rho>. rank(\<rho>) = \<alpha> \<longrightarrow> Ord(name_rank(\<rho>))" if "Ord(\<alpha>)" for \<alpha> using that
  proof (induct \<alpha> rule: trans_induct)
    case (step \<alpha>)
    show ?case
    proof (intro allI impI)
      fix \<rho> assume e: "rank(\<rho>) = \<alpha>"
      have "Ord(name_rank(fst(z)))" if z: "z \<in> \<rho>" for z
        using step(2) [of "rank(fst(z))"] ltD [OF fst_rank [OF z]] unfolding e by blast
      then show "Ord(name_rank(\<rho>))" by (subst name_rank_eq) (auto intro: Ord_UN)
    qed
  qed
  from this [OF Ord_rank] show ?thesis by blast
qed

lemma decided_rank: "P_name(Fn(X),\<rho>) \<longrightarrow> (\<forall>p\<in>Fn(X). rank(decided(X,\<rho>)`p) \<subseteq> name_rank(\<rho>))"
proof (rule name_induct [of _ \<rho>], intro impI ballI)
  fix \<rho> p
  assume IH: "\<And>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<Longrightarrow> P_name(Fn(X),\<nu>) \<longrightarrow> (\<forall>p\<in>Fn(X). rank(decided(X,\<nu>)`p) \<subseteq> name_rank(\<nu>))"
    and n: "P_name(Fn(X),\<rho>)" and p: "p \<in> Fn(X)"
  show "rank(decided(X,\<rho>)`p) \<subseteq> name_rank(\<rho>)"
  proof
    fix \<zeta> assume "\<zeta> \<in> rank(decided(X,\<rho>)`p)"
    then obtain y where y: "y \<in> decided(X,\<rho>)`p" "\<zeta> \<in> succ(rank(y))" by (subst (asm) rank) blast
    from y(1) obtain \<nu> r q where s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q: "q \<in> Fn(X)" "y = decided(X,\<nu>)`q" unfolding decided_mem [OF p n] by blast
    have "rank(y) \<subseteq> name_rank(\<nu>)" using IH [OF s] P_name_pair [OF n s] q by blast
    then have "rank(y) \<le> name_rank(\<nu>)" using name_rank_Ord Ord_rank by (rule subset_imp_le)
    moreover have "\<zeta> \<le> rank(y)" using y(2) by (rule ltI) simp
    ultimately have "\<zeta> \<le> name_rank(\<nu>)" by (rule le_trans [rotated])
    then have "\<zeta> \<in> succ(name_rank(\<nu>))" by (rule ltD)
    then have "\<zeta> \<in> (\<Union>z\<in>\<rho>. succ(name_rank(fst(z))))" by (intro UN_I [OF s]) simp
    then show "\<zeta> \<in> name_rank(\<rho>)" unfolding name_rank_eq [of \<rho>, symmetric] .
  qed
qed

section \<open>The lemma\<close>

lemma Fn_cover: assumes X: "X \<noteq> 0" and s: "s \<in> Fin(nat)" and q: "q \<in> Fn(X)" shows "\<exists>t\<in>Fn(X). q \<subseteq> t \<and> s \<subseteq> domain(t)"
  using s
proof (induct set: Fin)
  case 0 show ?case using q by blast
next
  case (cons a b)
  then obtain t where t: "t \<in> Fn(X)" "q \<subseteq> t" "b \<subseteq> domain(t)" by blast
  show ?case
  proof (cases "a \<in> domain(t)")
    case True then show ?thesis using t by blast
  next
    case False
    from X obtain x where x: "x \<in> X" by blast
    have "cons(\<langle>a,x\<rangle>,t) \<in> Fn(X)" by (rule Fn_extend [OF t(1) cons(1) False x])
    moreover have "q \<subseteq> cons(\<langle>a,x\<rangle>,t)" "cons(a,b) \<subseteq> domain(cons(\<langle>a,x\<rangle>,t))" using t(2,3) by auto
    ultimately show ?thesis by blast
  qed
qed

text \<open>Two extensions of \<open>p\<close> become compatible after a permutation that fixes the domain of \<open>p\<close> pointwise.\<close>

lemma make_compatible:
  assumes p: "p \<in> Fn(X)" and q: "q \<in> Fn(X)" "p \<subseteq> q" and r: "r \<in> Fn(X)" "p \<subseteq> r"
  shows "\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,q) \<union> r \<in> Fn(X)"
proof -
  let ?A = "{t\<in>Fn(X). t \<union> r \<in> Fn(X)}"
  have "\<exists>f\<in>Perms. (\<forall>i\<in>domain(p). f`i = i) \<and> shift(f,q) \<in> ?A"
  proof (rule move_condition [OF _ _ _ q])
    show "?A \<subseteq> Fn(X)" by blast
    have "p \<union> r = r" using r(2) by blast
    then show "p \<in> ?A" using p r(1) by simp
    fix t x assume t: "t \<in> ?A" and x: "x \<in> X"
    then have u: "t \<union> r \<in> Fn(X)" by blast
    from Fn_bounded [OF u] obtain m where m: "m \<in> nat" "domain(t \<union> r) \<subseteq> m" by blast
    have md: "m \<notin> domain(t \<union> r)"
    proof
      assume "m \<in> domain(t \<union> r)"
      from subsetD [OF m(2) this] show False by (rule mem_irrefl)
    qed
    have 1: "cons(\<langle>m,x\<rangle>,t \<union> r) \<in> Fn(X)" by (rule Fn_extend [OF u m(1) md x])
    then have 2: "cons(\<langle>m,x\<rangle>,t) \<in> Fn(X)" by (rule Fn_subset) blast
    have "cons(\<langle>m,x\<rangle>,t) \<union> r = cons(\<langle>m,x\<rangle>,t \<union> r)" by blast
    then have "cons(\<langle>m,x\<rangle>,t) \<in> ?A" using 1 2 by simp
    moreover have "m \<notin> domain(t)" using md by blast
    ultimately show "\<exists>m\<in>nat. m \<notin> domain(t) \<and> cons(\<langle>m,x\<rangle>,t) \<in> ?A" using m(1) by blast
  qed
  then show ?thesis by blast
qed

theorem forces_decided:
  assumes X: "X \<noteq> 0"
  shows "hereditarily_supported(X,\<rho>) \<longrightarrow>
    (\<forall>p\<in>Fn(X). supports(X,domain(p),\<rho>) \<longrightarrow> forces_eq(X,p,\<rho>,check(0,decided(X,\<rho>)`p)))"
proof (rule name_induct [of _ \<rho>], intro impI ballI)
  fix \<rho> p
  assume IH: "\<And>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<Longrightarrow> hereditarily_supported(X,\<nu>) \<longrightarrow>
      (\<forall>p\<in>Fn(X). supports(X,domain(p),\<nu>) \<longrightarrow> forces_eq(X,p,\<nu>,check(0,decided(X,\<nu>)`p)))"
    and h: "hereditarily_supported(X,\<rho>)" and p: "p \<in> Fn(X)" and sp: "supports(X,domain(p),\<rho>)"
  note n = hs_name [OF h]
  show "forces_eq(X,p,\<rho>,check(0,decided(X,\<rho>)`p))"
  proof (rule forces_check_I [OF p n])
    fix \<nu> r q assume s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q: "q \<in> Fn(X)" "p \<subseteq> q" "r \<subseteq> q"
    have h\<nu>: "hereditarily_supported(X,\<nu>)" using hs_sub [OF h s] by blast
    from hs_support [OF h\<nu>] obtain u where u: "u \<in> Fin(nat)" "supports(X,u,\<nu>)" by blast
    from Fn_cover [OF X u(1) q(1)] obtain t where t: "t \<in> Fn(X)" "q \<subseteq> t" "u \<subseteq> domain(t)" by blast
    have st: "supports(X,domain(t),\<nu>)" using u(2) t(3) by (rule supports_mono)
    have "decided(X,\<nu>)`t \<in> decided(X,\<rho>)`p" unfolding decided_mem [OF p n] using s t(1,2) q(2,3) st by blast
    moreover have "forces_eq(X,t,\<nu>,check(0,decided(X,\<nu>)`t))" using IH [OF s] h\<nu> t(1) st by blast
    ultimately show "\<exists>t\<in>Fn(X). q \<subseteq> t \<and> (\<exists>y\<in>decided(X,\<rho>)`p. forces_eq(X,t,\<nu>,check(0,y)))" using t(1,2) by blast
  next
    fix y q assume "y \<in> decided(X,\<rho>)`p" and q: "q \<in> Fn(X)" "p \<subseteq> q"
    then obtain \<nu> r q' where s: "\<langle>\<nu>,r\<rangle> \<in> \<rho>" and q': "q' \<in> Fn(X)" "p \<subseteq> q'" "r \<subseteq> q'" "supports(X,domain(q'),\<nu>)" "y = decided(X,\<nu>)`q'"
      unfolding decided_mem [OF p n] by blast
    have h\<nu>: "hereditarily_supported(X,\<nu>)" and rF: "r \<in> Fn(X)" using hs_sub [OF h s] by blast+
    from make_compatible [OF p q'(1,2) q] obtain f where f: "f \<in> Perms" "\<forall>i\<in>domain(p). f`i = i" "shift(f,q') \<union> q \<in> Fn(X)" by blast
    let ?t = "shift(f,q') \<union> q" let ?\<nu> = "pact(X,f,\<nu>)"
    have "pact(X,f,\<rho>) = \<rho>" using sp f(1,2) unfolding supports_def by blast
    moreover have "Fn_auto(X,f)`r = shift(f,r)" unfolding Fn_auto_def using rF by simp
    ultimately have s': "\<langle>?\<nu>,shift(f,r)\<rangle> \<in> \<rho>" using act_pair_I [OF s, of "Fn_auto(X,f)"] by simp
    have fq: "shift(f,q') \<in> Fn(X)" by (rule shift_Fn [OF f(1) q'(1)])
    have "supports(X,domain(shift(f,q')),?\<nu>)"
      unfolding shift_domain [OF FnD(1) [OF q'(1)]] using supports_act [OF f(1) hs_name [OF h\<nu>] FinD [OF Fn_domain [OF q'(1)]]] q'(4) by blast
    then have "forces_eq(X,shift(f,q'),?\<nu>,check(0,decided(X,?\<nu>)`shift(f,q')))" using IH [OF s'] hs_act [OF f(1) h\<nu>] fq by blast
    moreover have "decided(X,?\<nu>)`shift(f,q') = y" unfolding q'(5) using decided_shift [OF f(1), of X \<nu>] hs_name [OF h\<nu>] q'(1) by blast
    ultimately have "forces_eq(X,shift(f,q'),?\<nu>,check(0,y))" by simp
    then have "forces_eq(X,?t,?\<nu>,check(0,y))" using f(3) by (rule forces_eq_mono) blast
    moreover have "shift(f,r) \<subseteq> ?t" using shift_mono [OF q'(3)] by blast
    ultimately show "\<exists>t\<in>Fn(X). q \<subseteq> t \<and> (\<exists>\<nu> r. \<langle>\<nu>,r\<rangle> \<in> \<rho> \<and> r \<subseteq> t \<and> forces_eq(X,t,\<nu>,check(0,y)))" using s' f(3) by blast
  qed
qed

theorem Lemma_7_1:
  assumes X: "X \<noteq> 0" and \<rho>: "hereditarily_supported(X,\<rho>)" and s: "s \<in> Fin(nat)" "supports(X,s,\<rho>)"
    and p: "p \<in> Fn(X)" "s \<subseteq> domain(p)"
  shows "\<exists>z\<in>Vset(succ(name_rank(\<rho>))). forces_eq(X,p,\<rho>,check(0,z))"
proof
  let ?z = "decided(X,\<rho>)`p"
  have "supports(X,domain(p),\<rho>)" using s(2) p(2) by (rule supports_mono)
  then show "forces_eq(X,p,\<rho>,check(0,?z))" using forces_decided [OF X] \<rho> p(1) by blast
  have "rank(?z) \<subseteq> name_rank(\<rho>)" using decided_rank [of X \<rho>] hs_name [OF \<rho>] p(1) by blast
  then have "rank(?z) \<le> name_rank(\<rho>)" using name_rank_Ord Ord_rank by (rule subset_imp_le)
  then show "?z \<in> Vset(succ(name_rank(\<rho>)))" by (rule VsetI)
qed

end
