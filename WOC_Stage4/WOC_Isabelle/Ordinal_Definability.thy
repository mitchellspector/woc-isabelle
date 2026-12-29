theory Ordinal_Definability
  imports Definable_Operations
begin

text \<open>
  Relative ordinal definability in the sense of Myhill and Scott, as in Section 4 of Mitchell Spector,
  "The Incompatibility of Infinite-Exponent Partition Relations with Well-Ordered Choice"
  (Hexagon 2612.06433). \<open>OD(ps,y)\<close> says that \<open>y\<close> is definable from the set parameters in the finite list
  \<open>ps\<close> and finitely many ordinals. So \<open>OD([],\<sqdot>)\<close> is the class OD, \<open>OD([p],\<sqdot>)\<close> is \<open>OD\<^sub>p\<close> and \<open>OD([p,x],\<sqdot>)\<close> is \<open>OD\<^sub>p\<^sub>,\<^sub>x\<close>.

  The main results: everything definable in V from the parameters and ordinals is in the class
  (\<open>OD_I\<close>); the class is itself definable, uniformly in the parameters (\<open>DEF_OD\<close>); it is closed under definable
  operations; and every set of its members is well-ordered by least codes, uniformly in the parameters
  (\<open>OD_order_wo\<close>). No choice is used.
\<close>

section \<open>Codes\<close>

text \<open>
  The set parameters form a finite list \<open>ps\<close>. A code consists of an ordinal \<open>\<theta>\<close> and a pair \<open>c = \<langle>\<phi>,e\<rangle>\<close> of a
  formula and a finite tuple of ordinals below \<open>\<theta>\<close>. It code_defines \<open>y\<close> if the parameters and \<open>y\<close> belong to
  \<open>V_\<theta>\<close> and \<open>y\<close> is the unique object satisfying \<open>\<phi>\<close> in \<open>V_\<theta>\<close> with the parameters \<open>ps\<close> and \<open>e\<close>.
\<close>

definition Codes :: "i \<Rightarrow> i"
  where "Codes(\<theta>) \<equiv> formula \<times> list(\<theta>)"

definition code_defines :: "[i,i,i,i] \<Rightarrow> o"
  where "code_defines(ps,\<theta>,c,y) \<equiv> ps \<in> list(Vset(\<theta>)) \<and> y \<in> Vset(\<theta>) \<and>
    (\<forall>z\<in>Vset(\<theta>). sats(Vset(\<theta>), fst(c), Cons(z, ps @ snd(c))) \<longleftrightarrow> z = y)"

definition OD :: "[i,i] \<Rightarrow> o"
  where "OD(ps,y) \<equiv> \<exists>\<theta>. Ord(\<theta>) \<and> (\<exists>c\<in>Codes(\<theta>). code_defines(ps,\<theta>,c,y))"

lemma code_defines_unique: "code_defines(ps,\<theta>,c,y) \<Longrightarrow> code_defines(ps,\<theta>,c,z) \<Longrightarrow> z = y"
  unfolding code_defines_def by blast

section \<open>Everything definable from ordinals and the parameters is in OD\<close>

lemma list_in_Vset: assumes "ps \<in> list(A)" "rank(A) \<le> \<theta>" shows "ps \<in> list(Vset(\<theta>))"
proof -
  have "A \<subseteq> Vset(rank(A))" by (rule arg_subset_Vset_rank)
  also have "\<dots> \<subseteq> Vset(\<theta>)" using subset_refl le_imp_subset [OF assms(2)] by (rule Vfrom_mono)
  finally show ?thesis using assms(1) list_mono by blast
qed

lemma ordinals_in_Vset: assumes o: "Ord(\<theta>)" shows "\<theta> \<subseteq> Vset(\<theta>)"
proof
  fix \<nu> assume "\<nu> \<in> \<theta>"
  with o have "\<nu> < \<theta>" "Ord(\<nu>)" by (blast intro: ltI Ord_in_Ord)+
  then show "\<nu> \<in> Vset(\<theta>)" by (intro VsetI) (simp add: rank_of_Ord)
qed

theorem OD_I:
  assumes d: "DEF[P]" and ps: "ps \<in> list(A)" and e: "e \<in> list(\<alpha>)" and \<alpha>: "Ord(\<alpha>)"
    and y: "P(Cons(y, ps @ e))" and u: "\<And>z. P(Cons(z, ps @ e)) \<Longrightarrow> z = y"
  shows "OD(ps,y)"
  apply (rule DEF_E [OF d])
  subgoal premises h for \<phi> Cl
  proof -
    let ?\<beta> = "succ(rank(y)) \<union> rank(A) \<union> \<alpha>"
    have "Ord(?\<beta>)" using \<alpha> by simp
    then obtain \<theta> where \<theta>: "?\<beta> < \<theta>" and c: "Cl(\<theta>)"
      using UnboundedD [OF Closed_Unbounded_imp_Unbounded [OF h(2)]] by blast
    have o: "Ord(\<theta>)" using \<theta> by (rule lt_Ord2)
    have 1: "succ(rank(y)) < \<theta>" "rank(A) < \<theta>" "\<alpha> < \<theta>" using \<theta> \<alpha> by (simp_all add: Un_least_lt_iff)
    have y\<theta>: "y \<in> Vset(\<theta>)" by (rule VsetI, rule succ_leE, rule leI, rule 1(1))
    have p\<theta>: "ps \<in> list(Vset(\<theta>))" using ps leI [OF 1(2)] by (rule list_in_Vset)
    have "\<alpha> \<subseteq> \<theta>" using 1(3) by (rule leI [THEN le_imp_subset])
    then have e\<theta>: "e \<in> list(\<theta>)" using e list_mono by blast
    then have eV: "e \<in> list(Vset(\<theta>))" using ordinals_in_Vset [OF o] list_mono by blast
    have "\<forall>z\<in>Vset(\<theta>). sats(Vset(\<theta>), \<phi>, Cons(z, ps @ e)) \<longleftrightarrow> z = y"
    proof
      fix z assume z: "z \<in> Vset(\<theta>)"
      have "Cons(z, ps @ e) \<in> list(Vset(\<theta>))" using z p\<theta> eV by simp
      from h(3) [OF c this] show "sats(Vset(\<theta>), \<phi>, Cons(z, ps @ e)) \<longleftrightarrow> z = y" using y u by blast
    qed
    then have "code_defines(ps, \<theta>, \<langle>\<phi>,e\<rangle>, y)" unfolding code_defines_def using p\<theta> y\<theta> by simp
    moreover have "\<langle>\<phi>,e\<rangle> \<in> Codes(\<theta>)" unfolding Codes_def using h(1) e\<theta> by blast
    ultimately show ?thesis unfolding OD_def using o by blast
  qed
  done

theorem OD_FUN:
  assumes "FUN[\<lambda>e. F(e)]" "ps \<in> list(A)" "e \<in> list(\<alpha>)" "Ord(\<alpha>)" shows "OD(ps, F(ps @ e))"
  by (rule OD_I [OF FUN_D [OF assms(1)] assms(2-4)]) simp_all

section \<open>OD is itself definable, and is enumerated by pairs of ordinals\<close>

text \<open>A definable bijection from \<open>\<omega> \<times> \<omega>\<close> onto \<open>\<omega>\<close>\<close>

definition pairing :: i
  where "pairing \<equiv> ordermap(nat \<times> nat, csquare_rel(nat))"

lemma pairing_bij: "pairing \<in> bij(nat \<times> nat, nat)"
proof -
  let ?o = "ordertype(nat \<times> nat, csquare_rel(nat))"
  have w: "well_ord(nat \<times> nat, csquare_rel(nat))" using Ord_nat by (rule well_ord_csquare)
  have b: "ordermap(nat \<times> nat, csquare_rel(nat)) \<in> bij(nat \<times> nat, ?o)" using w by (rule ordermap_bij)
  have "\<not> InfCard(y)" if "y \<in> nat" for y
  proof
    assume "InfCard(y)"
    then have "nat \<le> y" by (simp add: InfCard_def)
    moreover have "y < nat" using that by (rule ltI) simp
    ultimately have "nat < nat" by (rule lt_trans1)
    then show False by (rule lt_irrefl)
  qed
  then have le: "?o \<le> nat" by (intro ordertype_csquare_le [OF InfCard_nat]) blast
  have "\<not> ?o < nat"
  proof
    assume "?o < nat"
    then have fo: "Finite(?o)" by (blast intro: nat_into_Finite dest: ltD)
    have "nat \<times> nat \<approx> ?o" unfolding eqpoll_def using b by (rule exI)
    then have "Finite(nat \<times> nat)" using fo by (rule eqpoll_imp_Finite_iff [THEN iffD2])
    moreover have "{0} \<times> nat \<subseteq> nat \<times> nat" by blast
    ultimately have "Finite({0} \<times> nat)" by (rule subset_Finite [rotated])
    then have "Finite(nat)" by (rule eqpoll_imp_Finite_iff [OF prod_singleton_eqpoll, THEN iffD1])
    then show False using nat_not_Finite by blast
  qed
  with le have "?o = nat" by (blast elim: leE)
  with b show ?thesis unfolding pairing_def by simp
qed

lemma FUN_pairing [defn]: "FUN[\<lambda>e. pairing]"
  unfolding pairing_def by (intro defn)

text \<open>The order of the codes: first by the number of the formula, then by the length of the tuple, and
  finally lexicographically.\<close>

definition code_order :: "i \<Rightarrow> i"
  where "code_order(\<theta>) \<equiv> rmult(formula, measure(formula, enum(pairing)), list(\<theta>), rlist(\<theta>, Memrel(\<theta>)))"

lemma code_order_wo: assumes o: "Ord(\<theta>)" shows "well_ord(Codes(\<theta>), code_order(\<theta>))"
proof -
  have "Nat_Times_Nat(pairing)" using bij_is_inj [OF pairing_bij] by (rule Nat_Times_Nat.intro)
  then have "well_ord(formula, measure(formula, enum(pairing)))" by (rule Nat_Times_Nat.well_ord_formula)
  moreover have "well_ord(list(\<theta>), rlist(\<theta>, Memrel(\<theta>)))" using well_ord_Memrel [OF o] by (rule well_ord_rlist)
  ultimately show ?thesis unfolding Codes_def code_order_def by (rule well_ord_rmult)
qed

text \<open>The code at position \<open>\<beta>\<close> for the ordinal \<open>\<theta>\<close>, and the object it defines, or \<open>0\<close> if it defines none\<close>

definition code_at :: "[i,i] \<Rightarrow> i"
  where "code_at(\<theta>,\<beta>) \<equiv> converse(ordermap(Codes(\<theta>), code_order(\<theta>)))`\<beta>"

definition OD_at :: "[i,i,i] \<Rightarrow> i"
  where "OD_at(ps,\<theta>,\<beta>) \<equiv> THE y. code_at(\<theta>,\<beta>) \<in> Codes(\<theta>) \<and> code_defines(ps, \<theta>, code_at(\<theta>,\<beta>), y)"

lemma DEF_code_defines [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. D(e)] \<Longrightarrow> DEF[\<lambda>e. code_defines(A(e), B(e), C(e), D(e))]"
  by (rule DEF_comp4 [of code_defines], unfold code_defines_def, intro defn)

lemma FUN_Codes [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Codes(A(e))]"
  by (rule FUN_comp1 [of Codes], unfold Codes_def, intro defn)

lemma FUN_code_at [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. code_at(A(e), B(e))]"
  by (rule FUN_comp2 [of code_at], unfold code_at_def code_order_def, intro defn)

lemma FUN_OD_at [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. OD_at(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of OD_at], unfold OD_at_def, intro defn)

lemma DEF_OD [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. OD(A(e), B(e))]"
  by (rule DEF_comp2 [of OD], unfold OD_def, intro defn)

lemma OD_at_onto: assumes y: "OD(ps,y)" shows "\<exists>\<theta> \<beta>. Ord(\<theta>) \<and> Ord(\<beta>) \<and> y = OD_at(ps,\<theta>,\<beta>)"
proof -
  from y obtain \<theta> c where \<theta>: "Ord(\<theta>)" and c: "c \<in> Codes(\<theta>)" and d: "code_defines(ps,\<theta>,c,y)"
    unfolding OD_def by blast
  let ?m = "ordermap(Codes(\<theta>), code_order(\<theta>))" and ?o = "ordertype(Codes(\<theta>), code_order(\<theta>))"
  have w: "well_ord(Codes(\<theta>), code_order(\<theta>))" using \<theta> by (rule code_order_wo)
  have b: "?m \<in> bij(Codes(\<theta>), ?o)" using w by (rule ordermap_bij)
  have "?m`c \<in> ?o" using bij_is_fun [OF b] c by (rule apply_type)
  then have \<beta>: "Ord(?m`c)" using Ord_ordertype [OF w] by (blast intro: Ord_in_Ord)
  have e: "code_at(\<theta>, ?m`c) = c" unfolding code_at_def using b c by (rule left_inverse_bij)
  have "OD_at(ps, \<theta>, ?m`c) = y" unfolding OD_at_def e
    using c d by (intro the_equality) (blast intro: code_defines_unique)+
  then show ?thesis using \<theta> \<beta> by blast
qed

lemma OD_0: assumes ps: "ps \<in> list(A)" shows "OD(ps,0)"
proof (rule OD_I [OF _ ps list.Nil Ord_0])
  show "DEF[\<lambda>e. hd(e) = 0]" by (intro defn)
qed simp_all

lemma OD_at_OD: assumes ps: "ps \<in> list(A)" and \<theta>: "Ord(\<theta>)" shows "OD(ps, OD_at(ps,\<theta>,\<beta>))"
proof (cases "\<exists>y. code_at(\<theta>,\<beta>) \<in> Codes(\<theta>) \<and> code_defines(ps, \<theta>, code_at(\<theta>,\<beta>), y)")
  case True
  then obtain y where y: "code_at(\<theta>,\<beta>) \<in> Codes(\<theta>)" "code_defines(ps, \<theta>, code_at(\<theta>,\<beta>), y)" by blast
  then have "OD_at(ps,\<theta>,\<beta>) = y" unfolding OD_at_def by (intro the_equality) (blast intro: code_defines_unique)+
  then show ?thesis unfolding OD_def using y \<theta> by blast
next
  case False
  then have "OD_at(ps,\<theta>,\<beta>) = 0" unfolding OD_at_def by (intro the_0) blast
  then show ?thesis using OD_0 [OF ps] by simp
qed

section \<open>Closure properties\<close>

text \<open>One set parameter \<open>p\<close>\<close>

lemma four_ordinals:
  assumes "Ord(a)" "Ord(b)" "Ord(c)" "Ord(d)"
  shows "\<exists>\<alpha>. Ord(\<alpha>) \<and> a \<in> \<alpha> \<and> b \<in> \<alpha> \<and> c \<in> \<alpha> \<and> d \<in> \<alpha>"
proof (intro exI conjI)
  let ?\<alpha> = "succ(a) \<union> succ(b) \<union> succ(c) \<union> succ(d)"
  show "Ord(?\<alpha>)" using assms by simp
  show "a \<in> ?\<alpha>" "b \<in> ?\<alpha>" "c \<in> ?\<alpha>" "d \<in> ?\<alpha>" by blast+
qed

lemma OD_param: "OD([p], p)"
  using OD_FUN [OF FUN_hd, of "[p]" "{p}" "[]" 0] by simp

lemma OD_ordinal: assumes "Ord(\<alpha>)" shows "OD([p], \<alpha>)"
proof -
  have "OD([p], (\<lambda>e. hd(tl(e)))([p] @ [\<alpha>]))"
    by (rule OD_FUN [of _ _ "{p}" _ "succ(\<alpha>)"], intro defn) (use assms in simp_all)
  then show ?thesis by simp
qed

theorem OD_closed2:
  assumes g: "FUN[\<lambda>e. G(hd(e), hd(tl(e)))]" and x: "OD([p],x)" and y: "OD([p],y)"
  shows "OD([p], G(x,y))"
proof -
  from OD_at_onto [OF x] obtain a b where ab: "Ord(a)" "Ord(b)" "x = OD_at([p],a,b)" by blast
  from OD_at_onto [OF y] obtain c d where cd: "Ord(c)" "Ord(d)" "y = OD_at([p],c,d)" by blast
  from four_ordinals [OF ab(1,2) cd(1,2)] obtain \<alpha> where \<alpha>: "Ord(\<alpha>)" "a \<in> \<alpha>" "b \<in> \<alpha>" "c \<in> \<alpha>" "d \<in> \<alpha>" by blast
  let ?F = "\<lambda>e. G(OD_at([hd(e)], hd(tl(e)), hd(tl(tl(e)))),
      OD_at([hd(e)], hd(tl(tl(tl(e)))), hd(tl(tl(tl(tl(e)))))))"
  have "OD([p], ?F([p] @ [a,b,c,d]))"
    by (rule OD_FUN [of _ _ "{p}" _ \<alpha>], intro defn FUN_comp2 [OF g]) (use \<alpha> in simp_all)
  then show ?thesis using ab(3) cd(3) by simp
qed

theorem OD_closed1: assumes g: "FUN[\<lambda>e. G(hd(e))]" and x: "OD([p],x)" shows "OD([p], G(x))"
  by (rule OD_closed2 [of "\<lambda>x y. G(x)", OF g x x])

theorem OD_closed3:
  assumes g: "FUN[\<lambda>e. G(hd(e), hd(tl(e)), hd(tl(tl(e))))]" and x: "OD([p],x)" "OD([p],y)" "OD([p],z)"
  shows "OD([p], G(x,y,z))"
proof -
  have u: "OD([p], \<langle>y,z\<rangle>)" by (rule OD_closed2 [OF _ x(2,3)], intro defn)
  have "OD([p], G(x, fst(\<langle>y,z\<rangle>), snd(\<langle>y,z\<rangle>)))"
    by (rule OD_closed2 [of "\<lambda>x u. G(x, fst(u), snd(u))", OF _ x(1) u], intro defn FUN_comp3 [OF g])
  then show ?thesis by simp
qed

theorem OD_closed4:
  assumes g: "FUN[\<lambda>e. G(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))))]"
    and x: "OD([p],x)" "OD([p],y)" "OD([p],z)" "OD([p],w)"
  shows "OD([p], G(x,y,z,w))"
proof -
  have u: "OD([p], \<langle>z,w\<rangle>)" by (rule OD_closed2 [OF _ x(3,4)], intro defn)
  have "OD([p], G(x, y, fst(\<langle>z,w\<rangle>), snd(\<langle>z,w\<rangle>)))"
    by (rule OD_closed3 [of "\<lambda>x y u. G(x, y, fst(u), snd(u))", OF _ x(1,2) u], intro defn FUN_comp4 [OF g])
  then show ?thesis by simp
qed

text \<open>Changing the parameter\<close>

theorem OD_trans: assumes x: "OD([p],x)" and y: "OD([x],y)" shows "OD([p],y)"
proof -
  from OD_at_onto [OF y] obtain a b where ab: "Ord(a)" "Ord(b)" "y = OD_at([x],a,b)" by blast
  have "OD([p], OD_at([x],a,b))"
    by (rule OD_closed3 [of "\<lambda>x a b. OD_at([x],a,b)", OF _ x OD_ordinal [OF ab(1)] OD_ordinal [OF ab(2)]], intro defn)
  then show ?thesis using ab(3) by simp
qed

lemma OD_no_param: "OD([],y) \<longleftrightarrow> OD([0],y)"
proof
  assume "OD([],y)"
  from OD_at_onto [OF this] obtain a b where ab: "Ord(a)" "Ord(b)" "y = OD_at([],a,b)" by blast
  have "OD([0], OD_at([],a,b))"
    by (rule OD_closed2 [of "\<lambda>a b. OD_at([],a,b)", OF _ OD_ordinal [OF ab(1)] OD_ordinal [OF ab(2)]], intro defn)
  then show "OD([0],y)" using ab(3) by simp
next
  assume "OD([0],y)"
  from OD_at_onto [OF this] obtain a b where ab: "Ord(a)" "Ord(b)" "y = OD_at([0],a,b)" by blast
  from four_ordinals [OF ab(1,2) ab(1,2)] obtain \<alpha> where \<alpha>: "Ord(\<alpha>)" "a \<in> \<alpha>" "b \<in> \<alpha>" by blast
  have "OD([], (\<lambda>e. OD_at([0], hd(e), hd(tl(e))))([] @ [a,b]))"
    by (rule OD_FUN [of _ _ 0 _ \<alpha>], intro defn) (use \<alpha> in simp_all)
  then show "OD([],y)" using ab(3) by simp
qed

lemma OD_weaken: assumes y: "OD([],y)" shows "OD([p],y)"
proof -
  have "OD([p],0)" by (rule OD_0 [of _ "{p}"]) simp
  then show ?thesis using y [unfolded OD_no_param] by (rule OD_trans)
qed

text \<open>Two set parameters give the same class as one ordered pair.\<close>

lemma OD_two_params: "OD([p,x],y) \<longleftrightarrow> OD([\<langle>p,x\<rangle>],y)"
proof
  assume "OD([p,x],y)"
  from OD_at_onto [OF this] obtain a b where ab: "Ord(a)" "Ord(b)" "y = OD_at([p,x],a,b)" by blast
  have "OD([\<langle>p,x\<rangle>], (\<lambda>u a b. OD_at([fst(u),snd(u)],a,b))(\<langle>p,x\<rangle>, a, b))"
    by (rule OD_closed3 [OF _ OD_param OD_ordinal [OF ab(1)] OD_ordinal [OF ab(2)]], intro defn)
  then show "OD([\<langle>p,x\<rangle>],y)" using ab(3) by simp
next
  assume "OD([\<langle>p,x\<rangle>],y)"
  from OD_at_onto [OF this] obtain a b where ab: "Ord(a)" "Ord(b)" "y = OD_at([\<langle>p,x\<rangle>],a,b)" by blast
  from four_ordinals [OF ab(1,2) ab(1,2)] obtain \<alpha> where \<alpha>: "Ord(\<alpha>)" "a \<in> \<alpha>" "b \<in> \<alpha>" by blast
  have "OD([p,x], (\<lambda>e. OD_at([\<langle>hd(e),hd(tl(e))\<rangle>], hd(tl(tl(e))), hd(tl(tl(tl(e))))))([p,x] @ [a,b]))"
    by (rule OD_FUN [of _ _ "{p,x}" _ \<alpha>], intro defn) (use \<alpha> in simp_all)
  then show "OD([p,x],y)" using ab(3) by simp
qed

section \<open>Least codes\<close>

text \<open>The member of \<open>D\<close> with the least code, among the members of \<open>D\<close> that are in \<open>OD(ps)\<close>\<close>

definition OD_least :: "[i,i] \<Rightarrow> i"
  where "OD_least(ps,D) \<equiv>
    OD_at(ps, \<mu> \<theta>. \<exists>\<beta>. Ord(\<beta>) \<and> OD_at(ps,\<theta>,\<beta>) \<in> D,
      \<mu> \<beta>. OD_at(ps, \<mu> \<theta>. \<exists>\<beta>. Ord(\<beta>) \<and> OD_at(ps,\<theta>,\<beta>) \<in> D, \<beta>) \<in> D)"

lemma FUN_OD_least [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. OD_least(A(e), B(e))]"
  by (rule FUN_comp2 [of OD_least], unfold OD_least_def, intro defn)

theorem OD_least:
  assumes ps: "ps \<in> list(A)" and y: "y \<in> D" "OD(ps,y)"
  shows "OD_least(ps,D) \<in> D" "OD(ps, OD_least(ps,D))"
proof -
  let ?\<theta> = "\<mu> \<theta>. \<exists>\<beta>. Ord(\<beta>) \<and> OD_at(ps,\<theta>,\<beta>) \<in> D"
  from OD_at_onto [OF y(2)] obtain \<theta> \<beta> where \<theta>: "Ord(\<theta>)" and \<beta>: "Ord(\<beta>)" and e: "y = OD_at(ps,\<theta>,\<beta>)" by blast
  have "\<exists>\<beta>. Ord(\<beta>) \<and> OD_at(ps,\<theta>,\<beta>) \<in> D" using \<beta> e y(1) by blast
  then have "\<exists>\<beta>. Ord(\<beta>) \<and> OD_at(ps,?\<theta>,\<beta>) \<in> D" using \<theta> by (rule LeastI)
  then obtain \<beta>' where \<beta>': "Ord(\<beta>')" "OD_at(ps,?\<theta>,\<beta>') \<in> D" by blast
  show "OD_least(ps,D) \<in> D" unfolding OD_least_def using \<beta>'(2,1) by (rule LeastI)
  show "OD(ps, OD_least(ps,D))" unfolding OD_least_def using ps Ord_Least by (rule OD_at_OD)
qed

text \<open>Every set of members of \<open>OD(ps)\<close> is well-ordered by least codes, uniformly in \<open>ps\<close>.\<close>

definition OD_level :: "[i,i] \<Rightarrow> i"
  where "OD_level(ps,y) \<equiv> \<mu> \<theta>. \<exists>\<beta>. Ord(\<beta>) \<and> y = OD_at(ps,\<theta>,\<beta>)"

definition OD_index :: "[i,i] \<Rightarrow> i"
  where "OD_index(ps,y) \<equiv> \<mu> \<beta>. y = OD_at(ps, OD_level(ps,y), \<beta>)"

definition OD_bound :: "[i,i] \<Rightarrow> i"
  where "OD_bound(ps,Y) \<equiv> \<Union>y\<in>Y. succ(OD_level(ps,y)) \<union> succ(OD_index(ps,y))"

definition OD_order :: "[i,i] \<Rightarrow> i"
  where "OD_order(ps,Y) \<equiv> rvimage(Y, \<lambda>y\<in>Y. \<langle>OD_level(ps,y), OD_index(ps,y)\<rangle>,
    rmult(OD_bound(ps,Y), Memrel(OD_bound(ps,Y)), OD_bound(ps,Y), Memrel(OD_bound(ps,Y))))"

lemma FUN_OD_order [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. OD_order(A(e), B(e))]"
  by (rule FUN_comp2 [of OD_order], unfold OD_order_def OD_bound_def OD_index_def OD_level_def, intro defn)

lemma OD_level_index: assumes y: "OD(ps,y)" shows "y = OD_at(ps, OD_level(ps,y), OD_index(ps,y))"
proof -
  from OD_at_onto [OF y] obtain \<theta> \<beta> where \<theta>: "Ord(\<theta>)" and \<beta>: "Ord(\<beta>)" and e: "y = OD_at(ps,\<theta>,\<beta>)" by blast
  have "\<exists>\<beta>. Ord(\<beta>) \<and> y = OD_at(ps,\<theta>,\<beta>)" using \<beta> e by blast
  then have "\<exists>\<beta>. Ord(\<beta>) \<and> y = OD_at(ps,OD_level(ps,y),\<beta>)" unfolding OD_level_def using \<theta> by (rule LeastI)
  then obtain \<beta>' where \<beta>': "Ord(\<beta>')" "y = OD_at(ps,OD_level(ps,y),\<beta>')" by blast
  show ?thesis unfolding OD_index_def using \<beta>'(2,1) by (rule LeastI)
qed

theorem OD_order_wo:
  assumes Y: "\<forall>y\<in>Y. OD(ps,y)" shows "well_ord(Y, OD_order(ps,Y))"
proof -
  let ?B = "OD_bound(ps,Y)" and ?h = "\<lambda>y\<in>Y. \<langle>OD_level(ps,y), OD_index(ps,y)\<rangle>"
  have o: "Ord(OD_level(ps,y))" "Ord(OD_index(ps,y))" for y unfolding OD_level_def OD_index_def by (rule Ord_Least)+
  have B: "Ord(?B)" unfolding OD_bound_def using o by (intro Ord_UN) simp
  have "?h \<in> inj(Y, ?B \<times> ?B)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> Y \<rightarrow> ?B \<times> ?B" by (rule lam_type) (auto simp: OD_bound_def)
    fix x y assume x: "x \<in> Y" and y: "y \<in> Y" and "?h`x = ?h`y"
    then have e: "OD_level(ps,x) = OD_level(ps,y)" "OD_index(ps,x) = OD_index(ps,y)" by simp_all
    have "x = OD_at(ps, OD_level(ps,x), OD_index(ps,x))" using Y x by (intro OD_level_index) blast
    also have "\<dots> = OD_at(ps, OD_level(ps,y), OD_index(ps,y))" unfolding e ..
    also have "\<dots> = y" using Y y by (intro OD_level_index [symmetric]) blast
    finally show "x = y" .
  qed
  then show ?thesis unfolding OD_order_def
    using well_ord_rmult [OF well_ord_Memrel [OF B] well_ord_Memrel [OF B]] by (rule well_ord_rvimage)
qed

text \<open>If a set and a well-order of it are in \<open>OD(p)\<close>, then so are its members, by their positions.\<close>

theorem OD_members:
  assumes w: "well_ord(C,R)" and C: "OD([p],C)" "OD([p],R)" and z: "z \<in> C"
  shows "OD([p],z)"
proof -
  let ?\<beta> = "ordermap(C,R)`z"
  have b: "ordermap(C,R) \<in> bij(C, ordertype(C,R))" using w by (rule ordermap_bij)
  have "?\<beta> \<in> ordertype(C,R)" using bij_is_fun [OF b] z by (rule apply_type)
  then have "Ord(?\<beta>)" using Ord_ordertype [OF w] by (blast intro: Ord_in_Ord)
  then have "OD([p], (\<lambda>C R \<beta>. converse(ordermap(C,R))`\<beta>)(C, R, ?\<beta>))"
    by (intro OD_closed3 [OF _ C OD_ordinal], intro defn)
  then show ?thesis using left_inverse_bij [OF b z] by simp
qed

end
