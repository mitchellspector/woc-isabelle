theory Corollary_5_4
  imports Section_4
begin

text \<open>
  Corollary 5.4 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433): under WOC, some set-generic extension of HOD inside V has a
  family of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> that is unbounded in V.

  The extension is \<open>HOD\<^sub>q\<close>, by Vopenka's theorem in the form proved in the paper: for every set \<open>q\<close> there are a
  notion of forcing in HOD and a filter \<open>G \<in> V\<close> on it, generic over HOD, such that \<open>HOD[G] = HOD\<^sub>q\<close>. Here
  \<open>HOD[G]\<close> is the class of the values at \<open>G\<close> of the names in HOD. The forcing theorem is not needed. Every step is
  proved, and the theories imported do not include the axiom of choice.
\<close>

section \<open>Hereditarily ordinal definable sets\<close>

text \<open>\<open>eclose({x})\<close> is the transitive closure of \<open>{x}\<close>. \<open>HOD([],\<sqdot>)\<close> is HOD, and \<open>HOD([q],\<sqdot>)\<close> is \<open>HOD\<^sub>q\<close>.\<close>

definition HOD :: "[i,i] \<Rightarrow> o"
  where "HOD(ps,x) \<equiv> \<forall>y\<in>eclose({x}). OD(ps,y)"

lemma DEF_HOD [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. HOD(A(e), B(e))]"
  by (rule DEF_comp2 [of HOD], unfold HOD_def, intro defn)

lemma HOD_OD: "HOD(ps,x) \<Longrightarrow> OD(ps,x)"
  unfolding HOD_def by (rule bspec [OF _ arg_in_eclose_sing])

lemma HOD_mem: assumes x: "HOD(ps,x)" and y: "y \<in> x" shows "HOD(ps,y)"
  unfolding HOD_def
proof
  fix z assume "z \<in> eclose({y})"
  then have "z \<in> eclose({x})" using arg_into_eclose_sing [OF y] by (rule mem_eclose_sing_trans)
  then show "OD(ps,z)" using x unfolding HOD_def by blast
qed

lemma HOD_I: assumes x: "OD(ps,x)" and m: "\<And>y. y \<in> x \<Longrightarrow> HOD(ps,y)" shows "HOD(ps,x)"
  unfolding HOD_def
proof
  fix z assume "z \<in> eclose({x})"
  then have "OD(ps,z) \<and> (\<forall>y\<in>z. HOD(ps,y))"
  proof (induct rule: eclose_induct_down)
    fix y assume "y \<in> {x}" then show "OD(ps,y) \<and> (\<forall>y\<in>y. HOD(ps,y))" using x m by simp
  next
    fix y z assume "OD(ps,y) \<and> (\<forall>y\<in>y. HOD(ps,y))" "z \<in> y"
    then have "HOD(ps,z)" by blast
    then show "OD(ps,z) \<and> (\<forall>y\<in>z. HOD(ps,y))" using HOD_OD HOD_mem by blast
  qed
  then show "OD(ps,z)" ..
qed

lemma HOD_no_param: "HOD([],x) \<longleftrightarrow> HOD([0],x)"
  unfolding HOD_def OD_no_param ..

lemma HOD_weaken: "HOD([],x) \<Longrightarrow> HOD([p],x)"
  unfolding HOD_def using OD_weaken by blast

lemma HOD_ordinal: assumes "Ord(\<alpha>)" shows "HOD([p],\<alpha>)"
  using assms
proof (rule trans_induct [where P = "\<lambda>\<alpha>. HOD([p],\<alpha>)"])
  fix \<alpha> assume o: "Ord(\<alpha>)" and m: "\<And>\<beta>. \<beta> \<in> \<alpha> \<Longrightarrow> HOD([p],\<beta>)"
  show "HOD([p],\<alpha>)" using OD_ordinal [OF o] m by (rule HOD_I)
qed

lemma HOD_doubleton: assumes "HOD([p],a)" "HOD([p],b)" shows "HOD([p],{a,b})"
proof (rule HOD_I)
  show "OD([p],{a,b})" using assms by (intro OD_closed2 [of "\<lambda>a b. {a,b}"] HOD_OD) (intro defn)
qed (use assms in blast)

lemma HOD_Pair: "HOD([p],a) \<Longrightarrow> HOD([p],b) \<Longrightarrow> HOD([p],\<langle>a,b\<rangle>)"
  unfolding Pair_def by (intro HOD_doubleton)

text \<open>Closure of \<open>OD\<close> without set parameters\<close>

lemma OD0_closed1: "FUN[\<lambda>e. G(hd(e))] \<Longrightarrow> OD([],x) \<Longrightarrow> OD([],G(x))"
  unfolding OD_no_param by (rule OD_closed1)

lemma OD0_closed2: "FUN[\<lambda>e. G(hd(e), hd(tl(e)))] \<Longrightarrow> OD([],x) \<Longrightarrow> OD([],y) \<Longrightarrow> OD([],G(x,y))"
  unfolding OD_no_param by (rule OD_closed2)

lemma OD0_closed3:
  "FUN[\<lambda>e. G(hd(e), hd(tl(e)), hd(tl(tl(e))))] \<Longrightarrow> OD([],x) \<Longrightarrow> OD([],y) \<Longrightarrow> OD([],z) \<Longrightarrow> OD([],G(x,y,z))"
  unfolding OD_no_param by (rule OD_closed3)

lemma OD0_closed4:
  "FUN[\<lambda>e. G(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))))] \<Longrightarrow>
   OD([],x) \<Longrightarrow> OD([],y) \<Longrightarrow> OD([],z) \<Longrightarrow> OD([],w) \<Longrightarrow> OD([],G(x,y,z,w))"
  unfolding OD_no_param by (rule OD_closed4)

lemma OD0_ordinal: "Ord(\<alpha>) \<Longrightarrow> OD([],\<alpha>)"
  unfolding OD_no_param by (rule OD_ordinal)

section \<open>Forcing notions, generic filters, names and their values\<close>

text \<open>A forcing notion \<open>(P,leq,top)\<close>: \<open>leq\<close> is a reflexive and transitive relation on \<open>P\<close>, and \<open>top\<close> is a
  largest element. Stronger conditions are smaller.\<close>

definition forcing_notion :: "[i,i,i] \<Rightarrow> o"
  where "forcing_notion(P,leq,top) \<equiv> leq \<subseteq> P \<times> P \<and> top \<in> P \<and>
    (\<forall>p\<in>P. \<langle>p,p\<rangle> \<in> leq \<and> \<langle>p,top\<rangle> \<in> leq) \<and>
    (\<forall>p\<in>P. \<forall>r\<in>P. \<forall>s\<in>P. \<langle>p,r\<rangle> \<in> leq \<and> \<langle>r,s\<rangle> \<in> leq \<longrightarrow> \<langle>p,s\<rangle> \<in> leq)"

definition dense_in :: "[i,i,i] \<Rightarrow> o"
  where "dense_in(P,leq,D) \<equiv> D \<subseteq> P \<and> (\<forall>p\<in>P. \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> leq)"

definition filter_on :: "[i,i,i] \<Rightarrow> o"
  where "filter_on(P,leq,G) \<equiv> G \<subseteq> P \<and> G \<noteq> 0 \<and> (\<forall>p\<in>G. \<forall>r\<in>P. \<langle>p,r\<rangle> \<in> leq \<longrightarrow> r \<in> G) \<and>
    (\<forall>p\<in>G. \<forall>r\<in>G. \<exists>s\<in>G. \<langle>s,p\<rangle> \<in> leq \<and> \<langle>s,r\<rangle> \<in> leq)"

text \<open>\<open>G\<close> is a filter that meets every dense subset of \<open>P\<close> that is in HOD.\<close>

definition generic_over_HOD :: "[i,i,i] \<Rightarrow> o"
  where "generic_over_HOD(P,leq,G) \<equiv> filter_on(P,leq,G) \<and>
    (\<forall>D. HOD([],D) \<and> dense_in(P,leq,D) \<longrightarrow> D \<inter> G \<noteq> 0)"

text \<open>A \<open>P\<close>-name is a set of pairs \<open>\<langle>\<sigma>,p\<rangle>\<close> of a \<open>P\<close>-name \<open>\<sigma>\<close> and a condition \<open>p \<in> P\<close>. Equivalently, it is a member
  of some set \<open>N\<close> all of whose members are subsets of \<open>N \<times> P\<close>.\<close>

definition P_name :: "[i,i] \<Rightarrow> o"
  where "P_name(P,\<tau>) \<equiv> \<exists>N. \<tau> \<in> N \<and> (\<forall>\<rho>\<in>N. \<rho> \<subseteq> N \<times> P)"

text \<open>The value of a name: \<open>\<tau>\<^sup>G = {\<sigma>\<^sup>G : \<langle>\<sigma>,p\<rangle> \<in> \<tau>, p \<in> G}\<close>\<close>

definition val :: "[i,i] \<Rightarrow> i"
  where "val(G) \<equiv> Vrecursor(\<lambda>v \<tau>. {v`fst(z). z \<in> {z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> G}})"

lemma val_mem: "x \<in> val(G,\<tau>) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> p \<in> G \<and> x = val(G,\<sigma>))"
proof -
  have e: "val(G,\<tau>) = {(\<lambda>x\<in>Vset(rank(\<tau>)). val(G,x))`fst(z). z \<in> {z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> G}}"
    by (rule def_Vrecursor [OF val_def])
  have s: "(\<lambda>x\<in>Vset(rank(\<tau>)). val(G,x))`\<sigma> = val(G,\<sigma>)" if "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" for \<sigma> p
  proof -
    have "rank(\<sigma>) < rank(\<langle>\<sigma>,p\<rangle>)" by (rule rank_pair1)
    then have "rank(\<sigma>) < rank(\<tau>)" using rank_lt [OF that] by (rule lt_trans)
    then have "\<sigma> \<in> Vset(rank(\<tau>))" by (rule VsetI)
    then show ?thesis by simp
  qed
  show ?thesis
  proof
    assume "x \<in> val(G,\<tau>)"
    then obtain \<sigma> p where "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "p \<in> G" "x = (\<lambda>x\<in>Vset(rank(\<tau>)). val(G,x))`\<sigma>" by (subst (asm) e) auto
    then show "\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> p \<in> G \<and> x = val(G,\<sigma>)" using s by auto
  next
    assume "\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> p \<in> G \<and> x = val(G,\<sigma>)"
    then obtain \<sigma> p where 1: "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "p \<in> G" "x = val(G,\<sigma>)" by blast
    show "x \<in> val(G,\<tau>)" by (subst e, rule RepFun_eqI [of _ _ "\<langle>\<sigma>,p\<rangle>"]) (use 1 s [OF 1(1)] in auto)
  qed
qed

lemma FUN_val [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. val(A(e), B(e))]"
  by (rule FUN_comp2 [of val], unfold val_def, intro defn)

lemma P_name_mem: assumes "P_name(P,\<tau>)" "z \<in> \<tau>" shows "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)"
proof -
  from assms(1) obtain N where N: "\<tau> \<in> N" "\<forall>\<rho>\<in>N. \<rho> \<subseteq> N \<times> P" unfolding P_name_def by blast
  then have "z \<in> N \<times> P" using assms(2) by blast
  then obtain \<sigma> p where "z = \<langle>\<sigma>,p\<rangle>" "\<sigma> \<in> N" "p \<in> P" by blast
  then show ?thesis using N(2) unfolding P_name_def by blast
qed

lemma P_name_I: assumes h: "\<And>z. z \<in> \<tau> \<Longrightarrow> \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)" shows "P_name(P,\<tau>)"
proof -
  let ?V = "Vset(rank(\<tau>))"
  let ?N = "{\<rho>\<in>?V. P_name(P,\<rho>)}"
  have key: "z \<in> ?N \<times> P" if le: "rank(\<rho>) \<le> rank(\<tau>)" and z: "z \<in> \<rho>" and e: "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)" for \<rho> z
  proof -
    from e obtain \<sigma> p where 1: "z = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "P_name(P,\<sigma>)" by blast
    have "rank(\<sigma>) < rank(z)" unfolding 1(1) by (rule rank_pair1)
    then have "rank(\<sigma>) < rank(\<rho>)" using rank_lt [OF z] by (rule lt_trans)
    then have "rank(\<sigma>) < rank(\<tau>)" using le by (rule lt_trans2)
    then have "\<sigma> \<in> ?V" by (rule VsetI)
    then show "z \<in> ?N \<times> P" using 1 by simp
  qed
  have "\<tau> \<subseteq> ?N \<times> P"
  proof
    fix z assume z: "z \<in> \<tau>"
    show "z \<in> ?N \<times> P" using le_refl [OF Ord_rank] z h [OF z] by (rule key)
  qed
  moreover have "\<rho> \<subseteq> ?N \<times> P" if \<rho>: "\<rho> \<in> ?N" for \<rho>
  proof
    fix z assume z: "z \<in> \<rho>"
    have "\<rho> \<in> ?V" and n: "P_name(P,\<rho>)" using CollectD1 [OF \<rho>] CollectD2 [OF \<rho>] .
    from this(1) have "rank(\<rho>) < rank(\<tau>)" by simp
    then have "rank(\<rho>) \<le> rank(\<tau>)" by (rule leI)
    then show "z \<in> ?N \<times> P" using z P_name_mem [OF n z] by (rule key)
  qed
  ultimately have "\<forall>\<rho>\<in>cons(\<tau>,?N). \<rho> \<subseteq> cons(\<tau>,?N) \<times> P" by blast
  then show ?thesis unfolding P_name_def by blast
qed

lemma DEF_P_name [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. P_name(A(e), B(e))]"
  by (rule DEF_comp2 [of P_name], unfold P_name_def, intro defn)

text \<open>Induction on names\<close>

lemma name_induct:
  assumes step: "\<And>\<tau>. (\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> Q(\<sigma>)) \<Longrightarrow> Q(\<tau>)" shows "Q(\<tau>)"
proof -
  have "\<forall>\<tau>. rank(\<tau>) = \<alpha> \<longrightarrow> Q(\<tau>)" if "Ord(\<alpha>)" for \<alpha>
    using that
  proof (rule trans_induct [where P = "\<lambda>\<alpha>. \<forall>\<tau>. rank(\<tau>) = \<alpha> \<longrightarrow> Q(\<tau>)"], intro allI impI)
    fix \<alpha> \<tau> assume IH: "\<And>\<beta>. \<beta> \<in> \<alpha> \<Longrightarrow> \<forall>\<tau>. rank(\<tau>) = \<beta> \<longrightarrow> Q(\<tau>)" and e: "rank(\<tau>) = \<alpha>"
    show "Q(\<tau>)"
    proof (rule step)
      fix \<sigma> p assume "\<langle>\<sigma>,p\<rangle> \<in> \<tau>"
      then have "rank(\<sigma>) < rank(\<tau>)" by (intro lt_trans [OF rank_pair1 rank_lt])
      then have "rank(\<sigma>) \<in> \<alpha>" unfolding e by (rule ltD)
      from IH [OF this] show "Q(\<sigma>)" by blast
    qed
  qed
  from this [OF Ord_rank] show ?thesis by blast
qed

lemma HOD_name_mem: assumes "HOD(ps,\<tau>)" "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" shows "HOD(ps,\<sigma>)"
proof -
  have "HOD(ps,\<langle>\<sigma>,p\<rangle>)" using assms by (rule HOD_mem)
  then have "HOD(ps,{\<sigma>,\<sigma>})" by (rule HOD_mem) (simp add: Pair_def)
  then show ?thesis by (rule HOD_mem) simp
qed

section \<open>The forcing\<close>

text \<open>
  Let \<open>X\<close> be an ordinal definable set. \<open>OD_sets(X)\<close> is the set of its nonempty ordinal definable subsets,
  enumerated by least codes as \<open>\<langle>A_\<xi> : \<xi> < Conds(X)\<rangle>\<close>. Here \<open>A_\<xi>\<close> is \<open>set_at(X,\<xi>)\<close>, and \<open>number(X,A)\<close> is the \<open>\<xi>\<close> with
  \<open>A_\<xi> = A\<close>. The conditions are the ordinals \<open>\<xi> < Conds(X)\<close>, with \<open>\<xi> \<le> \<eta>\<close> if \<open>A_\<xi> \<subseteq> A_\<eta>\<close>. Each \<open>x \<in> X\<close>
  gives the filter of all \<open>\<xi>\<close> with \<open>x \<in> A_\<xi>\<close>.
\<close>

definition OD_sets :: "i \<Rightarrow> i"
  where "OD_sets(X) \<equiv> {A \<in> Pow(X). A \<noteq> 0 \<and> OD([],A)}"

definition Conds :: "i \<Rightarrow> i"
  where "Conds(X) \<equiv> ordertype(OD_sets(X), OD_order([], OD_sets(X)))"

definition number :: "[i,i] \<Rightarrow> i"
  where "number(X,A) \<equiv> ordermap(OD_sets(X), OD_order([], OD_sets(X)))`A"

definition set_at :: "[i,i] \<Rightarrow> i"
  where "set_at(X,\<xi>) \<equiv> converse(ordermap(OD_sets(X), OD_order([], OD_sets(X))))`\<xi>"

definition Order_of :: "i \<Rightarrow> i"
  where "Order_of(X) \<equiv> {z \<in> Conds(X) \<times> Conds(X). set_at(X,fst(z)) \<subseteq> set_at(X,snd(z))}"

definition Filter_at :: "[i,i] \<Rightarrow> i"
  where "Filter_at(X,x) \<equiv> {\<xi> \<in> Conds(X). x \<in> set_at(X,\<xi>)}"

lemma FUN_OD_sets [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. OD_sets(A(e))]"
  by (rule FUN_comp1 [of OD_sets], unfold OD_sets_def, intro defn)

lemma FUN_Conds [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Conds(A(e))]"
  by (rule FUN_comp1 [of Conds], unfold Conds_def, intro defn)

lemma FUN_number [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. number(A(e), B(e))]"
  by (rule FUN_comp2 [of number], unfold number_def, intro defn)

lemma FUN_set_at [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. set_at(A(e), B(e))]"
  by (rule FUN_comp2 [of set_at], unfold set_at_def, intro defn)

lemma FUN_Order_of [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Order_of(A(e))]"
  by (rule FUN_comp1 [of Order_of], unfold Order_of_def, intro defn)

lemma FUN_Filter_at [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. Filter_at(A(e), B(e))]"
  by (rule FUN_comp2 [of Filter_at], unfold Filter_at_def, intro defn)

lemma sets_wo: "well_ord(OD_sets(X), OD_order([], OD_sets(X)))"
  by (rule OD_order_wo) (simp add: OD_sets_def)

lemma sets_bij: "ordermap(OD_sets(X), OD_order([], OD_sets(X))) \<in> bij(OD_sets(X), Conds(X))"
  unfolding Conds_def using sets_wo by (rule ordermap_bij)

lemma Ord_Conds: "Ord(Conds(X))"
  unfolding Conds_def using sets_wo by (rule Ord_ordertype)

lemma number_type: "A \<in> OD_sets(X) \<Longrightarrow> number(X,A) \<in> Conds(X)"
  unfolding number_def by (rule apply_type [OF bij_is_fun [OF sets_bij]])

lemma set_at_number: "A \<in> OD_sets(X) \<Longrightarrow> set_at(X,number(X,A)) = A"
  unfolding number_def set_at_def by (rule left_inverse_bij [OF sets_bij])

lemma set_at_type: "\<xi> \<in> Conds(X) \<Longrightarrow> set_at(X,\<xi>) \<in> OD_sets(X)"
  unfolding set_at_def by (rule apply_type [OF bij_is_fun [OF bij_converse_bij [OF sets_bij]]])

lemma number_in_filter: "A \<in> OD_sets(X) \<Longrightarrow> number(X,A) \<in> Filter_at(X,x) \<longleftrightarrow> x \<in> A"
  unfolding Filter_at_def by (simp add: number_type set_at_number)

lemma number_order:
  "A \<in> OD_sets(X) \<Longrightarrow> \<xi> \<in> Conds(X) \<Longrightarrow> \<langle>number(X,A),\<xi>\<rangle> \<in> Order_of(X) \<longleftrightarrow> A \<subseteq> set_at(X,\<xi>)"
  "A \<in> OD_sets(X) \<Longrightarrow> \<xi> \<in> Conds(X) \<Longrightarrow> \<langle>\<xi>,number(X,A)\<rangle> \<in> Order_of(X) \<longleftrightarrow> set_at(X,\<xi>) \<subseteq> A"
  unfolding Order_of_def by (simp_all add: number_type set_at_number)

section \<open>Vopenka's theorem: \<open>HOD[G] = HOD\<^sub>q\<close>\<close>

locale vopenka =
  fixes X q :: i
  assumes X: "OD([],X)" and q: "q \<in> X"
begin

abbreviation G :: i where "G \<equiv> Filter_at(X,q)"

lemma X_in: "X \<in> OD_sets(X)"
  using X q by (auto simp: OD_sets_def)

lemma HOD_Conds: "HOD([],Conds(X))"
  unfolding HOD_no_param using Ord_Conds by (rule HOD_ordinal)

lemma HOD_Order: "HOD([],Order_of(X))"
proof (rule HOD_I)
  show "OD([],Order_of(X))" by (rule OD0_closed1 [OF _ X], intro defn)
  fix z assume "z \<in> Order_of(X)"
  then obtain \<xi> \<eta> where z: "z = \<langle>\<xi>,\<eta>\<rangle>" "\<xi> \<in> Conds(X)" "\<eta> \<in> Conds(X)" unfolding Order_of_def by blast
  then have "Ord(\<xi>)" "Ord(\<eta>)" using Ord_in_Ord [OF Ord_Conds] by blast+
  then show "HOD([],z)" unfolding z(1) HOD_no_param by (intro HOD_Pair HOD_ordinal)
qed

lemma forcing: "forcing_notion(Conds(X), Order_of(X), number(X,X))"
  unfolding forcing_notion_def
proof (intro conjI ballI impI)
  show "Order_of(X) \<subseteq> Conds(X) \<times> Conds(X)" unfolding Order_of_def by blast
  show "number(X,X) \<in> Conds(X)" using X_in by (rule number_type)
  fix p assume p: "p \<in> Conds(X)"
  show "\<langle>p,p\<rangle> \<in> Order_of(X)" unfolding Order_of_def using p by simp
  have "set_at(X,p) \<subseteq> X" using set_at_type [OF p] by (simp add: OD_sets_def)
  then show "\<langle>p,number(X,X)\<rangle> \<in> Order_of(X)" using number_order(2) [OF X_in p] by simp
  fix r s assume "r \<in> Conds(X)" "s \<in> Conds(X)" "\<langle>p,r\<rangle> \<in> Order_of(X) \<and> \<langle>r,s\<rangle> \<in> Order_of(X)"
  then show "\<langle>p,s\<rangle> \<in> Order_of(X)" unfolding Order_of_def using p by simp blast
qed

lemma filter: "filter_on(Conds(X), Order_of(X), G)"
  unfolding filter_on_def
proof (intro conjI ballI impI)
  show "G \<subseteq> Conds(X)" unfolding Filter_at_def by blast
  have "number(X,X) \<in> G" using number_in_filter [OF X_in] q by simp
  then show "G \<noteq> 0" by blast
  fix p assume p: "p \<in> G"
  show "r \<in> G" if "r \<in> Conds(X)" "\<langle>p,r\<rangle> \<in> Order_of(X)" for r
    using that p unfolding Filter_at_def Order_of_def by simp blast
  fix r assume r: "r \<in> G"
  have pr: "p \<in> Conds(X)" "q \<in> set_at(X,p)" "r \<in> Conds(X)" "q \<in> set_at(X,r)"
    using p r unfolding Filter_at_def by simp_all
  let ?A = "set_at(X,p) \<inter> set_at(X,r)"
  have S: "set_at(X,p) \<subseteq> X" "OD([],set_at(X,p))" "OD([],set_at(X,r))"
    using set_at_type [OF pr(1)] set_at_type [OF pr(3)] by (simp_all add: OD_sets_def)
  have "OD([],?A)" by (rule OD0_closed2 [OF _ S(2,3)], intro defn)
  then have A: "?A \<in> OD_sets(X)" using S(1) pr(2,4) by (auto simp: OD_sets_def)
  show "\<exists>s\<in>G. \<langle>s,p\<rangle> \<in> Order_of(X) \<and> \<langle>s,r\<rangle> \<in> Order_of(X)"
  proof (rule bexI [of _ "number(X,?A)"])
    show "number(X,?A) \<in> G" using number_in_filter [OF A] pr by simp
    show "\<langle>number(X,?A),p\<rangle> \<in> Order_of(X) \<and> \<langle>number(X,?A),r\<rangle> \<in> Order_of(X)"
      using number_order(1) [OF A pr(1)] number_order(1) [OF A pr(3)] by blast
  qed
qed

lemma generic: "generic_over_HOD(Conds(X), Order_of(X), G)"
  unfolding generic_over_HOD_def
proof (intro conjI allI impI)
  show "filter_on(Conds(X), Order_of(X), G)" by (rule filter)
  fix D assume "HOD([],D) \<and> dense_in(Conds(X), Order_of(X), D)"
  then have D: "OD([],D)" and sub: "D \<subseteq> Conds(X)" and dense: "\<forall>p\<in>Conds(X). \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> Order_of(X)"
    unfolding dense_in_def using HOD_OD by blast+
  show "D \<inter> G \<noteq> 0"
  proof
    assume none: "D \<inter> G = 0"
    let ?B = "{x\<in>X. \<not> (\<exists>\<xi>\<in>D. x \<in> set_at(X,\<xi>))}"
    have "OD([],?B)" by (rule OD0_closed2 [of "\<lambda>X D. {x\<in>X. \<not> (\<exists>\<xi>\<in>D. x \<in> set_at(X,\<xi>))}", OF _ X D], intro defn)
    moreover have "q \<in> ?B" using none sub q unfolding Filter_at_def by blast
    ultimately have B: "?B \<in> OD_sets(X)" unfolding OD_sets_def by blast
    from dense number_type [OF B] obtain d where d: "d \<in> D" "\<langle>d,number(X,?B)\<rangle> \<in> Order_of(X)" by blast
    have dC: "d \<in> Conds(X)" using d(1) sub by blast
    have "set_at(X,d) \<subseteq> ?B" using number_order(2) [OF B dC] d(2) by blast
    moreover have "set_at(X,d) \<noteq> 0" using set_at_type [OF dC] by (simp add: OD_sets_def)
    ultimately show False using d(1) by blast
  qed
qed

lemma OD_G: "OD([q],G)"
  by (rule OD_closed2 [OF _ OD_weaken [OF X] OD_param], intro defn)

lemma values_in_HODq: "HOD([],\<tau>) \<longrightarrow> HOD([q],val(G,\<tau>))"
proof (rule name_induct [of "\<lambda>\<tau>. HOD([],\<tau>) \<longrightarrow> HOD([q],val(G,\<tau>))"], rule impI)
  fix \<tau> assume IH: "\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> HOD([],\<sigma>) \<longrightarrow> HOD([q],val(G,\<sigma>))" and \<tau>: "HOD([],\<tau>)"
  show "HOD([q],val(G,\<tau>))"
  proof (rule HOD_I)
    show "OD([q],val(G,\<tau>))" by (rule OD_closed2 [OF _ OD_G OD_weaken [OF HOD_OD [OF \<tau>]]], intro defn)
    fix x assume "x \<in> val(G,\<tau>)"
    then obtain \<sigma> p where s: "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "x = val(G,\<sigma>)" unfolding val_mem by blast
    show "HOD([q],x)" unfolding s(2) using IH [OF s(1)] HOD_name_mem [OF \<tau> s(1)] by (rule mp)
  qed
qed

text \<open>
  Conversely let \<open>a\<close> be in \<open>HOD\<^sub>q\<close> and suppose that each member of \<open>a\<close> has a name in HOD. Let \<open>N\<close> be the set of
  the names in HOD of rank less than \<open>\<eta>\<close>, for some \<open>\<eta>\<close> large enough. A definition of \<open>a\<close> from \<open>q\<close> and ordinals
  defines a set from every other \<open>x \<in> X\<close> as well, and it can be asked whether the value of \<open>\<sigma> \<in> N\<close> at the
  filter given by \<open>x\<close> is in that set. The set \<open>T(\<sigma>)\<close> of the \<open>x\<close> for which this holds is ordinal definable.
  Then \<open>a\<close> has the name \<open>{\<langle>\<sigma>, number(T(\<sigma>))\<rangle> : \<sigma> \<in> N, T(\<sigma>) \<noteq> 0}\<close>.
\<close>

lemma HODq_has_name:
  assumes a: "HOD([q],a)"
    and IH: "\<forall>b\<in>a. \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> b = val(G,\<tau>)"
  shows "\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>)"
proof -
  let ?ok = "\<lambda>i b. \<exists>\<tau>\<in>Vset(i). HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> b = val(G,\<tau>)"
  let ?\<eta> = "\<Union>b\<in>a. \<mu> i. ?ok(i,b)"
  have \<eta>: "Ord(?\<eta>)" by (intro Ord_UN Ord_Least)
  have big: "?ok(?\<eta>,b)" if b: "b \<in> a" for b
  proof -
    from IH b obtain \<tau> where \<tau>: "HOD([],\<tau>)" "P_name(Conds(X),\<tau>)" "b = val(G,\<tau>)" by blast
    have "\<tau> \<in> Vset(succ(rank(\<tau>)))" by (rule VsetI) simp
    then have "?ok(succ(rank(\<tau>)),b)" using \<tau> by blast
    then have "?ok(\<mu> i. ?ok(i,b), b)" by (rule LeastI [where P = "\<lambda>i. ?ok(i,b)"]) simp
    moreover have "Vset(\<mu> i. ?ok(i,b)) \<subseteq> Vset(?\<eta>)" using subset_refl UN_upper [OF b] by (rule Vfrom_mono)
    ultimately show ?thesis by blast
  qed
  define N where "N \<equiv> {\<tau>\<in>Vset(?\<eta>). HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>)}"
  have N: "OD([],N)" unfolding N_def by (rule OD0_closed2 [OF _ X OD0_ordinal [OF \<eta>]], intro defn)
  from OD_at_onto [OF HOD_OD [OF a]] obtain \<alpha> \<beta> where \<alpha>\<beta>: "Ord(\<alpha>)" "Ord(\<beta>)" "a = OD_at([q],\<alpha>,\<beta>)" by blast
  define T where "T \<equiv> \<lambda>\<sigma>. {x\<in>X. val(Filter_at(X,x),\<sigma>) \<in> OD_at([x],\<alpha>,\<beta>)}"
  have T: "T(\<sigma>) \<in> OD_sets(X)" if s: "\<sigma> \<in> N" and ne: "T(\<sigma>) \<noteq> 0" for \<sigma>
  proof -
    have "OD([],\<sigma>)" using s unfolding N_def by (blast intro: HOD_OD)
    then have "OD([],T(\<sigma>))" unfolding T_def
      by (rule OD0_closed4 [OF _ X _ OD0_ordinal [OF \<alpha>\<beta>(1)] OD0_ordinal [OF \<alpha>\<beta>(2)], rotated], intro defn)
    moreover have "T(\<sigma>) \<subseteq> X" unfolding T_def by blast
    ultimately show ?thesis using ne by (simp add: OD_sets_def)
  qed
  have qT: "q \<in> T(\<sigma>) \<longleftrightarrow> val(G,\<sigma>) \<in> a" for \<sigma> unfolding T_def \<alpha>\<beta>(3) using q by simp
  let ?\<tau> = "{\<langle>\<sigma>, number(X,T(\<sigma>))\<rangle>. \<sigma> \<in> {\<sigma>\<in>N. T(\<sigma>) \<noteq> 0}}"
  have nr: "number(X,T(\<sigma>)) \<in> Conds(X)" if "\<sigma> \<in> {\<sigma>\<in>N. T(\<sigma>) \<noteq> 0}" for \<sigma>
    using that by (intro number_type T) blast+
  have "HOD([],?\<tau>)"
  proof (rule HOD_I)
    show "OD([],?\<tau>)" unfolding T_def
      by (rule OD0_closed4 [OF _ X N OD0_ordinal [OF \<alpha>\<beta>(1)] OD0_ordinal [OF \<alpha>\<beta>(2)]], intro defn)
    fix z assume "z \<in> ?\<tau>"
    then obtain \<sigma> where s: "\<sigma> \<in> {\<sigma>\<in>N. T(\<sigma>) \<noteq> 0}" "z = \<langle>\<sigma>, number(X,T(\<sigma>))\<rangle>" by blast
    have "HOD([0],\<sigma>)" using s(1) unfolding N_def by (simp add: HOD_no_param)
    moreover have "HOD([0],number(X,T(\<sigma>)))" using nr [OF s(1)] Ord_in_Ord [OF Ord_Conds] by (intro HOD_ordinal) blast
    ultimately show "HOD([],z)" unfolding s(2) HOD_no_param by (rule HOD_Pair)
  qed
  moreover have "P_name(Conds(X),?\<tau>)"
  proof (rule P_name_I)
    fix z assume "z \<in> ?\<tau>"
    then obtain \<sigma> where s: "\<sigma> \<in> {\<sigma>\<in>N. T(\<sigma>) \<noteq> 0}" "z = \<langle>\<sigma>, number(X,T(\<sigma>))\<rangle>" by blast
    have "P_name(Conds(X),\<sigma>)" using s(1) unfolding N_def by simp
    then show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> Conds(X) \<and> P_name(Conds(X),\<sigma>)" using s(2) nr [OF s(1)] by blast
  qed
  moreover have "a = val(G,?\<tau>)"
  proof (intro equalityI subsetI)
    fix b assume b: "b \<in> a"
    from big [OF b] obtain \<sigma> where s: "\<sigma> \<in> N" "b = val(G,\<sigma>)" unfolding N_def by blast
    have qs: "q \<in> T(\<sigma>)" using b unfolding qT s(2) .
    then have ne: "T(\<sigma>) \<noteq> 0" by blast
    have "number(X,T(\<sigma>)) \<in> G" using number_in_filter [OF T [OF s(1) ne]] qs by blast
    moreover have "\<langle>\<sigma>, number(X,T(\<sigma>))\<rangle> \<in> ?\<tau>" using s(1) ne by blast
    ultimately show "b \<in> val(G,?\<tau>)" unfolding val_mem using s(2) by blast
  next
    fix b assume "b \<in> val(G,?\<tau>)"
    then obtain \<sigma> p where s: "\<langle>\<sigma>,p\<rangle> \<in> ?\<tau>" "p \<in> G" "b = val(G,\<sigma>)" unfolding val_mem by blast
    then have t: "\<sigma> \<in> N" "T(\<sigma>) \<noteq> 0" "p = number(X,T(\<sigma>))" by blast+
    have "q \<in> T(\<sigma>)" using number_in_filter [OF T [OF t(1,2)]] s(2) unfolding t(3) by blast
    then show "b \<in> a" unfolding qT s(3) .
  qed
  ultimately show ?thesis by blast
qed

theorem HODq_is_extension:
  "HOD([q],a) \<longleftrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>))"
proof
  have "HOD([q],a) \<longrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>))"
  proof (rule eps_induct [of "\<lambda>a. HOD([q],a) \<longrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>))"], rule impI)
    fix a assume IH: "\<forall>b\<in>a. HOD([q],b) \<longrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> b = val(G,\<tau>))"
      and a: "HOD([q],a)"
    have "\<forall>b\<in>a. \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> b = val(G,\<tau>)" using IH HOD_mem [OF a] by blast
    with a show "\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>)" by (rule HODq_has_name)
  qed
  then show "HOD([q],a) \<Longrightarrow> \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>)" by (rule mp)
next
  assume "\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(Conds(X),\<tau>) \<and> a = val(G,\<tau>)"
  then obtain \<tau> where "HOD([],\<tau>)" "a = val(G,\<tau>)" by blast
  then show "HOD([q],a)" using values_in_HODq by simp
qed

end

text \<open>For every set \<open>q\<close>, the class \<open>HOD\<^sub>q\<close> is an extension of HOD by a filter that is generic over HOD.\<close>

theorem Vopenka:
  "\<exists>P leq top G. HOD([],P) \<and> HOD([],leq) \<and> forcing_notion(P,leq,top) \<and> generic_over_HOD(P,leq,G) \<and>
     (\<forall>a. HOD([q],a) \<longleftrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> a = val(G,\<tau>)))"
proof -
  let ?X = "Vset(succ(rank(q)))"
  interpret vopenka ?X q
  proof
    show "OD([],?X)" by (rule OD0_closed1 [OF _ OD0_ordinal [OF Ord_rank]], intro defn)
    show "q \<in> ?X" by (rule VsetI) simp
  qed
  show ?thesis using HOD_Conds HOD_Order forcing generic HODq_is_extension by blast
qed

section \<open>Corollary 5.4\<close>

theorem Corollary_5_4:
  assumes woc: "WOC"
  shows "\<exists>P leq top G. HOD([],P) \<and> HOD([],leq) \<and> forcing_notion(P,leq,top) \<and> generic_over_HOD(P,leq,G) \<and>
     unbounded_family({f \<in> \<omega> \<rightarrow> \<omega>. \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> f = val(G,\<tau>)})"
proof -
  from First_proof_of_Theorem_A [OF woc] obtain q where q: "unbounded_family(OD_reals([q]))" by blast
  from Vopenka [of q] obtain P leq top G where V: "HOD([],P)" "HOD([],leq)" "forcing_notion(P,leq,top)"
      "generic_over_HOD(P,leq,G)" and ext: "\<forall>a. HOD([q],a) \<longleftrightarrow> (\<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> a = val(G,\<tau>))"
    by blast
  have reals: "HOD([q],f) \<longleftrightarrow> OD([q],f)" if f: "f \<in> \<omega> \<rightarrow> \<omega>" for f
  proof
    assume "HOD([q],f)" then show "OD([q],f)" by (rule HOD_OD)
  next
    assume "OD([q],f)"
    then show "HOD([q],f)"
    proof (rule HOD_I)
      fix z assume "z \<in> f"
      then have "z \<in> \<omega> \<times> \<omega>" using fun_is_rel [OF f] by blast
      then obtain n m where "z = \<langle>n,m\<rangle>" "n \<in> \<omega>" "m \<in> \<omega>" by blast
      then show "HOD([q],z)" by (simp add: HOD_Pair HOD_ordinal nat_into_Ord)
    qed
  qed
  have "OD_reals([q]) = {f \<in> \<omega> \<rightarrow> \<omega>. \<exists>\<tau>. HOD([],\<tau>) \<and> P_name(P,\<tau>) \<and> f = val(G,\<tau>)}"
    unfolding OD_reals_def using ext reals by (intro Collect_cong refl) blast
  with q V show ?thesis by auto
qed

end
