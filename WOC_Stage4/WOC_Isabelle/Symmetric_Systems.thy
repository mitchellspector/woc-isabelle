theory Symmetric_Systems
  imports HOD_in_V Corollary_5_4
begin

text \<open>
  Symmetric systems, names and the forcing relation.

  This theory defines symmetric systems, hereditarily symmetric names and symmetric extensions, and the forcing relation
  for equality and membership. It shows that all these sets are in every inner model that contains the parameters.
\<close>

section \<open>Definitions\<close>

text \<open>An automorphism of the forcing notion \<open>(P,leq,top)\<close>\<close>

definition automorphism :: "[i,i,i,i] \<Rightarrow> o"
  where "automorphism(P,leq,top,a) \<equiv> a \<in> bij(P,P) \<and> a`top = top \<and>
    (\<forall>p\<in>P. \<forall>q\<in>P. \<langle>p,q\<rangle> \<in> leq \<longleftrightarrow> \<langle>a`p,a`q\<rangle> \<in> leq)"

definition automorphism_group :: "[i,i,i,i] \<Rightarrow> o"
  where "automorphism_group(P,leq,top,Gr) \<equiv> (\<forall>a\<in>Gr. automorphism(P,leq,top,a)) \<and> id(P) \<in> Gr \<and>
    (\<forall>a\<in>Gr. \<forall>b\<in>Gr. a O b \<in> Gr) \<and> (\<forall>a\<in>Gr. converse(a) \<in> Gr)"

text \<open>A normal filter of subgroups of \<open>Gr\<close>, in the sense of the class \<open>M\<close>\<close>

definition normal_filter_in :: "[i \<Rightarrow> o,i,i,i,i,i] \<Rightarrow> o"
  where "normal_filter_in(M,P,leq,top,Gr,Fl) \<equiv> Gr \<in> Fl \<and>
    (\<forall>K\<in>Fl. K \<subseteq> Gr \<and> automorphism_group(P,leq,top,K)) \<and>
    (\<forall>K\<in>Fl. \<forall>L. M(L) \<and> K \<subseteq> L \<and> L \<subseteq> Gr \<and> automorphism_group(P,leq,top,L) \<longrightarrow> L \<in> Fl) \<and>
    (\<forall>K\<in>Fl. \<forall>L\<in>Fl. K \<inter> L \<in> Fl) \<and>
    (\<forall>K\<in>Fl. \<forall>a\<in>Gr. {a O (k O converse(a)). k \<in> K} \<in> Fl)"

definition symmetric_system_in :: "[i \<Rightarrow> o,i,i,i,i,i] \<Rightarrow> o"
  where "symmetric_system_in(M,P,leq,top,Gr,Fl) \<equiv> M(P) \<and> M(leq) \<and> M(Gr) \<and> M(Fl) \<and> forcing_notion(P,leq,top) \<and>
    automorphism_group(P,leq,top,Gr) \<and> normal_filter_in(M,P,leq,top,Gr,Fl)"

text \<open>The action of an automorphism on names: \<open>a(\<tau>) = {\<langle>a(\<sigma>),a(p)\<rangle> : \<langle>\<sigma>,p\<rangle> \<in> \<tau>}\<close>\<close>

definition act :: "[i,i] \<Rightarrow> i"
  where "act(a) \<equiv> Vrecursor(\<lambda>f \<tau>. {\<langle>f`fst(z), a`snd(z)\<rangle>. z \<in> \<tau>})"

definition stabilizer :: "[i,i] \<Rightarrow> i"
  where "stabilizer(Gr,\<tau>) \<equiv> {a\<in>Gr. act(a,\<tau>) = \<tau>}"

text \<open>A name is hereditarily symmetric if the stabilizers of the name and of all its iterated subnames are in the filter.
  Equivalently, it is a member of some set \<open>T\<close> of names with this property such that every subname of a member of \<open>T\<close> is in \<open>T\<close>.\<close>

definition HS_name :: "[i,i,i,i] \<Rightarrow> o"
  where "HS_name(P,Gr,Fl,\<tau>) \<equiv> \<exists>T. \<tau> \<in> T \<and> (\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl)"

definition generic_over :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> o"
  where "generic_over(M,P,leq,G) \<equiv> filter_on(P,leq,G) \<and> (\<forall>D. M(D) \<and> dense_in(P,leq,D) \<longrightarrow> D \<inter> G \<noteq> 0)"

text \<open>\<open>M[G]\<close> and the symmetric extension\<close>

definition Extension :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> o"
  where "Extension(M,P,G,x) \<equiv> \<exists>\<tau>. M(\<tau>) \<and> P_name(P,\<tau>) \<and> x = val(G,\<tau>)"

definition Symmetric_extension :: "[i \<Rightarrow> o,i,i,i,i,i] \<Rightarrow> o"
  where "Symmetric_extension(M,P,Gr,Fl,G,x) \<equiv> \<exists>\<tau>. M(\<tau>) \<and> HS_name(P,Gr,Fl,\<tau>) \<and> x = val(G,\<tau>)"

section \<open>The action on names\<close>

lemma fst_rank: assumes "z \<in> \<tau>" shows "rank(fst(z)) < rank(\<tau>)"
proof (cases "\<exists>x y. z = \<langle>x,y\<rangle>")
  case True
  then have "rank(fst(z)) < rank(z)" using rank_pair1 by auto
  then show ?thesis using rank_lt [OF assms] by (rule lt_trans)
next
  case False
  then have "fst(z) = 0" using pair_or_not [of z] by blast
  then have "rank(fst(z)) \<le> rank(z)" using Ord_0_le [OF Ord_rank] by simp
  then show ?thesis using rank_lt [OF assms] by (rule lt_trans1)
qed

lemma act_eq: "act(a,\<tau>) = {\<langle>act(a,fst(z)), a`snd(z)\<rangle>. z \<in> \<tau>}"
proof -
  have "act(a,\<tau>) = {\<langle>(\<lambda>x\<in>Vset(rank(\<tau>)). act(a,x))`fst(z), a`snd(z)\<rangle>. z \<in> \<tau>}"
    by (rule def_Vrecursor [OF act_def])
  also have "\<dots> = {\<langle>act(a,fst(z)), a`snd(z)\<rangle>. z \<in> \<tau>}"
    by (rule RepFun_cong [OF refl]) (simp add: fst_rank)
  finally show ?thesis .
qed

lemma act_pair_I: "\<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> \<langle>act(a,\<sigma>), a`p\<rangle> \<in> act(a,\<tau>)"
  by (subst act_eq [of a \<tau>], rule RepFun_eqI [of _ _ "\<langle>\<sigma>,p\<rangle>"]) simp_all

lemma act_pair_D: assumes "P_name(P,\<tau>)" "z \<in> act(a,\<tau>)" shows "\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<and> p \<in> P \<and> P_name(P,\<sigma>) \<and> z = \<langle>act(a,\<sigma>), a`p\<rangle>"
proof -
  from assms(2) obtain w where w: "w \<in> \<tau>" "z = \<langle>act(a,fst(w)), a`snd(w)\<rangle>" by (subst (asm) act_eq) blast
  from P_name_mem [OF assms(1) w(1)] obtain \<sigma> p where "w = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "P_name(P,\<sigma>)" by blast
  with w show ?thesis by auto
qed

lemma P_name_pair: "P_name(P,\<tau>) \<Longrightarrow> \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> p \<in> P \<and> P_name(P,\<sigma>)"
  using P_name_mem [of P \<tau> "\<langle>\<sigma>,p\<rangle>"] by auto

lemma act_name: assumes a: "a \<in> P \<rightarrow> P" shows "P_name(P,\<tau>) \<longrightarrow> P_name(P,act(a,\<tau>))"
proof (rule name_induct [of _ \<tau>], intro impI)
  fix \<tau> assume IH: "\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> P_name(P,\<sigma>) \<longrightarrow> P_name(P,act(a,\<sigma>))" and n: "P_name(P,\<tau>)"
  show "P_name(P,act(a,\<tau>))"
  proof (rule P_name_I)
    fix z assume "z \<in> act(a,\<tau>)"
    from act_pair_D [OF n this] obtain \<sigma> p where "\<langle>\<sigma>,p\<rangle> \<in> \<tau>" "p \<in> P" "P_name(P,\<sigma>)" "z = \<langle>act(a,\<sigma>), a`p\<rangle>" by blast
    then show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)" using IH apply_type [OF a] by blast
  qed
qed

lemma act_id: "P_name(P,\<tau>) \<longrightarrow> act(id(P),\<tau>) = \<tau>"
proof (rule name_induct [of _ \<tau>], intro impI)
  fix \<tau> assume IH: "\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> P_name(P,\<sigma>) \<longrightarrow> act(id(P),\<sigma>) = \<sigma>" and n: "P_name(P,\<tau>)"
  have e: "\<langle>act(id(P),fst(z)), id(P)`snd(z)\<rangle> = z" if z: "z \<in> \<tau>" for z
  proof -
    from P_name_mem [OF n z] obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "P_name(P,\<sigma>)" by blast
    then show ?thesis using IH z by simp
  qed
  have "act(id(P),\<tau>) = {z. z \<in> \<tau>}" by (subst act_eq) (rule RepFun_cong [OF refl e])
  then show "act(id(P),\<tau>) = \<tau>" by simp
qed

lemma RepFun_twice: "{f(y). y \<in> {g(x). x \<in> A}} = {f(g(x)). x \<in> A}"
  by blast

lemma act_comp: assumes b: "b \<in> P \<rightarrow> P" shows "P_name(P,\<tau>) \<longrightarrow> act(a O b,\<tau>) = act(a,act(b,\<tau>))"
proof (rule name_induct [of _ \<tau>], intro impI)
  fix \<tau> assume IH: "\<And>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> \<tau> \<Longrightarrow> P_name(P,\<sigma>) \<longrightarrow> act(a O b,\<sigma>) = act(a,act(b,\<sigma>))" and n: "P_name(P,\<tau>)"
  have e: "\<langle>act(a O b,fst(z)), (a O b)`snd(z)\<rangle> = \<langle>act(a,act(b,fst(z))), a`(b`snd(z))\<rangle>" if z: "z \<in> \<tau>" for z
  proof -
    from P_name_mem [OF n z] obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "P_name(P,\<sigma>)" by blast
    then show ?thesis using IH z comp_fun_apply [OF b s(2), of a] by simp
  qed
  have "act(a O b,\<tau>) = {\<langle>act(a,act(b,fst(z))), a`(b`snd(z))\<rangle>. z \<in> \<tau>}" by (subst act_eq) (rule RepFun_cong [OF refl e])
  also have "\<dots> = act(a,act(b,\<tau>))"
  proof -
    have r: "act(a,act(b,\<tau>)) = {\<langle>act(a,fst(w)), a`snd(w)\<rangle>. w \<in> {\<langle>act(b,fst(z)), b`snd(z)\<rangle>. z \<in> \<tau>}}"
      unfolding act_eq [of b \<tau>, symmetric] by (rule act_eq)
    show ?thesis unfolding r RepFun_twice by simp
  qed
  finally show "act(a O b,\<tau>) = act(a,act(b,\<tau>))" .
qed

lemma automorphismD:
  assumes "automorphism(P,leq,top,a)"
  shows "a \<in> bij(P,P)" "a \<in> P \<rightarrow> P" "converse(a) \<in> P \<rightarrow> P" "a`top = top"
    "p \<in> P \<Longrightarrow> q \<in> P \<Longrightarrow> \<langle>a`p,a`q\<rangle> \<in> leq \<longleftrightarrow> \<langle>p,q\<rangle> \<in> leq"
    "p \<in> P \<Longrightarrow> converse(a)`(a`p) = p" "p \<in> P \<Longrightarrow> a`(converse(a)`p) = p"
proof -
  show b: "a \<in> bij(P,P)" "a`top = top" "p \<in> P \<Longrightarrow> q \<in> P \<Longrightarrow> \<langle>a`p,a`q\<rangle> \<in> leq \<longleftrightarrow> \<langle>p,q\<rangle> \<in> leq"
    using assms unfolding automorphism_def by blast+
  show "a \<in> P \<rightarrow> P" using b(1) by (rule bij_is_fun)
  show "converse(a) \<in> P \<rightarrow> P" using bij_converse_bij [OF b(1)] by (rule bij_is_fun)
  show "p \<in> P \<Longrightarrow> converse(a)`(a`p) = p" using left_inverse_bij [OF b(1)] .
  show "p \<in> P \<Longrightarrow> a`(converse(a)`p) = p" using right_inverse_bij [OF b(1)] .
qed

lemma act_inverse:
  assumes a: "automorphism(P,leq,top,a)" and n: "P_name(P,\<tau>)"
  shows "act(converse(a),act(a,\<tau>)) = \<tau>" "act(a,act(converse(a),\<tau>)) = \<tau>"
proof -
  note d = automorphismD [OF a]
  have "converse(a) O a = id(P)" using d(1) by (intro left_comp_inverse bij_is_inj)
  then show "act(converse(a),act(a,\<tau>)) = \<tau>"
    using act_comp [OF d(2), of \<tau> "converse(a)"] act_id [of P \<tau>] n by simp
  have "a O converse(a) = id(P)" using d(1) by (intro right_comp_inverse bij_is_surj)
  then show "act(a,act(converse(a),\<tau>)) = \<tau>"
    using act_comp [OF d(3), of \<tau> a] act_id [of P \<tau>] n by simp
qed

text \<open>The stabilizer of \<open>a(\<tau>)\<close> is conjugate to the stabilizer of \<open>\<tau>\<close>.\<close>

lemma stabilizer_act:
  assumes Gr: "automorphism_group(P,leq,top,Gr)" and a: "a \<in> Gr" and n: "P_name(P,\<tau>)"
  shows "stabilizer(Gr,act(a,\<tau>)) = {a O (k O converse(a)). k \<in> stabilizer(Gr,\<tau>)}"
proof (intro equalityI subsetI)
  have au: "automorphism(P,leq,top,b)" if "b \<in> Gr" for b using Gr that unfolding automorphism_group_def by blast
  have cv: "converse(b) \<in> Gr" if "b \<in> Gr" for b using Gr that unfolding automorphism_group_def by blast
  have cl: "b O c \<in> Gr" if "b \<in> Gr" "c \<in> Gr" for b c using Gr that unfolding automorphism_group_def by blast
  note da = automorphismD [OF au [OF a]]
  have an: "P_name(P,act(b,\<tau>))" if "b \<in> Gr" for b using act_name [OF automorphismD(2) [OF au [OF that]]] n by blast
  have c2: "act(b O c,\<rho>) = act(b,act(c,\<rho>))" if "c \<in> Gr" "P_name(P,\<rho>)" for b c \<rho>
    using act_comp [OF automorphismD(2) [OF au [OF that(1)]]] that(2) by blast
  {
    fix b assume "b \<in> stabilizer(Gr,act(a,\<tau>))"
    then have b: "b \<in> Gr" "act(b,act(a,\<tau>)) = act(a,\<tau>)" unfolding stabilizer_def by blast+
    let ?k = "converse(a) O (b O a)"
    have k: "?k \<in> Gr" by (intro cl cv a b(1))
    have "act(?k,\<tau>) = act(converse(a),act(b,act(a,\<tau>)))"
      using c2 [OF cl [OF b(1) a] n] c2 [OF a n] by simp
    also have "\<dots> = \<tau>" unfolding b(2) using act_inverse(1) [OF au [OF a] n] .
    finally have "?k \<in> stabilizer(Gr,\<tau>)" unfolding stabilizer_def using k by blast
    moreover have "b = a O (?k O converse(a))"
    proof -
      have i: "a O converse(a) = id(P)" using da(1) by (intro right_comp_inverse bij_is_surj)
      have "a O (?k O converse(a)) = (a O converse(a)) O (b O (a O converse(a)))" by (simp only: comp_assoc)
      also have "\<dots> = b" unfolding i
        using fun_is_rel [OF automorphismD(2) [OF au [OF b(1)]]] by (simp add: left_comp_id [of b P P] right_comp_id [of b P P])
      finally show ?thesis ..
    qed
    ultimately show "b \<in> {a O (k O converse(a)). k \<in> stabilizer(Gr,\<tau>)}" by blast
  next
    fix b assume "b \<in> {a O (k O converse(a)). k \<in> stabilizer(Gr,\<tau>)}"
    then obtain k where k: "k \<in> Gr" "act(k,\<tau>) = \<tau>" and b: "b = a O (k O converse(a))" unfolding stabilizer_def by blast
    have bG: "b \<in> Gr" unfolding b by (intro cl cv a k(1))
    have "act(b,act(a,\<tau>)) = act(a O k,act(converse(a),act(a,\<tau>)))"
      unfolding b using c2 [OF cv [OF a] an [OF a], of "a O k"] by (simp add: comp_assoc)
    also have "\<dots> = act(a,act(k,\<tau>))" using act_inverse(1) [OF au [OF a] n] c2 [OF k(1) n, of a] by simp
    also have "\<dots> = act(a,\<tau>)" using k(2) by simp
    finally show "b \<in> stabilizer(Gr,act(a,\<tau>))" unfolding stabilizer_def using bG by blast
  }
qed

text \<open>The definition of hereditarily symmetric names, as a recursion\<close>

lemma HS_name_iff:
  "HS_name(P,Gr,Fl,\<tau>) \<longleftrightarrow>
    stabilizer(Gr,\<tau>) \<in> Fl \<and> (\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> HS_name(P,Gr,Fl,\<sigma>))"
proof
  assume "HS_name(P,Gr,Fl,\<tau>)"
  then obtain T where T: "\<tau> \<in> T" "\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl" unfolding HS_name_def by blast
  have "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> HS_name(P,Gr,Fl,\<sigma>)" if z: "z \<in> \<tau>" for z
  proof -
    have "z \<in> T \<times> P" using T z by blast
    then obtain \<sigma> p where "z = \<langle>\<sigma>,p\<rangle>" "\<sigma> \<in> T" "p \<in> P" by blast
    then show ?thesis unfolding HS_name_def using T(2) by blast
  qed
  then show "stabilizer(Gr,\<tau>) \<in> Fl \<and> (\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> HS_name(P,Gr,Fl,\<sigma>))" using T by blast
next
  assume h: "stabilizer(Gr,\<tau>) \<in> Fl \<and> (\<forall>z\<in>\<tau>. \<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> HS_name(P,Gr,Fl,\<sigma>))"
  let ?T = "{\<rho> \<in> eclose({\<tau>}). HS_name(P,Gr,Fl,\<rho>)}"
  have pr: "\<sigma> \<in> eclose({\<tau>})" if "\<langle>\<sigma>,p\<rangle> \<in> \<rho>" "\<rho> \<in> eclose({\<tau>})" for \<sigma> p \<rho>
  proof -
    have "\<langle>\<sigma>,p\<rangle> \<in> eclose({\<tau>})" using that(2,1) by (rule ecloseD)
    then have "{\<sigma>,\<sigma>} \<in> eclose({\<tau>})" by (rule ecloseD) (simp add: Pair_def)
    then show ?thesis by (rule ecloseD) simp
  qed
  have s: "\<rho> \<subseteq> ?T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl" if \<rho>: "\<rho> \<in> ?T" for \<rho>
  proof -
    from \<rho> obtain T where T: "\<rho> \<in> T" "\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl" unfolding HS_name_def by blast
    have "z \<in> ?T \<times> P" if z: "z \<in> \<rho>" for z
    proof -
      have "z \<in> T \<times> P" using T z by blast
      then obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "\<sigma> \<in> T" "p \<in> P" by blast
      have "HS_name(P,Gr,Fl,\<sigma>)" unfolding HS_name_def using s(2) T(2) by blast
      moreover have "\<sigma> \<in> eclose({\<tau>})" using z \<rho> unfolding s(1) by (blast intro: pr)
      ultimately show ?thesis using s by blast
    qed
    then show ?thesis using T by blast
  qed
  have t: "\<tau> \<subseteq> ?T \<times> P"
  proof
    fix z assume z: "z \<in> \<tau>"
    then obtain \<sigma> p where s: "z = \<langle>\<sigma>,p\<rangle>" "p \<in> P" "HS_name(P,Gr,Fl,\<sigma>)" using h by blast
    have "\<sigma> \<in> eclose({\<tau>})" by (rule pr [OF z [unfolded s(1)] arg_in_eclose_sing])
    then show "z \<in> ?T \<times> P" using s by blast
  qed
  have c: "\<forall>\<rho>\<in>cons(\<tau>,?T). \<rho> \<subseteq> cons(\<tau>,?T) \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl"
  proof
    fix \<rho> assume "\<rho> \<in> cons(\<tau>,?T)"
    then have "\<rho> = \<tau> \<or> \<rho> \<in> ?T" by blast
    then have "\<rho> \<subseteq> ?T \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl" using t h s by blast
    then show "\<rho> \<subseteq> cons(\<tau>,?T) \<times> P \<and> stabilizer(Gr,\<rho>) \<in> Fl" by blast
  qed
  show "HS_name(P,Gr,Fl,\<tau>)" unfolding HS_name_def by (rule exI [of _ "cons(\<tau>,?T)"], rule conjI [OF consI1 c])
qed

text \<open>The stabilizer of a name is a group.\<close>

lemma stabilizer_is_group:
  assumes Gr: "automorphism_group(P,leq,top,Gr)" and n: "P_name(P,\<tau>)"
  shows "automorphism_group(P,leq,top,stabilizer(Gr,\<tau>))"
  unfolding automorphism_group_def
proof (intro conjI ballI)
  have aut: "a \<in> Gr \<Longrightarrow> automorphism(P,leq,top,a)" and i: "id(P) \<in> Gr" and cv: "a \<in> Gr \<Longrightarrow> converse(a) \<in> Gr"
    and cm: "a \<in> Gr \<Longrightarrow> b \<in> Gr \<Longrightarrow> a O b \<in> Gr" for a b using Gr unfolding automorphism_group_def by blast+
  show "automorphism(P,leq,top,a)" if "a \<in> stabilizer(Gr,\<tau>)" for a using that aut unfolding stabilizer_def by blast
  show "id(P) \<in> stabilizer(Gr,\<tau>)" unfolding stabilizer_def using i act_id [of P \<tau>] n by blast
  fix a assume a: "a \<in> stabilizer(Gr,\<tau>)"
  then have aG: "a \<in> Gr" and at: "act(a,\<tau>) = \<tau>" unfolding stabilizer_def by blast+
  have "act(converse(a),act(a,\<tau>)) = \<tau>" using aut [OF aG] n by (rule act_inverse(1))
  then show "converse(a) \<in> stabilizer(Gr,\<tau>)" unfolding stabilizer_def at using cv [OF aG] by blast
  fix b assume "b \<in> stabilizer(Gr,\<tau>)"
  then have bG: "b \<in> Gr" and bt: "act(b,\<tau>) = \<tau>" unfolding stabilizer_def by blast+
  have "act(a O b,\<tau>) = act(a,act(b,\<tau>))" using act_comp [OF automorphismD(2) [OF aut [OF bG]], of \<tau> a] n by blast
  also have "\<dots> = \<tau>" unfolding bt at ..
  finally show "a O b \<in> stabilizer(Gr,\<tau>)" unfolding stabilizer_def using cm [OF aG bG] by blast
qed

section \<open>The forcing relation for equality and membership\<close>

text \<open>\<open>none_below(P,leq,A)\<close> is the set of all conditions that have no extension in \<open>A\<close>.\<close>

definition none_below :: "[i,i,i] \<Rightarrow> i"
  where "none_below(P,leq,A) \<equiv> {p\<in>P. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> q \<notin> A}"

text \<open>\<open>forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>)\<close> is the set of all conditions that force \<open>\<tau> = \<sigma>\<close>. The definition is the usual recursion:
  \<open>p\<close> forces \<open>\<tau> = \<sigma>\<close> if for every pair \<open>\<langle>\<rho>,s\<rangle> \<in> \<tau>\<close> and every \<open>q \<le> p,s\<close> there are \<open>r \<le> q\<close> and \<open>\<langle>\<pi>,t\<rangle> \<in> \<sigma>\<close> such that
  \<open>r \<le> t\<close> and \<open>r\<close> forces \<open>\<rho> = \<pi>\<close>, and if the same holds with \<open>\<tau>\<close> and \<open>\<sigma>\<close> interchanged.\<close>

definition forces_equal :: "[i,i,i] \<Rightarrow> i"
  where "forces_equal(P,leq) \<equiv> Vrecursor(\<lambda>f z. {p\<in>P.
    (\<forall>u\<in>fst(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(u)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>snd(z). \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> f`\<langle>fst(u),fst(v)\<rangle>))) \<and>
    (\<forall>v\<in>snd(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(v)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>u\<in>fst(z). \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> f`\<langle>fst(u),fst(v)\<rangle>)))})"

text \<open>The set of all conditions that force \<open>\<tau> \<in> \<sigma>\<close>\<close>

definition forces_member :: "[i,i,i,i] \<Rightarrow> i"
  where "forces_member(P,leq,\<tau>,\<sigma>) \<equiv> {p\<in>P. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow>
    (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>\<sigma>. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<tau>,fst(v)\<rangle>)))}"

lemma pair_rank:
  assumes u: "u \<in> \<tau>" and v: "v \<in> \<sigma>" shows "\<langle>fst(u),fst(v)\<rangle> \<in> Vset(rank(\<langle>\<tau>,\<sigma>\<rangle>))"
proof -
  let ?a = "rank(\<tau>) \<union> rank(\<sigma>)"
  have o: "Ord(?a)" by (intro Ord_Un Ord_rank)
  have l: "rank(\<tau>) \<le> ?a" "rank(\<sigma>) \<le> ?a" by (intro subset_imp_le o Ord_rank Un_upper1 Un_upper2)+
  have m: "fst(u) \<in> Vset(?a)" "fst(v) \<in> Vset(?a)"
    using VsetI [OF lt_trans2 [OF fst_rank [OF u] l(1)]] VsetI [OF lt_trans2 [OF fst_rank [OF v] l(2)]] by blast+
  have p: "\<langle>fst(u),fst(v)\<rangle> \<in> Vset(succ(succ(?a)))" by (rule Pair_in_Vfrom [OF m])
  have "rank(\<tau>) < rank({\<tau>,\<sigma>})" "rank(\<sigma>) < rank({\<tau>,\<sigma>})" by (rule rank_lt, simp)+
  then have "?a < rank({\<tau>,\<sigma>})" by (rule Un_least_lt)
  then have "succ(?a) \<le> rank({\<tau>,\<sigma>})" by (rule succ_leI)
  moreover have "rank({\<tau>,\<sigma>}) < rank(\<langle>\<tau>,\<sigma>\<rangle>)" by (rule rank_lt) (simp add: Pair_def)
  ultimately have "succ(?a) < rank(\<langle>\<tau>,\<sigma>\<rangle>)" by (rule lt_trans1)
  then have "succ(succ(?a)) \<le> rank(\<langle>\<tau>,\<sigma>\<rangle>)" by (rule succ_leI)
  then have "Vset(succ(succ(?a))) \<subseteq> Vset(rank(\<langle>\<tau>,\<sigma>\<rangle>))" by (intro Vfrom_mono subset_refl le_imp_subset)
  then show ?thesis using p by (rule subsetD)
qed

lemma pair_rank': assumes u: "u \<in> fst(z)" and v: "v \<in> snd(z)" shows "\<langle>fst(u),fst(v)\<rangle> \<in> Vset(rank(z))"
proof -
  from u have "\<exists>a b. z = \<langle>a,b\<rangle>" using pair_or_not [of z] by auto
  then show ?thesis using pair_rank [OF u v] by auto
qed

lemma forces_equal_z:
  "forces_equal(P,leq,z) = {p\<in>P.
    (\<forall>u\<in>fst(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(u)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>snd(z). \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)))) \<and>
    (\<forall>v\<in>snd(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(v)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>u\<in>fst(z). \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>))))}"
  (is "_ = {p\<in>P. ?B(p)}")
proof -
  let ?f = "\<lambda>x\<in>Vset(rank(z)). forces_equal(P,leq,x)"
  have f: "?f`\<langle>fst(u),fst(v)\<rangle> = forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)" if "u \<in> fst(z)" "v \<in> snd(z)" for u v
    using pair_rank' [OF that] by (rule beta)
  let ?A = "\<lambda>p. (\<forall>u\<in>fst(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(u)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>snd(z). \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> ?f`\<langle>fst(u),fst(v)\<rangle>))) \<and>
    (\<forall>v\<in>snd(z). \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(v)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>u\<in>fst(z). \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> ?f`\<langle>fst(u),fst(v)\<rangle>)))"
  have e: "forces_equal(P,leq,z) = {p\<in>P. ?A(p)}" by (rule def_Vrecursor [OF forces_equal_def])
  have i: "?A(p) \<longleftrightarrow> ?B(p)" for p by (simp only: f cong: ball_cong bex_cong)
  show ?thesis by (rule trans [OF e Collect_cong [OF refl i]])
qed

lemma forces_equal_eq:
  "forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>) = {p\<in>P.
    (\<forall>u\<in>\<tau>. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(u)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>\<sigma>. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)))) \<and>
    (\<forall>v\<in>\<sigma>. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,snd(v)\<rangle> \<in> leq \<longrightarrow>
      (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>u\<in>\<tau>. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>))))}"
  using forces_equal_z [of P leq "\<langle>\<tau>,\<sigma>\<rangle>"] unfolding fst_conv snd_conv .

lemma forces_equal_iff:
  assumes \<tau>: "P_name(P,\<tau>)" and \<sigma>: "P_name(P,\<sigma>)"
  shows "p \<in> forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>) \<longleftrightarrow> p \<in> P \<and>
     (\<forall>\<rho> s. \<langle>\<rho>,s\<rangle> \<in> \<tau> \<longrightarrow> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,s\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>\<pi> t. \<langle>\<pi>,t\<rangle> \<in> \<sigma> \<and> \<langle>r,t\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>))))) \<and>
     (\<forall>\<pi> t. \<langle>\<pi>,t\<rangle> \<in> \<sigma> \<longrightarrow> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,t\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>\<rho> s. \<langle>\<rho>,s\<rangle> \<in> \<tau> \<and> \<langle>r,s\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>)))))"
proof -
  have pairs: "(\<forall>z\<in>\<rho>. A(fst(z),snd(z))) \<longleftrightarrow> (\<forall>x y. \<langle>x,y\<rangle> \<in> \<rho> \<longrightarrow> A(x,y))"
      "(\<exists>z\<in>\<rho>. A(fst(z),snd(z))) \<longleftrightarrow> (\<exists>x y. \<langle>x,y\<rangle> \<in> \<rho> \<and> A(x,y))" if n: "P_name(P,\<rho>)" for \<rho> A
  proof -
    have pr: "\<exists>x y. z = \<langle>x,y\<rangle>" if "z \<in> \<rho>" for z using P_name_mem [OF n that] by blast
    show "(\<forall>z\<in>\<rho>. A(fst(z),snd(z))) \<longleftrightarrow> (\<forall>x y. \<langle>x,y\<rangle> \<in> \<rho> \<longrightarrow> A(x,y))"
    proof
      assume h: "\<forall>z\<in>\<rho>. A(fst(z),snd(z))"
      show "\<forall>x y. \<langle>x,y\<rangle> \<in> \<rho> \<longrightarrow> A(x,y)"
      proof (intro allI impI)
        fix x y assume "\<langle>x,y\<rangle> \<in> \<rho>" from bspec [OF h this] show "A(x,y)" by simp
      qed
    next
      assume h: "\<forall>x y. \<langle>x,y\<rangle> \<in> \<rho> \<longrightarrow> A(x,y)"
      show "\<forall>z\<in>\<rho>. A(fst(z),snd(z))"
      proof
        fix z assume z: "z \<in> \<rho>"
        from pr [OF z] obtain x y where "z = \<langle>x,y\<rangle>" by blast
        then show "A(fst(z),snd(z))" using h z by simp
      qed
    qed
    show "(\<exists>z\<in>\<rho>. A(fst(z),snd(z))) \<longleftrightarrow> (\<exists>x y. \<langle>x,y\<rangle> \<in> \<rho> \<and> A(x,y))"
    proof
      assume "\<exists>z\<in>\<rho>. A(fst(z),snd(z))"
      then obtain z where z: "z \<in> \<rho>" "A(fst(z),snd(z))" by blast
      from pr [OF z(1)] obtain x y where "z = \<langle>x,y\<rangle>" by blast
      then show "\<exists>x y. \<langle>x,y\<rangle> \<in> \<rho> \<and> A(x,y)" using z by auto
    next
      assume "\<exists>x y. \<langle>x,y\<rangle> \<in> \<rho> \<and> A(x,y)"
      then obtain x y where "\<langle>x,y\<rangle> \<in> \<rho>" "A(x,y)" by blast
      then show "\<exists>z\<in>\<rho>. A(fst(z),snd(z))" by (intro bexI [of _ "\<langle>x,y\<rangle>"]) simp_all
    qed
  qed
  show ?thesis
    by (subst forces_equal_eq, subst separation,
      subst pairs(1) [OF \<tau>, of "\<lambda>\<rho> s. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,s\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>v\<in>\<sigma>. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,fst(v)\<rangle>)))"],
      subst pairs(1) [OF \<sigma>, of "\<lambda>\<pi> t. \<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<and> \<langle>q,t\<rangle> \<in> leq \<longrightarrow>
        (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> (\<exists>u\<in>\<tau>. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),\<pi>\<rangle>)))"])
      (simp only: pairs(2) [OF \<sigma>, of "\<lambda>\<pi> t. \<langle>r,t\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>)" for r \<rho>]
        pairs(2) [OF \<tau>, of "\<lambda>\<rho> s. \<langle>r,s\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<rho>,\<pi>\<rangle>)" for r \<pi>])
qed

lemma forces_equal_none:
  "forces_equal(P,leq,\<langle>\<tau>,\<sigma>\<rangle>) = none_below(P,leq,
    (\<Union>u\<in>\<tau>. {q\<in>P. \<langle>q,snd(u)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,
      \<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)})}) \<union>
    (\<Union>v\<in>\<sigma>. {q\<in>P. \<langle>q,snd(v)\<rangle> \<in> leq \<and> q \<in> none_below(P,leq,
      \<Union>u\<in>\<tau>. {r\<in>P. \<langle>r,snd(u)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>fst(u),fst(v)\<rangle>)})}))"
  by (subst forces_equal_eq) (unfold none_below_def, blast)

lemma forces_member_none:
  "forces_member(P,leq,\<tau>,\<sigma>) = none_below(P,leq, none_below(P,leq,
    \<Union>v\<in>\<sigma>. {r\<in>P. \<langle>r,snd(v)\<rangle> \<in> leq \<and> r \<in> forces_equal(P,leq,\<langle>\<tau>,fst(v)\<rangle>)}))"
  unfolding forces_member_def none_below_def by blast

section \<open>These sets are in every inner model that contains the parameters\<close>

context amenable
begin

text \<open>Recursion along a function whose values have members of smaller rank\<close>

lemma rank_recursion:
  fixes G :: "[i,i] \<Rightarrow> i" and H :: "[i,i,i] \<Rightarrow> i" and pr :: "[i,i] \<Rightarrow> i"
  assumes H: "FNK(N,K, \<lambda>d. H(fst(d), fst(snd(d)), snd(snd(d))))"
    and pr: "FNK(N,K, \<lambda>d. pr(fst(d), snd(d)))"
    and less: "\<And>x y e. y \<in> pr(x,e) \<Longrightarrow> rank(y) < rank(x)"
    and eq: "\<And>x e. N(e) \<Longrightarrow> N(x) \<Longrightarrow> G(x,e) = H(x, \<lambda>y\<in>pr(x,e). G(y,e), e)"
  shows "FNK(N,K, \<lambda>d. G(fst(d), snd(d)))"
proof (rule recursion [of H pr G, OF H pr _ eq])
  fix P and a e :: i assume e: "N(e)" and st: "\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> pr(x,e) \<Longrightarrow> P(y)) \<Longrightarrow> P(x)" and a: "N(a)"
  have "\<forall>x. N(x) \<and> rank(x) = \<alpha> \<longrightarrow> P(x)" if "Ord(\<alpha>)" for \<alpha> using that
  proof (induct rule: trans_induct)
    case (step \<alpha>)
    show ?case
    proof (intro allI impI, elim conjE)
      fix x assume x: "N(x)" and r: "rank(x) = \<alpha>"
      have Np: "N(pr(x,e))" using FN_N [OF pr N_pair [OF x e]] by simp
      show "P(x)"
      proof (rule st [OF x])
        fix y assume y: "y \<in> pr(x,e)"
        then have "rank(y) \<in> \<alpha>" unfolding r [symmetric] by (rule less [THEN ltD])
        then have "\<forall>z. N(z) \<and> rank(z) = rank(y) \<longrightarrow> P(z)" by (rule step(2))
        then show "P(y)" using mem_N [OF y Np] by blast
      qed
    qed
  qed
  then show "P(a)" using a Ord_rank by blast
qed

lemma FN_act [closure]:
  assumes a: "FNK(N,K,A)" and t: "FNK(N,K,T)" shows "FNK(N,K, \<lambda>e. act(A(e),T(e)))"
proof (rule FN_app2 [of "\<lambda>x e. act(e,x)", OF _ t a])
  show "FNK(N,K, \<lambda>d. act(snd(d),fst(d)))"
  proof (rule rank_recursion [of "\<lambda>\<tau> f a. {\<langle>f`fst(z), a`snd(z)\<rangle>. z \<in> \<tau>}" "\<lambda>\<tau> a. {fst(z). z \<in> \<tau>}" "\<lambda>\<tau> a. act(a,\<tau>)"])
    show "FNK(N,K, \<lambda>d. {\<langle>fst(snd(d))`fst(z), snd(snd(d))`snd(z)\<rangle>. z \<in> fst(d)})" by (intro closure)
    show "FNK(N,K, \<lambda>d. {fst(z). z \<in> fst(d)})" by (intro closure)
    show "rank(y) < rank(\<tau>)" if "y \<in> {fst(z). z \<in> \<tau>}" for \<tau> y using that fst_rank by blast
    show "act(e,x) = {\<langle>(\<lambda>y\<in>{fst(z). z \<in> x}. act(e,y))`fst(z), e`snd(z)\<rangle>. z \<in> x}" for x e
    proof -
      have "(\<lambda>y\<in>{fst(z). z \<in> x}. act(e,y))`fst(z) = act(e,fst(z))" if "z \<in> x" for z
        using RepFunI [OF that, of fst] by (rule beta)
      then have "{\<langle>(\<lambda>y\<in>{fst(z). z \<in> x}. act(e,y))`fst(z), e`snd(z)\<rangle>. z \<in> x} = {\<langle>act(e,fst(z)), e`snd(z)\<rangle>. z \<in> x}"
        by (intro RepFun_cong refl) simp
      then show ?thesis by (subst act_eq) simp
    qed
  qed
qed

lemma FN_val [closure]:
  assumes g: "FNK(N,K,A)" and t: "FNK(N,K,T)" shows "FNK(N,K, \<lambda>e. val(A(e),T(e)))"
proof (rule FN_app2 [of "\<lambda>x e. val(e,x)", OF _ t g])
  show "FNK(N,K, \<lambda>d. val(snd(d),fst(d)))"
  proof (rule rank_recursion [of "\<lambda>\<tau> f G. {f`fst(z). z \<in> {z\<in>\<tau>. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> G}}" "\<lambda>\<tau> G. {fst(z). z \<in> \<tau>}"
        "\<lambda>\<tau> G. val(G,\<tau>)"])
    show "FNK(N,K, \<lambda>d. {fst(snd(d))`fst(z). z \<in> {z\<in>fst(d). z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> snd(snd(d))}})" by (intro closure)
    show "FNK(N,K, \<lambda>d. {fst(z). z \<in> fst(d)})" by (intro closure)
    show "rank(y) < rank(\<tau>)" if "y \<in> {fst(z). z \<in> \<tau>}" for \<tau> y using that fst_rank by blast
    show "val(e,x) = {(\<lambda>y\<in>{fst(z). z \<in> x}. val(e,y))`fst(z). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}}" for x e
    proof -
      have b: "(\<lambda>y\<in>{fst(z). z \<in> x}. val(e,y))`fst(z) = val(e,fst(z))" if "z \<in> x" for z
        using RepFunI [OF that, of fst] by (rule beta)
      have "{(\<lambda>y\<in>{fst(z). z \<in> x}. val(e,y))`fst(z). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}} =
          {val(e,fst(z)). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}}"
        by (rule RepFun_cong [OF refl b]) (erule CollectD1)
      also have "\<dots> = val(e,x)"
      proof (rule equality_iffI)
        fix v
        show "v \<in> {val(e,fst(z)). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}} \<longleftrightarrow> v \<in> val(e,x)"
        proof
          assume "v \<in> {val(e,fst(z)). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}}"
          then obtain z where z: "z \<in> x" "z = \<langle>fst(z),snd(z)\<rangle>" "snd(z) \<in> e" "v = val(e,fst(z))" by blast
          have "\<langle>fst(z),snd(z)\<rangle> \<in> x" using z(1) unfolding z(2) [symmetric] .
          then show "v \<in> val(e,x)" unfolding val_mem using z(3,4) by blast
        next
          assume "v \<in> val(e,x)"
          then obtain \<sigma> p where z: "\<langle>\<sigma>,p\<rangle> \<in> x" "p \<in> e" "v = val(e,\<sigma>)" unfolding val_mem by blast
          show "v \<in> {val(e,fst(z)). z \<in> {z\<in>x. z = \<langle>fst(z),snd(z)\<rangle> \<and> snd(z) \<in> e}}"
            by (rule RepFun_eqI [of _ _ "\<langle>\<sigma>,p\<rangle>"]) (use z in simp_all)
        qed
      qed
      finally show ?thesis ..
    qed
  qed
qed

lemma FN_none_below [closure]:
  "FNK(N,K,P) \<Longrightarrow> FNK(N,K,R) \<Longrightarrow> FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. none_below(P(e),R(e),A(e)))"
  by (rule FN_app3 [of none_below], unfold none_below_def, intro closure)

lemma FN_forces_equal [closure]:
  assumes p: "FNK(N,K,P)" and l: "FNK(N,K,R)" and z: "FNK(N,K,Z)"
  shows "FNK(N,K, \<lambda>e. forces_equal(P(e),R(e),Z(e)))"
proof -
  let ?G = "\<lambda>z e. forces_equal(fst(e),snd(e),z)"
  let ?pr = "\<lambda>z e. {fst(u). u \<in> fst(z)} \<times> {fst(v). v \<in> snd(z)}"
  let ?H = "\<lambda>z f e. {p\<in>fst(e).
    (\<forall>u\<in>fst(z). \<forall>q\<in>fst(e). \<langle>q,p\<rangle> \<in> snd(e) \<and> \<langle>q,snd(u)\<rangle> \<in> snd(e) \<longrightarrow>
      (\<exists>r\<in>fst(e). \<langle>r,q\<rangle> \<in> snd(e) \<and> (\<exists>v\<in>snd(z). \<langle>r,snd(v)\<rangle> \<in> snd(e) \<and> r \<in> f`\<langle>fst(u),fst(v)\<rangle>))) \<and>
    (\<forall>v\<in>snd(z). \<forall>q\<in>fst(e). \<langle>q,p\<rangle> \<in> snd(e) \<and> \<langle>q,snd(v)\<rangle> \<in> snd(e) \<longrightarrow>
      (\<exists>r\<in>fst(e). \<langle>r,q\<rangle> \<in> snd(e) \<and> (\<exists>u\<in>fst(z). \<langle>r,snd(u)\<rangle> \<in> snd(e) \<and> r \<in> f`\<langle>fst(u),fst(v)\<rangle>)))}"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule rank_recursion [of ?H ?pr ?G])
    show "FNK(N,K, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" by (intro closure)
    show "FNK(N,K, \<lambda>d. ?pr(fst(d), snd(d)))" by (intro closure)
    show "rank(y) < rank(z)" if y: "y \<in> ?pr(z,e)" for z y e :: i
    proof -
      from y obtain u v where "u \<in> fst(z)" "v \<in> snd(z)" "y = \<langle>fst(u),fst(v)\<rangle>" by blast
      then have "y \<in> Vset(rank(z))" using pair_rank' by blast
      then show ?thesis using Ord_rank by (simp add: Vset_rank_iff)
    qed
    show "?G(z,e) = ?H(z, \<lambda>y\<in>?pr(z,e). ?G(y,e), e)" for z e
    proof -
      have b: "(\<lambda>y\<in>?pr(z,e). ?G(y,e))`\<langle>fst(u),fst(v)\<rangle> = ?G(\<langle>fst(u),fst(v)\<rangle>,e)" if "u \<in> fst(z)" "v \<in> snd(z)" for u v
        by (rule beta) (use that in blast)
      show ?thesis by (subst forces_equal_z) (simp only: b cong: ball_cong bex_cong)
    qed
  qed
  from FN_app2 [of ?G, OF g z FN_Pair [OF p l]] show ?thesis by simp
qed

lemma FN_forces_member [closure]:
  assumes p: "FNK(N,K,P)" and l: "FNK(N,K,R)" and t: "FNK(N,K,T)" and s: "FNK(N,K,U)"
  shows "FNK(N,K, \<lambda>e. forces_member(P(e),R(e),T(e),U(e)))"
  unfolding forces_member_none by (intro closure FN_app1 [OF p] FN_app1 [OF l] FN_app1 [OF t] FN_app1 [OF s])

end

section \<open>The canonical names of the sets of the ground model\<close>

definition check :: "[i,i] \<Rightarrow> i"
  where "check(top,x) \<equiv> transrec(x, \<lambda>x f. {\<langle>f`y,top\<rangle>. y \<in> x})"

lemma check_eq: "check(top,x) = {\<langle>check(top,y),top\<rangle>. y \<in> x}"
  unfolding check_def by (subst transrec) simp

lemma check_name: assumes t: "top \<in> P" shows "P_name(P,check(top,x))"
proof (rule eps_induct [of _ x])
  fix x assume IH: "\<forall>y\<in>x. P_name(P,check(top,y))"
  show "P_name(P,check(top,x))"
  proof (rule P_name_I)
    fix z assume "z \<in> check(top,x)"
    then obtain y where "y \<in> x" "z = \<langle>check(top,y),top\<rangle>" by (subst (asm) check_eq) blast
    then show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<sigma>)" using IH t by blast
  qed
qed

lemma check_val: assumes t: "top \<in> G" shows "val(G,check(top,x)) = x"
proof (rule eps_induct [of _ x])
  fix x assume IH: "\<forall>y\<in>x. val(G,check(top,y)) = y"
  show "val(G,check(top,x)) = x"
  proof (rule equality_iffI)
    fix z
    have "z \<in> val(G,check(top,x)) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> {\<langle>check(top,y),top\<rangle>. y \<in> x} \<and> p \<in> G \<and> z = val(G,\<sigma>))"
      by (subst check_eq) (rule val_mem)
    also have "\<dots> \<longleftrightarrow> (\<exists>y\<in>x. z = val(G,check(top,y)))" using t by blast
    also have "\<dots> \<longleftrightarrow> z \<in> x" using IH by auto
    finally show "z \<in> val(G,check(top,x)) \<longleftrightarrow> z \<in> x" .
  qed
qed

lemma check_act: assumes a: "a`top = top" shows "act(a,check(top,x)) = check(top,x)"
proof (rule eps_induct [of _ x])
  fix x assume IH: "\<forall>y\<in>x. act(a,check(top,y)) = check(top,y)"
  have "act(a,check(top,x)) = {\<langle>act(a,fst(z)), a`snd(z)\<rangle>. z \<in> {\<langle>check(top,y),top\<rangle>. y \<in> x}}"
    by (subst act_eq, subst check_eq) (rule refl)
  also have "\<dots> = {\<langle>act(a,check(top,y)), a`top\<rangle>. y \<in> x}" unfolding RepFun_twice by simp
  also have "\<dots> = {\<langle>check(top,y),top\<rangle>. y \<in> x}" using IH a by (intro RepFun_cong refl) simp
  also have "\<dots> = check(top,x)" by (rule check_eq [symmetric])
  finally show "act(a,check(top,x)) = check(top,x)" .
qed

context amenable
begin

lemma FN_check [closure]:
  assumes t: "FNK(N,K,T)" and a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. check(T(e),A(e)))"
proof (rule FN_app2 [of "\<lambda>x e. check(e,x)", OF _ a t])
  show "FNK(N,K, \<lambda>d. check(snd(d),fst(d)))"
  proof (rule eps_recursion [of "\<lambda>x f e. {\<langle>f`y,e\<rangle>. y \<in> x}" "\<lambda>x e. check(e,x)"])
    show "FNK(N,K, \<lambda>d. {\<langle>fst(snd(d))`y,snd(snd(d))\<rangle>. y \<in> fst(d)})" by (intro closure)
    show "check(e,x) = {\<langle>(\<lambda>y\<in>x. check(e,y))`y,e\<rangle>. y \<in> x}" for x e by (subst check_eq) simp
  qed
qed

end

end
