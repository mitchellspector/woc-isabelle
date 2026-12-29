theory Uniform_Names
  imports Uniform_System
begin

text \<open>
  The names of Theorem D. For \<open>i < \<omega>\<close> and an ordinal \<open>\<alpha>\<close>, \<open>nm(\<alpha>)`i\<close> is a hereditarily symmetric name in \<open>H\<close> for \<open>g(i) \<inter> V_\<alpha>\<close>,
  and \<open>X_name\<close> is an invariant hereditarily symmetric name for \<open>X\<close>. The definitions do not mention \<open>X\<close>.
\<close>

text \<open>\<open>rkt(\<beta>)`j\<close> is the Boolean value of the statement that the rank of \<open>g(j)\<close> is at most \<open>\<beta>\<close>. It says that every \<open>k\<close> with
  \<open>g(k) \<in> g(j)\<close> satisfies this for some \<open>\<xi> < \<beta>\<close>.\<close>

context uniform
begin

interpretation O: amenable V "OD_in(V)" by (rule OD_amenable)
interpretation H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)

definition rkt :: "i \<Rightarrow> i"
  where "rkt(\<beta>) \<equiv> transrec(\<beta>, \<lambda>x f. \<lambda>j\<in>nat. neg({neg({neg({gtest(k,j)})} \<union> {(f`\<xi>)`k. \<xi> \<in> x}). k \<in> nat}))"

lemma rkt_eq: "rkt(\<beta>) = (\<lambda>j\<in>nat. neg({neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat}))"
  unfolding rkt_def by (subst transrec) simp

lemma rkt_apply: "j \<in> nat \<Longrightarrow> rkt(\<beta>)`j = neg({neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat})"
  by (subst rkt_eq) simp

lemma FN_rkt [closure]: assumes a: "FN(HOD_in(V),A)" shows "FN(HOD_in(V), \<lambda>e. rkt(A(e)))"
proof -
  have "FN(HOD_in(V), \<lambda>d. rkt(fst(d)))"
  proof (rule H.eps_recursion [of "\<lambda>x f e. \<lambda>j\<in>nat. neg({neg({neg({gtest(k,j)})} \<union> {(f`\<xi>)`k. \<xi> \<in> x}). k \<in> nat})" "\<lambda>x e. rkt(x)"])
    show "FN(HOD_in(V), \<lambda>d. \<lambda>j\<in>nat. neg({neg({neg({gtest(k,j)})} \<union> {(fst(snd(d))`\<xi>)`k. \<xi> \<in> fst(d)}). k \<in> nat}))"
      by (intro closure)
    show "rkt(x) = (\<lambda>j\<in>nat. neg({neg({neg({gtest(k,j)})} \<union> {((\<lambda>\<xi>\<in>x. rkt(\<xi>))`\<xi>)`k. \<xi> \<in> x}). k \<in> nat}))" for x
      by (subst rkt_eq) simp
  qed
  from H.FN_app2 [of "\<lambda>x e. rkt(x)", OF this a a] show ?thesis .
qed

lemma rkt_H: "Ord(\<beta>) \<Longrightarrow> HOD_in(V,rkt(\<beta>))"
  by (rule H.N_by, intro closure H.FN_const H.N_Ord)

text \<open>The sets to which \<open>neg\<close> is applied are sets of elements of \<open>C\<close> in \<open>H\<close>.\<close>

lemma rkt_sets:
  assumes \<beta>: "Ord(\<beta>)" and C: "\<forall>\<xi>\<in>\<beta>. \<forall>k\<in>nat. rkt(\<xi>)`k \<in> C" and j: "j \<in> nat"
  shows "k \<in> nat \<Longrightarrow> HOD_in(V,{neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>})" "k \<in> nat \<Longrightarrow> {neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>} \<subseteq> C"
    "HOD_in(V,{neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat})" "{neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat} \<subseteq> C"
proof -
  note c = H.FN_const [OF H.N_Ord [OF \<beta>]] H.FN_const [OF H.nat_K [OF j]]
  show 1: "HOD_in(V,{neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>})" if k: "k \<in> nat" for k
    by (rule H.N_by, intro closure c H.FN_const [OF H.nat_K [OF k]])
  show 2: "{neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>} \<subseteq> C" if k: "k \<in> nat" for k
    using C_closed(4) [OF gtest_C [OF k j]] C k by blast
  show "HOD_in(V,{neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat})" by (rule H.N_by, intro closure c)
  show "{neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}). k \<in> nat} \<subseteq> C" using neg_C [OF 1 2] by blast
qed

lemma rkt_C: assumes \<beta>: "Ord(\<beta>)" shows "\<forall>j\<in>nat. rkt(\<beta>)`j \<in> C"
  using \<beta>
proof (induct \<beta> rule: trans_induct)
  case (step \<beta>)
  show ?case
  proof
    fix j assume j: "j \<in> nat"
    show "rkt(\<beta>)`j \<in> C" unfolding rkt_apply [OF j] by (rule neg_C [OF rkt_sets(3,4) [OF step(1) _ j]]) (use step(2) in blast)+
  qed
qed

text \<open>A permutation moves the index.\<close>

lemma cact_rkt: assumes f: "f \<in> Perms" and \<beta>: "Ord(\<beta>)" shows "\<forall>j\<in>nat. cact(f,rkt(\<beta>)`j) = rkt(\<beta>)`(f`j)"
  using \<beta>
proof (induct \<beta> rule: trans_induct)
  case (step \<beta>)
  have C: "\<forall>\<xi>\<in>\<beta>. \<forall>k\<in>nat. rkt(\<xi>)`k \<in> C" using rkt_C Ord_in_Ord [OF step(1)] by blast
  show ?case
  proof
    fix j assume j: "j \<in> nat"
    have fj: "f`j \<in> nat" by (rule PermsD(4) [OF f j])
    let ?X = "\<lambda>j k. neg({neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>})"
    have X: "cact(f,?X(j,k)) = ?X(f`j,f`k)" if k: "k \<in> nat" for k
    proof -
      have "cact(f,?X(j,k)) = neg({cact(f,b). b \<in> {neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}})"
        by (rule cact_neg [OF f rkt_sets(1,2) [OF step(1) C j k]])
      also have "{cact(f,b). b \<in> {neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}} =
          {cact(f,neg({gtest(k,j)}))} \<union> {cact(f,rkt(\<xi>)`k). \<xi> \<in> \<beta>}" by blast
      also have "cact(f,neg({gtest(k,j)})) = neg({gtest(f`k,f`j)})"
        unfolding cact_ops(3) [OF f gtest_C [OF k j]] cact_gtest [OF f k j] ..
      also have "{cact(f,rkt(\<xi>)`k). \<xi> \<in> \<beta>} = {rkt(\<xi>)`(f`k). \<xi> \<in> \<beta>}" using step(2) k by (intro RepFun_cong refl) blast
      finally show ?thesis .
    qed
    have "cact(f,rkt(\<beta>)`j) = neg({cact(f,b). b \<in> {?X(j,k). k \<in> nat}})"
      unfolding rkt_apply [OF j] by (rule cact_neg [OF f rkt_sets(3,4) [OF step(1) C j]])
    also have "{cact(f,b). b \<in> {?X(j,k). k \<in> nat}} = {?X(f`j,f`k). k \<in> nat}"
      unfolding RepFun_twice by (rule RepFun_cong [OF refl X])
    also have "\<dots> = {?X(f`j,k). k \<in> nat}"
    proof (intro equalityI subsetI)
      fix x assume "x \<in> {?X(f`j,f`k). k \<in> nat}"
      then show "x \<in> {?X(f`j,k). k \<in> nat}" using PermsD(4) [OF f] by blast
    next
      fix x assume "x \<in> {?X(f`j,k). k \<in> nat}"
      then obtain k where k: "k \<in> nat" "x = ?X(f`j,k)" by blast
      have k': "converse(f)`k \<in> nat" by (rule PermsD(4) [OF Perms_converse [OF f] k(1)])
      show "x \<in> {?X(f`j,f`k). k \<in> nat}"
        by (rule RepFun_eqI [OF _ k']) (simp only: k(2) Perms_inverse(2) [OF f k(1)])
    qed
    also have "neg(\<dots>) = rkt(\<beta>)`(f`j)" by (rule rkt_apply [OF fj, symmetric])
    finally show "cact(f,rkt(\<beta>)`j) = rkt(\<beta>)`(f`j)" .
  qed
qed

text \<open>\<open>nm(\<alpha>)`i\<close> is a name for \<open>g(i) \<inter> V_\<alpha>\<close>. Its subnames are \<open>nm(\<beta>)`j\<close> with \<open>\<beta> < \<alpha>\<close>, and the coefficient says that
  \<open>g(j) \<in> g(i)\<close> and that the rank of \<open>g(j)\<close> is at most \<open>\<beta>\<close>. Pairs with coefficient \<open>0\<close> are left out.\<close>

definition coef :: "[i,i,i] \<Rightarrow> i"
  where "coef(\<beta>,j,i) \<equiv> C_inf(rkt(\<beta>)`j,gtest(j,i))"

definition nm :: "i \<Rightarrow> i"
  where "nm(\<alpha>) \<equiv> transrec(\<alpha>, \<lambda>x h. \<lambda>i\<in>nat.
    {\<langle>(h`fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>x \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})"

lemma nm_eq: "nm(\<alpha>) = (\<lambda>i\<in>nat. {\<langle>nm(fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>\<alpha> \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})"
proof -
  have "nm(\<alpha>) = (\<lambda>i\<in>nat. {\<langle>((\<lambda>x\<in>\<alpha>. nm(x))`fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>\<alpha> \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})"
    unfolding nm_def by (subst transrec) simp
  also have "\<dots> = (\<lambda>i\<in>nat. {\<langle>nm(fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>\<alpha> \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})"
    by (rule lam_cong [OF refl], rule RepFun_cong [OF refl]) auto
  finally show ?thesis .
qed

lemma nm_mem:
  assumes i: "i \<in> nat"
  shows "z \<in> nm(\<alpha>)`i \<longleftrightarrow> (\<exists>\<beta>\<in>\<alpha>. \<exists>j\<in>nat. z = \<langle>nm(\<beta>)`j,coef(\<beta>,j,i)\<rangle> \<and> coef(\<beta>,j,i) \<noteq> C_bot)"
proof -
  have e: "nm(\<alpha>)`i = {\<langle>nm(fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>\<alpha> \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}}"
    by (subst nm_eq) (simp add: i)
  show ?thesis
  proof
    assume "z \<in> nm(\<alpha>)`i"
    then obtain w where w: "w \<in> \<alpha> \<times> nat" "coef(fst(w),snd(w),i) \<noteq> C_bot" "z = \<langle>nm(fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>"
      unfolding e by blast
    from w(1) obtain \<beta> j where "\<beta> \<in> \<alpha>" "j \<in> nat" "w = \<langle>\<beta>,j\<rangle>" by blast
    then show "\<exists>\<beta>\<in>\<alpha>. \<exists>j\<in>nat. z = \<langle>nm(\<beta>)`j,coef(\<beta>,j,i)\<rangle> \<and> coef(\<beta>,j,i) \<noteq> C_bot" using w(2,3) by auto
  next
    assume "\<exists>\<beta>\<in>\<alpha>. \<exists>j\<in>nat. z = \<langle>nm(\<beta>)`j,coef(\<beta>,j,i)\<rangle> \<and> coef(\<beta>,j,i) \<noteq> C_bot"
    then obtain \<beta> j where b: "\<beta> \<in> \<alpha>" "j \<in> nat" "z = \<langle>nm(\<beta>)`j,coef(\<beta>,j,i)\<rangle>" "coef(\<beta>,j,i) \<noteq> C_bot" by blast
    show "z \<in> nm(\<alpha>)`i" unfolding e by (rule RepFun_eqI [of _ _ "\<langle>\<beta>,j\<rangle>"]) (use b in simp_all)
  qed
qed

lemma coef_C: "Ord(\<beta>) \<Longrightarrow> j \<in> nat \<Longrightarrow> i \<in> nat \<Longrightarrow> coef(\<beta>,j,i) \<in> C"
  unfolding coef_def using rkt_C by (intro C_closed(5) gtest_C) blast+

lemma cact_coef: "f \<in> Perms \<Longrightarrow> Ord(\<beta>) \<Longrightarrow> j \<in> nat \<Longrightarrow> i \<in> nat \<Longrightarrow> cact(f,coef(\<beta>,j,i)) = coef(\<beta>,f`j,f`i)"
  unfolding coef_def using cact_ops(4) [OF _ rkt_C [THEN bspec] gtest_C] cact_rkt cact_gtest by simp

lemma FN_coef [closure]:
  "FN(HOD_in(V),A) \<Longrightarrow> FN(HOD_in(V),J) \<Longrightarrow> FN(HOD_in(V),K) \<Longrightarrow> FN(HOD_in(V), \<lambda>e. coef(A(e),J(e),K(e)))"
  by (rule H.FN_app3 [of coef], unfold coef_def C_inf_def, intro closure)

lemma FN_nm [closure]: assumes a: "FN(HOD_in(V),A)" shows "FN(HOD_in(V), \<lambda>e. nm(A(e)))"
proof -
  have "FN(HOD_in(V), \<lambda>d. nm(fst(d)))"
  proof (rule H.eps_recursion [of "\<lambda>x h e. \<lambda>i\<in>nat.
      {\<langle>(h`fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>x \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}}" "\<lambda>x e. nm(x)"])
    show "FN(HOD_in(V), \<lambda>d. \<lambda>i\<in>nat.
        {\<langle>(fst(snd(d))`fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>fst(d) \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})"
      by (intro closure H.FN_const [OF C_mem_H [OF C_closed(2)]])
    show "nm(x) = (\<lambda>i\<in>nat. {\<langle>((\<lambda>x\<in>x. nm(x))`fst(w))`snd(w), coef(fst(w),snd(w),i)\<rangle>. w \<in> {w\<in>x \<times> nat. coef(fst(w),snd(w),i) \<noteq> C_bot}})" for x
      unfolding nm_def by (subst transrec) simp
  qed
  from H.FN_app2 [of "\<lambda>x e. nm(x)", OF this a a] show ?thesis .
qed

lemma nm_H: "Ord(\<alpha>) \<Longrightarrow> i \<in> nat \<Longrightarrow> HOD_in(V,nm(\<alpha>)`i)"
  by (rule H.N_by, intro closure H.FN_const H.N_Ord H.nat_K)

text \<open>The set of all names \<open>nm(\<beta>)`j\<close> with \<open>\<beta> \<le> \<alpha>\<close> is closed under subnames.\<close>

lemma nm_sub:
  assumes \<alpha>: "Ord(\<alpha>)" and \<beta>: "\<beta> \<in> succ(\<alpha>)" and i: "i \<in> nat"
  shows "nm(\<beta>)`i \<subseteq> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat} \<times> Q"
proof
  fix z assume "z \<in> nm(\<beta>)`i"
  then obtain \<xi> j where z: "\<xi> \<in> \<beta>" "j \<in> nat" "z = \<langle>nm(\<xi>)`j,coef(\<xi>,j,i)\<rangle>" "coef(\<xi>,j,i) \<noteq> C_bot" unfolding nm_mem [OF i] by blast
  have o\<beta>: "Ord(\<beta>)" using Ord_succ [OF \<alpha>] \<beta> by (rule Ord_in_Ord)
  have "\<beta> \<subseteq> succ(\<alpha>)" using Ord_succ [OF \<alpha>] \<beta> unfolding Ord_def Transset_def by blast
  then have \<xi>: "\<xi> \<in> succ(\<alpha>)" using z(1) by blast
  have "coef(\<xi>,j,i) \<in> Q" unfolding Q_def using coef_C [OF Ord_in_Ord [OF o\<beta> z(1)] z(2) i] z(4) by blast
  moreover have "nm(\<xi>)`j \<in> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat}"
    by (rule RepFun_eqI [of _ _ "\<langle>\<xi>,j\<rangle>"]) (use \<xi> z(2) in simp_all)
  ultimately show "z \<in> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat} \<times> Q" unfolding z(3) by blast
qed

lemma nm_name: assumes \<alpha>: "Ord(\<alpha>)" and i: "i \<in> nat" shows "P_name(Q,nm(\<alpha>)`i)"
  unfolding P_name_def
proof (intro exI conjI ballI)
  let ?T = "{nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat}"
  show "nm(\<alpha>)`i \<in> ?T" by (rule RepFun_eqI [of _ _ "\<langle>\<alpha>,i\<rangle>"]) (use i in simp_all)
  fix \<rho> assume "\<rho> \<in> ?T"
  then obtain \<beta> j where "\<beta> \<in> succ(\<alpha>)" "j \<in> nat" "\<rho> = nm(\<beta>)`j" by auto
  then show "\<rho> \<subseteq> ?T \<times> Q" using nm_sub [OF \<alpha>] by blast
qed

lemma cact_bot: assumes f: "f \<in> Perms" and b: "b \<in> C" shows "cact(f,b) = C_bot \<longleftrightarrow> b = C_bot"
proof
  assume "cact(f,b) = C_bot"
  then have "cact(converse(f),cact(f,b)) = C_bot" using cact_ops(2) [OF Perms_converse [OF f]] by simp
  then show "b = C_bot" unfolding cact_inverse(1) [OF f b] .
next
  assume "b = C_bot" then show "cact(f,b) = C_bot" using cact_ops(2) [OF f] by simp
qed

lemma act_nm: assumes f: "f \<in> Perms" and \<alpha>: "Ord(\<alpha>)" shows "\<forall>i\<in>nat. act(aut(f),nm(\<alpha>)`i) = nm(\<alpha>)`(f`i)"
  using \<alpha>
proof (induct \<alpha> rule: trans_induct)
  case (step \<alpha>)
  show ?case
  proof
    fix i assume i: "i \<in> nat"
    have fi: "f`i \<in> nat" by (rule PermsD(4) [OF f i])
    have c: "coef(\<beta>,f`j,f`i) \<noteq> C_bot \<longleftrightarrow> coef(\<beta>,j,i) \<noteq> C_bot" "coef(\<beta>,j,i) \<noteq> C_bot \<Longrightarrow> aut(f)`coef(\<beta>,j,i) = coef(\<beta>,f`j,f`i)"
      if b: "\<beta> \<in> \<alpha>" "j \<in> nat" for \<beta> j
    proof -
      note C = coef_C [OF Ord_in_Ord [OF step(1) b(1)] b(2) i]
      note e = cact_coef [OF f Ord_in_Ord [OF step(1) b(1)] b(2) i]
      show "coef(\<beta>,f`j,f`i) \<noteq> C_bot \<longleftrightarrow> coef(\<beta>,j,i) \<noteq> C_bot" using cact_bot [OF f C] unfolding e by blast
      show "aut(f)`coef(\<beta>,j,i) = coef(\<beta>,f`j,f`i)" if "coef(\<beta>,j,i) \<noteq> C_bot"
        using aut_apply [of "coef(\<beta>,j,i)" f] C that unfolding e Q_def by blast
    qed
    show "act(aut(f),nm(\<alpha>)`i) = nm(\<alpha>)`(f`i)"
    proof (intro equalityI subsetI)
      fix z assume "z \<in> act(aut(f),nm(\<alpha>)`i)"
      then obtain w where w: "w \<in> nm(\<alpha>)`i" "z = \<langle>act(aut(f),fst(w)),aut(f)`snd(w)\<rangle>" by (subst (asm) act_eq) blast
      then obtain \<beta> j where b: "\<beta> \<in> \<alpha>" "j \<in> nat" "w = \<langle>nm(\<beta>)`j,coef(\<beta>,j,i)\<rangle>" "coef(\<beta>,j,i) \<noteq> C_bot" unfolding nm_mem [OF i] by blast
      have "z = \<langle>nm(\<beta>)`(f`j),coef(\<beta>,f`j,f`i)\<rangle>" using w(2) step(2) [OF b(1)] c(2) [OF b(1,2,4)] b(2) unfolding b(3) by simp
      then show "z \<in> nm(\<alpha>)`(f`i)" unfolding nm_mem [OF fi] using b(1,4) c(1) [OF b(1,2)] PermsD(4) [OF f b(2)] by blast
    next
      fix z assume "z \<in> nm(\<alpha>)`(f`i)"
      then obtain \<beta> k where b: "\<beta> \<in> \<alpha>" "k \<in> nat" "z = \<langle>nm(\<beta>)`k,coef(\<beta>,k,f`i)\<rangle>" "coef(\<beta>,k,f`i) \<noteq> C_bot" unfolding nm_mem [OF fi] by blast
      let ?j = "converse(f)`k"
      have j: "?j \<in> nat" "f`?j = k" using PermsD(4) [OF Perms_converse [OF f] b(2)] Perms_inverse(2) [OF f b(2)] by blast+
      have n: "coef(\<beta>,?j,i) \<noteq> C_bot" using c(1) [OF b(1) j(1)] b(4) unfolding j(2) by blast
      have w: "\<langle>nm(\<beta>)`?j,coef(\<beta>,?j,i)\<rangle> \<in> nm(\<alpha>)`i" unfolding nm_mem [OF i] using b(1) j(1) n by blast
      have 1: "act(aut(f),nm(\<beta>)`?j) = nm(\<beta>)`k" using step(2) [OF b(1), THEN bspec, OF j(1)] unfolding j(2) .
      have 2: "aut(f)`coef(\<beta>,?j,i) = coef(\<beta>,k,f`i)" using c(2) [OF b(1) j(1) n] unfolding j(2) .
      have "z = \<langle>act(aut(f),nm(\<beta>)`?j),aut(f)`coef(\<beta>,?j,i)\<rangle>" unfolding b(3) 1 2 ..
      then show "z \<in> act(aut(f),nm(\<alpha>)`i)" using act_pair_I [OF w, of "aut(f)"] by simp
    qed
  qed
qed

lemma nm_set:
  assumes \<alpha>: "Ord(\<alpha>)" and \<rho>: "\<rho> \<in> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat}"
  shows "\<rho> \<subseteq> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat} \<times> Q" "stabilizer(Gp,\<rho>) \<in> Flt"
proof -
  from \<rho> obtain \<beta> j where b: "\<beta> \<in> succ(\<alpha>)" "j \<in> nat" "\<rho> = nm(\<beta>)`j" by auto
  show "\<rho> \<subseteq> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat} \<times> Q" unfolding b(3) using nm_sub [OF \<alpha> b(1,2)] .
  have o: "Ord(\<beta>)" using Ord_succ [OF \<alpha>] b(1) by (rule Ord_in_Ord)
  show "stabilizer(Gp,\<rho>) \<in> Flt" unfolding b(3)
  proof (rule FltI)
    show "HOD_in(V,stabilizer(Gp,nm(\<beta>)`j))" unfolding stabilizer_def
      by (rule H.N_by, intro closure H.FN_const [OF Gp_H] H.FN_const [OF nm_H [OF o b(2)]])
    show "stabilizer(Gp,nm(\<beta>)`j) \<subseteq> Gp" unfolding stabilizer_def by blast
    show "automorphism_group(Q,Q_leq,C_top,stabilizer(Gp,nm(\<beta>)`j))"
      using Q_system nm_name [OF o b(2)] unfolding symmetric_system_in_def by (blast intro: stabilizer_is_group)
    show "{j} \<in> Fin(nat)" using b(2) by simp
    show "Fix({j}) \<subseteq> stabilizer(Gp,nm(\<beta>)`j)"
    proof
      fix a assume "a \<in> Fix({j})"
      then obtain f where f: "f \<in> Perms" "f`j = j" "a = aut(f)" unfolding Fix_def by blast
      then have "act(a,nm(\<beta>)`j) = nm(\<beta>)`j" using act_nm [OF f(1) o] b(2) by simp
      then show "a \<in> stabilizer(Gp,nm(\<beta>)`j)" unfolding stabilizer_def Gp_def using f(1,3) by blast
    qed
  qed
qed

lemma nm_HS: assumes \<alpha>: "Ord(\<alpha>)" and i: "i \<in> nat" shows "HS_name(Q,Gp,Flt,nm(\<alpha>)`i)"
  unfolding HS_name_def
proof (intro exI conjI ballI)
  show "nm(\<alpha>)`i \<in> {nm(fst(w))`snd(w). w \<in> succ(\<alpha>) \<times> nat}" by (rule RepFun_eqI [of _ _ "\<langle>\<alpha>,i\<rangle>"]) (use i in simp_all)
qed (rule nm_set [OF \<alpha>], assumption)+

text \<open>The name for \<open>X\<close>\<close>

definition X_name :: i
  where "X_name \<equiv> {\<langle>nm(\<eta>)`i,C_top\<rangle>. i \<in> nat}"

lemma X_name_H: "HOD_in(V,X_name)"
  unfolding X_name_def by (rule H.N_by, intro closure H.FN_const [OF H.N_Ord [OF \<eta>(1)]] H.FN_const [OF C_mem_H [OF C_closed(1)]])

lemma X_name_invariant: assumes a: "a \<in> Gp" shows "act(a,X_name) = X_name"
proof -
  from a obtain f where f: "f \<in> Perms" "a = aut(f)" unfolding Gp_def by blast
  have t: "aut(f)`C_top = C_top" by (rule automorphismD(4) [OF aut_automorphism [OF f(1)]])
  have "act(a,X_name) = {\<langle>act(aut(f),nm(\<eta>)`i),aut(f)`C_top\<rangle>. i \<in> nat}"
    unfolding f(2) X_name_def by (subst act_eq) (simp add: RepFun_twice)
  also have "\<dots> = {\<langle>nm(\<eta>)`(f`i),C_top\<rangle>. i \<in> nat}" unfolding t using act_nm [OF f(1) \<eta>(1)] by (intro RepFun_cong refl) simp
  also have "\<dots> = X_name" unfolding X_name_def
  proof (intro equalityI subsetI)
    fix x assume "x \<in> {\<langle>nm(\<eta>)`(f`i),C_top\<rangle>. i \<in> nat}"
    then show "x \<in> {\<langle>nm(\<eta>)`i,C_top\<rangle>. i \<in> nat}" using PermsD(4) [OF f(1)] by blast
  next
    fix x assume "x \<in> {\<langle>nm(\<eta>)`i,C_top\<rangle>. i \<in> nat}"
    then obtain k where k: "k \<in> nat" "x = \<langle>nm(\<eta>)`k,C_top\<rangle>" by blast
    have k': "converse(f)`k \<in> nat" by (rule PermsD(4) [OF Perms_converse [OF f(1)] k(1)])
    show "x \<in> {\<langle>nm(\<eta>)`(f`i),C_top\<rangle>. i \<in> nat}" by (rule RepFun_eqI [OF _ k']) (simp only: k(2) Perms_inverse(2) [OF f(1) k(1)])
  qed
  finally show ?thesis .
qed

lemma X_name_HS: "HS_name(Q,Gp,Flt,X_name)"
proof -
  let ?T = "{nm(fst(w))`snd(w). w \<in> succ(\<eta>) \<times> nat}"
  have "stabilizer(Gp,X_name) = Gp" unfolding stabilizer_def using X_name_invariant by blast
  moreover have "Gp \<in> Flt" using Q_system unfolding symmetric_system_in_def normal_filter_in_def by blast
  ultimately have s: "stabilizer(Gp,X_name) \<in> Flt" by simp
  have sub: "X_name \<subseteq> ?T \<times> Q"
  proof
    fix z assume "z \<in> X_name"
    then obtain i where i: "i \<in> nat" "z = \<langle>nm(\<eta>)`i,C_top\<rangle>" unfolding X_name_def by blast
    have "nm(\<eta>)`i \<in> ?T" by (rule RepFun_eqI [of _ _ "\<langle>\<eta>,i\<rangle>"]) (use i in simp_all)
    then show "z \<in> ?T \<times> Q" unfolding i(2) using C_top_Q by blast
  qed
  show ?thesis unfolding HS_name_def
  proof (intro exI conjI ballI)
    show "X_name \<in> cons(X_name,?T)" by simp
    fix \<rho> assume "\<rho> \<in> cons(X_name,?T)"
    then have "\<rho> = X_name \<or> \<rho> \<in> ?T" by blast
    then have "\<rho> \<subseteq> ?T \<times> Q \<and> stabilizer(Gp,\<rho>) \<in> Flt"
    proof
      assume "\<rho> = X_name" then show ?thesis using sub s by simp
    next
      assume "\<rho> \<in> ?T" then show ?thesis using nm_set [OF \<eta>(1)] by blast
    qed
    then show "\<rho> \<subseteq> cons(X_name,?T) \<times> Q" "stabilizer(Gp,\<rho>) \<in> Flt" by blast+
  qed
qed

end

end
