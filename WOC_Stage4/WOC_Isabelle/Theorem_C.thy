theory Theorem_C
  imports Proposition_6_2 Adjoining_a_Set Corollary_5_4
begin

text \<open>
  The first part of Theorem C of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433).

  Assume WOC in V. If \<open>M\<close> is an inner model of ZFC and \<open>X = V\<^bsub>\<gamma>+\<omega>\<^sub>1+1\<^esub>\<close> with \<open>\<gamma> \<ge> \<omega>\<^sub>1\<close>, then \<open>M(X)\<close> satisfies WOC, and it
  satisfies SVC with witness \<open>X\<close>. In particular, every set is an element of such a model \<open>HOD(X)\<close> with all the
  reals of V.

  In the proof, every element of a level of \<open>L(B)\<close>, for \<open>B = M\<^sub>\<alpha> \<union> {X}\<close>, is given by a code in \<open>M\<close> and one element of \<open>X\<close>.
  A code describes a finite tree of definitions, as in the paper. A well-order of the codes in \<open>M\<close> gives a
  surjection from \<open>\<eta> \<times> X\<close> in \<open>M(X)\<close>.
\<close>

section \<open>Codes\<close>

definition Dec_body :: "[i,i,i,i] \<Rightarrow> i"
  where "Dec_body(X,B,k,f) \<equiv> \<lambda>x\<in>X.
    if fst(k) = 0 then snd(k)
    else if fst(k) = 1 then x
    else if fst(k) = 2 then X
    else if fst(k) = 3 then B
    else if fst(k) = 4 then {z \<in> Lev(B, fst(snd(k))). fst(snd(snd(k))) \<in> formula \<and>
      sats(Lev(B, fst(snd(k))), fst(snd(snd(k))), Cons(z, f`snd(snd(snd(k)))`x))}
    else Cons(f`fst(snd(k))`(x``{0}), f`snd(snd(k))`(x``{1}))"

definition Dec :: "[i,i,i] \<Rightarrow> i"
  where "Dec(X,B,k) \<equiv> Vrec(k, \<lambda>k f. Dec_body(X,B,k,f))"

lemma comp_eclose: assumes "a \<in> eclose(k)" "0 \<in> eclose(k)" shows "fst(a) \<in> eclose(k)" "snd(a) \<in> eclose(k)"
proof -
  from pair_or_not [of a] have "fst(a) \<in> eclose(k) \<and> snd(a) \<in> eclose(k)"
  proof (elim disjE exE conjE)
    fix u v assume a: "a = \<langle>u,v\<rangle>"
    from pair_ecloseD [OF assms(1) [unfolded a]] show ?thesis unfolding a by simp
  next
    assume "fst(a) = 0" "snd(a) = 0" then show ?thesis using assms(2) by simp
  qed
  then show "fst(a) \<in> eclose(k)" "snd(a) \<in> eclose(k)" by blast+
qed

lemma zero_in_eclose: assumes k: "k \<noteq> 0" shows "0 \<in> eclose(k)"
proof -
  have "eclose(k) \<noteq> 0" using k arg_subset_eclose [of k] by blast
  with foundation [of "eclose(k)"] obtain x where x: "x \<in> eclose(k)" "\<forall>y\<in>x. y \<notin> eclose(k)" by blast
  have "x = 0"
  proof (rule equals0I)
    fix y assume y: "y \<in> x"
    with x(1) have "y \<in> eclose(k)" by (rule ecloseD)
    with x(2) y show False by blast
  qed
  with x(1) show ?thesis by simp
qed

lemma snd_in_eclose: assumes k: "fst(k) \<noteq> 0" shows "snd(k) \<in> eclose(k)" "0 \<in> eclose(k)"
proof -
  from pair_or_not [of k] k obtain u v where k: "k = \<langle>u,v\<rangle>" by blast
  show "snd(k) \<in> eclose(k)" unfolding k using snd_eclose by simp
  have "k \<noteq> 0" unfolding k by (rule Pair_not_0)
  then show "0 \<in> eclose(k)" by (rule zero_in_eclose)
qed

lemma parts_in_eclose:
  assumes k: "fst(k) \<noteq> 0"
  shows "fst(snd(k)) \<in> eclose(k)" "snd(snd(k)) \<in> eclose(k)" "snd(snd(snd(k))) \<in> eclose(k)"
proof -
  note 0 = snd_in_eclose [OF k]
  note 1 = comp_eclose [OF 0]
  show "fst(snd(k)) \<in> eclose(k)" "snd(snd(k)) \<in> eclose(k)" by (rule 1)+
  show "snd(snd(snd(k))) \<in> eclose(k)" by (rule comp_eclose(2) [OF 1(2) 0(2)])
qed

lemma Dec_body_cong:
  assumes "\<And>l. l \<in> eclose(k) \<Longrightarrow> f`l = g`l" shows "Dec_body(X,B,k,f) = Dec_body(X,B,k,g)"
proof (cases "fst(k) = 0")
  case True then show ?thesis unfolding Dec_body_def by simp
next
  case False
  note p = parts_in_eclose [OF False]
  show ?thesis unfolding Dec_body_def assms [OF p(1)] assms [OF p(2)] assms [OF p(3)] ..
qed

lemma Dec_rec: "Dec(X,B,k) = Dec_body(X,B,k, \<lambda>l\<in>eclose(k). Dec(X,B,l))"
proof -
  have "Dec(X,B,k) = Dec_body(X,B,k, \<lambda>l\<in>Vset(rank(k)). Dec(X,B,l))" unfolding Dec_def by (rule Vrec)
  also have "\<dots> = Dec_body(X,B,k, \<lambda>l\<in>eclose(k). Dec(X,B,l))"
  proof (rule Dec_body_cong)
    fix l assume l: "l \<in> eclose(k)"
    then have "rank(l) < rank(k)" by (rule eclose_rank_lt)
    then have "l \<in> Vset(rank(k))" by (rule VsetI)
    with l show "(\<lambda>l\<in>Vset(rank(k)). Dec(X,B,l))`l = (\<lambda>l\<in>eclose(k). Dec(X,B,l))`l" by simp
  qed
  finally show ?thesis .
qed

context inner
begin

lemma FN_Dec [closure]:
  assumes x: "FN(N,F)" and b: "FN(N,G)" and k: "FN(N,K)" shows "FN(N, \<lambda>e. Dec(F(e),G(e),K(e)))"
proof -
  let ?G = "\<lambda>k e. Dec(fst(e),snd(e),k)" and ?H = "\<lambda>k f e. Dec_body(fst(e),snd(e),k,f)"
  have "FN(N, \<lambda>d. ?G(fst(d),snd(d)))"
  proof (rule eclose_recursion [of ?H ?G])
    show "FN(N, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" unfolding Dec_body_def by (intro closure)
    show "?G(k,e) = ?H(k, \<lambda>l\<in>eclose(k). ?G(l,e), e)" for k e by (rule Dec_rec)
  qed
  from FN_app2 [OF this k FN_Pair [OF x b]] show ?thesis by simp
qed

end

section \<open>Every element of a level has a code\<close>

definition coded :: "[i \<Rightarrow> o, i, i, i] \<Rightarrow> o"
  where "coded(M,X,B,y) \<equiv> \<exists>k. M(k) \<and> (\<exists>x\<in>X. Dec(X,B,k)`x = y)"

lemma Dec_values:
  assumes x: "x \<in> X"
  shows "Dec(X,B,\<langle>0,m\<rangle>)`x = m" "Dec(X,B,\<langle>1,0\<rangle>)`x = x" "Dec(X,B,\<langle>2,0\<rangle>)`x = X" "Dec(X,B,\<langle>3,0\<rangle>)`x = B"
    "p \<in> formula \<Longrightarrow> Dec(X,B,\<langle>4,\<langle>\<beta>,\<langle>p,l\<rangle>\<rangle>\<rangle>)`x = {z \<in> Lev(B,\<beta>). sats(Lev(B,\<beta>), p, Cons(z, Dec(X,B,l)`x))}"
    "Dec(X,B,\<langle>succ(4),\<langle>k,l\<rangle>\<rangle>)`x = Cons(Dec(X,B,k)`(x``{0}), Dec(X,B,l)`(x``{1}))"
proof -
  show "Dec(X,B,\<langle>0,m\<rangle>)`x = m" "Dec(X,B,\<langle>1,0\<rangle>)`x = x" "Dec(X,B,\<langle>2,0\<rangle>)`x = X" "Dec(X,B,\<langle>3,0\<rangle>)`x = B"
    by (subst Dec_rec, simp add: Dec_body_def x)+
  let ?k = "\<langle>4,\<langle>\<beta>,\<langle>p,l\<rangle>\<rangle>\<rangle>"
  have "fst(?k) \<noteq> 0" by simp
  from parts_in_eclose(3) [OF this] have l: "l \<in> eclose(?k)" by simp
  show "Dec(X,B,?k)`x = {z \<in> Lev(B,\<beta>). sats(Lev(B,\<beta>), p, Cons(z, Dec(X,B,l)`x))}" if "p \<in> formula"
    by (subst Dec_rec) (simp add: Dec_body_def x l that)
  let ?k = "\<langle>succ(4),\<langle>k,l\<rangle>\<rangle>"
  have "fst(?k) \<noteq> 0" by simp
  from parts_in_eclose(1,2) [OF this] have kl: "k \<in> eclose(?k)" "l \<in> eclose(?k)" by simp_all
  show "Dec(X,B,?k)`x = Cons(Dec(X,B,k)`(x``{0}), Dec(X,B,l)`(x``{1}))"
    by (subst Dec_rec) (simp add: Dec_body_def x kl)
qed

text \<open>Two elements of \<open>X\<close> are put together into one, as in the paper.\<close>

definition join :: "[i,i] \<Rightarrow> i"
  where "join(x,y) \<equiv> {0} \<times> x \<union> {1} \<times> y"

lemma join_parts: "join(x,y)``{0} = x" "join(x,y)``{1} = y"
  unfolding join_def by auto

locale coding =
  fixes M :: "i \<Rightarrow> o" and X :: i
  assumes M: "inner_model(M)" and X: "Transset(X)" "0 \<in> X"
    and join: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow> join(x,y) \<in> X"

sublocale coding \<subseteq> inner M
  using M by unfold_locales

context coding
begin

lemma coded_I: "M(k) \<Longrightarrow> x \<in> X \<Longrightarrow> Dec(X,B,k)`x = y \<Longrightarrow> coded(M,X,B,y)"
  unfolding coded_def by blast

lemma coded_M: assumes "M(y)" shows "coded(M,X,B,y)"
  by (rule coded_I [OF _ X(2) Dec_values(1) [OF X(2)]]) (rule N_by, intro closure FN_const [OF assms])

lemma coded_X: assumes x: "x \<in> X" shows "coded(M,X,B,x)"
  by (rule coded_I [OF _ x Dec_values(2) [OF x]]) (rule N_by, intro closure)

lemma coded_X': "coded(M,X,B,X)"
  by (rule coded_I [OF _ X(2) Dec_values(3) [OF X(2)]]) (rule N_by, intro closure)

lemma coded_B: "coded(M,X,B,B)"
  by (rule coded_I [OF _ X(2) Dec_values(4) [OF X(2)]]) (rule N_by, intro closure)

lemma coded_Cons: assumes "coded(M,X,B,a)" "coded(M,X,B,l)" shows "coded(M,X,B,Cons(a,l))"
proof -
  from assms obtain k x k' x' where k: "M(k)" "x \<in> X" "Dec(X,B,k)`x = a" and k': "M(k')" "x' \<in> X" "Dec(X,B,k')`x' = l"
    unfolding coded_def by blast
  note j = join [OF k(2) k'(2)]
  show ?thesis
  proof (rule coded_I [OF _ j])
    show "M(\<langle>succ(4),\<langle>k,k'\<rangle>\<rangle>)" by (rule N_by, intro closure FN_const [OF k(1)] FN_const [OF k'(1)])
    show "Dec(X,B,\<langle>succ(4),\<langle>k,k'\<rangle>\<rangle>)`join(x,x') = Cons(a,l)"
      unfolding Dec_values(6) [OF j] join_parts k(3) k'(3) ..
  qed
qed

lemma coded_list: assumes l: "l \<in> list(A)" and A: "\<And>a. a \<in> A \<Longrightarrow> coded(M,X,B,a)" shows "coded(M,X,B,l)"
  using l
proof (induct set: list)
  case Nil show ?case by (rule coded_M) (rule N_by, intro closure)
next
  case (Cons a l) then show ?case using A by (intro coded_Cons)
qed

lemma coded_level:
  assumes \<alpha>: "Ord(\<alpha>)" and \<beta>: "Ord(\<beta>)" and y: "y \<in> Lev(Seg(M,\<alpha>) \<union> {X}, \<beta>)" shows "coded(M,X,Seg(M,\<alpha>) \<union> {X},y)"
proof -
  let ?B = "Seg(M,\<alpha>) \<union> {X}"
  have "\<forall>y\<in>Lev(?B,\<beta>). coded(M,X,?B,y)"
    using \<beta>
  proof (rule trans_induct [where P = "\<lambda>\<beta>. \<forall>y\<in>Lev(?B,\<beta>). coded(M,X,?B,y)"])
    fix \<beta> assume \<beta>: "Ord(\<beta>)" and h: "\<And>\<gamma>. \<gamma> \<in> \<beta> \<Longrightarrow> \<forall>y\<in>Lev(?B,\<gamma>). coded(M,X,?B,y)"
    show "\<forall>y\<in>Lev(?B,\<beta>). coded(M,X,?B,y)"
    proof
      fix y assume "y \<in> Lev(?B,\<beta>)"
      then have "y \<in> eclose({?B}) \<or> (\<exists>\<gamma>\<in>\<beta>. y \<in> DPow'(Lev(?B,\<gamma>)))" unfolding Lev_eq' [of ?B \<beta>] by blast
      then show "coded(M,X,?B,y)"
      proof
        have M: "transitive_class(M)" using M unfolding inner_model_def by blast
        have "Transset({?B} \<union> (Seg(M,\<alpha>) \<union> ({X} \<union> X)))"
          using Seg_Transset [OF M, of \<alpha>] X(1) unfolding Transset_def by blast
        moreover have "{?B} \<subseteq> {?B} \<union> (Seg(M,\<alpha>) \<union> ({X} \<union> X))" by blast
        ultimately have e: "eclose({?B}) \<subseteq> {?B} \<union> (Seg(M,\<alpha>) \<union> ({X} \<union> X))" by (rule eclose_least)
        assume "y \<in> eclose({?B})"
        with e have "y = ?B \<or> M(y) \<or> y = X \<or> y \<in> X" unfolding Seg_def by blast
        then show ?thesis using coded_M coded_X coded_X' coded_B by blast
      next
        assume "\<exists>\<gamma>\<in>\<beta>. y \<in> DPow'(Lev(?B,\<gamma>))"
        then obtain \<gamma> v p where \<gamma>: "\<gamma> \<in> \<beta>" and v: "v \<in> list(Lev(?B,\<gamma>))" and p: "p \<in> formula"
          and y: "y = {z\<in>Lev(?B,\<gamma>). sats(Lev(?B,\<gamma>), p, Cons(z,v))}" unfolding DPow'_def by blast
        from v bspec [OF h [OF \<gamma>]] have "coded(M,X,?B,v)" by (rule coded_list)
        then obtain k x where k: "M(k)" "x \<in> X" "Dec(X,?B,k)`x = v" unfolding coded_def by blast
        have \<gamma>': "M(\<gamma>)" using Ord_in_Ord [OF \<beta> \<gamma>] by (rule N_Ord)
        show ?thesis
        proof (rule coded_I [OF _ k(2)])
          show "M(\<langle>4,\<langle>\<gamma>,\<langle>p,k\<rangle>\<rangle>\<rangle>)" by (rule N_by, intro closure FN_const [OF \<gamma>'] FN_const [OF formula_N [OF p]] FN_const [OF k(1)])
          show "Dec(X,?B,\<langle>4,\<langle>\<gamma>,\<langle>p,k\<rangle>\<rangle>\<rangle>)`x = y" unfolding Dec_values(5) [OF k(2) p] k(3) y ..
        qed
      qed
    qed
  qed
  then show ?thesis using y by blast
qed

end

section \<open>SVC in \<open>M(X)\<close>\<close>

text \<open>The axiom of choice in the class \<open>M\<close>, as the well-ordering theorem\<close>

definition AC_in :: "(i \<Rightarrow> o) \<Rightarrow> o"
  where "AC_in(M) \<equiv> \<forall>A. M(A) \<longrightarrow> (\<exists>r. M(r) \<and> well_ord(A,r))"

theorem (in coding) SVC_in_Adjoin:
  assumes ac: "AC_in(M)" shows "SVC_in(Adjoin(M,X), X)"
  unfolding SVC_in_def
proof (intro allI impI, elim conjE)
  let ?N = "Adjoin(M,X)"
  fix a assume a: "?N(a)" "a \<noteq> 0"
  interpret N: inner ?N by unfold_locales (rule Adjoin_inner_model [OF M])
  have MN: "?N(z)" if "M(z)" for z using that by (rule Adjoin_extends)
  from a(1) obtain \<alpha> \<beta> where \<alpha>\<beta>: "Ord(\<alpha>)" "Ord(\<beta>)" and aL: "a \<in> Lev(Seg(M,\<alpha>) \<union> {X}, \<beta>)"
    unfolding Adjoin_def L_from_def by blast
  let ?B = "Seg(M,\<alpha>) \<union> {X}"
  have NX: "?N(X)" by (rule Adjoin_new)
  have NB: "?N(?B)" by (rule N.N_by, intro closure N.FN_const [OF MN [OF N_Seg [OF \<alpha>\<beta>(1)]]] N.FN_const [OF NX])
  have aL': "a \<subseteq> Lev(?B,\<beta>)" using aL Lev_Transset [of ?B \<beta>] unfolding Transset_def by blast
  let ?P = "\<lambda>y k. M(k) \<and> (\<exists>x\<in>X. Dec(X,?B,k)`x = y)"
  have "\<exists>k. ?P(y,k)" if "y \<in> a" for y
    using coded_level [OF \<alpha>\<beta> subsetD [OF aL' that]] unfolding coded_def .
  from collection [of a ?P, OF this] obtain C where C: "\<forall>y\<in>a. \<exists>k\<in>C. ?P(y,k)" by blast
  let ?\<zeta> = "succ(rank(C))"
  let ?K = "Seg(M,?\<zeta>)"
  have \<zeta>: "Ord(?\<zeta>)" by simp
  have K: "M(?K)" using \<zeta> by (rule N_Seg)
  with ac obtain r where r: "M(r)" "well_ord(?K,r)" unfolding AC_in_def by blast
  let ?\<eta> = "ordertype(?K,r)" and ?g = "converse(ordermap(?K,r))"
  have \<eta>: "Ord(?\<eta>)" using r(2) by (rule Ord_ordertype)
  have g: "?g \<in> bij(?\<eta>,?K)" using ordermap_bij [OF r(2)] by (rule bij_converse_bij)
  have "M(ordermap(?K,r))"
    by (rule N_by, rule FN_ordermap [OF FN_const [OF K] FN_const [OF r(1)] r(2)])
  then have "M(?g)" by (rule goedel(8)) (rule N_0)
  then have Ng: "?N(?g)" by (rule MN)
  from a(2) obtain b where b: "b \<in> a" by blast
  have Nb: "?N(b)" by (rule N.mem_N [OF b a(1)])
  let ?F = "\<lambda>p\<in>?\<eta> \<times> X. if Dec(X,?B,?g`fst(p))`snd(p) \<in> a then Dec(X,?B,?g`fst(p))`snd(p) else b"
  have "?N(?F)"
    by (rule N.N_by, intro closure N.FN_const [OF Ng] N.FN_const [OF NB] N.FN_const [OF NX] N.FN_const [OF a(1)]
        N.FN_const [OF Nb] N.FN_const [OF N.N_Ord [OF \<eta>]])
  moreover have "?F \<in> surj(?\<eta> \<times> X, a)" unfolding surj_def
  proof (intro CollectI ballI)
    show "?F \<in> ?\<eta> \<times> X \<rightarrow> a" using b by (auto intro!: lam_type)
    fix y assume y: "y \<in> a"
    with C obtain k x where k: "k \<in> C" "M(k)" and x: "x \<in> X" "Dec(X,?B,k)`x = y" by blast
    have "k \<in> ?K" unfolding Seg_iff [OF \<zeta>] using k rank_lt [OF k(1)] by (auto dest: ltD)
    with g obtain \<xi> where \<xi>: "\<xi> \<in> ?\<eta>" "?g`\<xi> = k" using bij_is_surj [OF g] unfolding surj_def by blast
    have "\<langle>\<xi>,x\<rangle> \<in> ?\<eta> \<times> X" using \<xi>(1) x(1) by blast
    moreover have "?F`\<langle>\<xi>,x\<rangle> = y" using \<xi> x y by simp
    ultimately show "\<exists>p\<in>?\<eta> \<times> X. ?F`p = y" by blast
  qed
  ultimately show "\<exists>\<eta> f. Ord(\<eta>) \<and> ?N(f) \<and> f \<in> surj(\<eta> \<times> X, a)" using \<eta> by blast
qed

section \<open>Theorem C, first part\<close>

lemma VV_coding:
  assumes M: "inner_model(M)" and \<gamma>: "Ord(\<gamma>)" shows "coding(M, VV(\<gamma>))"
proof
  let ?\<delta> = "\<gamma> ++ csucc(\<omega>)"
  have lim: "Limit(?\<delta>)"
    using \<gamma> InfCard_is_Limit [OF InfCard_csucc [OF InfCard_nat]] by (rule oadd_LimitI)
  have \<delta>: "Ord(?\<delta>)" using lim by (rule Limit_is_Ord)
  have VV: "VV(\<gamma>) = Pow(Vset(?\<delta>))" unfolding VV_def by (rule Vset_succ)
  show "inner_model(M)" by (rule M)
  show "Transset(VV(\<gamma>))" unfolding VV_def by (rule Transset_Vset)
  show "0 \<in> VV(\<gamma>)" unfolding VV by blast
  fix x y assume "x \<in> VV(\<gamma>)" "y \<in> VV(\<gamma>)"
  then have xy: "x \<subseteq> Vset(?\<delta>)" "y \<subseteq> Vset(?\<delta>)" unfolding VV by blast+
  have 0: "0 \<in> Vset(?\<delta>)" and 1: "1 \<in> Vset(?\<delta>)"
    using lim ordinals_in_Vset [OF \<delta>] Limit_has_0 [OF lim] Limit_has_1 [OF lim] by (blast dest: ltD)+
  show "join(x,y) \<in> VV(\<gamma>)" unfolding VV join_def
    using xy 0 1 Pair_in_VLimit [OF _ _ lim] by blast
qed

theorem Theorem_C:
  assumes woc: "WOC" and M: "inner_model(M)" and ac: "AC_in(M)" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>"
  shows "WOC_in(Adjoin(M,VV(\<gamma>)))" "SVC_in(Adjoin(M,VV(\<gamma>)), VV(\<gamma>))"
proof -
  interpret coding M "VV(\<gamma>)" using M le_Ord2 [OF \<gamma>] by (rule VV_coding)
  show svc: "SVC_in(Adjoin(M,VV(\<gamma>)), VV(\<gamma>))" using ac by (rule SVC_in_Adjoin)
  show "WOC_in(Adjoin(M,VV(\<gamma>)))"
    using woc Adjoin_inner_model [OF M] \<gamma> Adjoin_new svc by (rule Proposition_6_2)
qed

section \<open>HOD is an inner model of ZFC\<close>

lemma OD_formula: assumes "q \<in> formula" shows "OD([p], q)"
  using assms
proof (induct set: formula)
  case (Member i j)
  have i: "OD([p],i)" "OD([p],j)" using Member by (auto intro: OD_ordinal nat_into_Ord)
  show ?case by (rule OD_closed2 [of "\<lambda>i j. Member(i,j)", OF _ i], unfold formula.con_defs, intro defn)
next
  case (Equal i j)
  have i: "OD([p],i)" "OD([p],j)" using Equal by (auto intro: OD_ordinal nat_into_Ord)
  show ?case by (rule OD_closed2 [of "\<lambda>i j. Equal(i,j)", OF _ i], unfold formula.con_defs, intro defn)
next
  case (Nand q r)
  show ?case by (rule OD_closed2 [of "\<lambda>i j. Nand(i,j)", OF _ Nand(2,4)], unfold formula.con_defs, intro defn)
next
  case (Forall q)
  show ?case by (rule OD_closed1 [of "\<lambda>i. Forall(i)", OF _ Forall(2)], unfold formula.con_defs, intro defn)
qed

lemma OD_list: assumes "l \<in> list(A)" "\<And>a. a \<in> A \<Longrightarrow> OD([p],a)" shows "OD([p],l)"
  using assms(1)
proof (induct set: list)
  case Nil show ?case by (rule OD_closed1 [of "\<lambda>x. []", OF _ OD_param]) (intro defn)
next
  case (Cons a l)
  show ?case by (rule OD_closed2 [of "\<lambda>a l. Cons(a,l)", OF _ assms(2) [OF Cons(1)] Cons(3)]) (intro defn)
qed

lemma HOD_Seg: assumes \<alpha>: "Ord(\<alpha>)" shows "HOD([p], Seg(HOD([p]),\<alpha>))"
proof (rule HOD_I)
  show "OD([p], Seg(HOD([p]),\<alpha>))" unfolding Seg_def
    by (rule OD_closed2 [of "\<lambda>p \<alpha>. {x\<in>Vset(\<alpha>). HOD([p],x)}", OF _ OD_param OD_ordinal [OF \<alpha>]]) (intro defn)
  show "HOD([p],y)" if "y \<in> Seg(HOD([p]),\<alpha>)" for y using that unfolding Seg_def by simp
qed

theorem HOD_inner_model: "inner_model(HOD([p]))"
proof (rule inner_model_I)
  show "HOD([p],y)" if "HOD([p],x)" "y \<in> x" for x y using that by (rule HOD_mem)
next
  fix A assume A: "\<And>x. x \<in> A \<Longrightarrow> HOD([p],x)"
  let ?\<alpha> = "succ(rank(A))"
  let ?Y = "Seg(HOD([p]), ?\<alpha>)"
  have \<alpha>: "Ord(?\<alpha>)" by simp
  have Y: "HOD([p],?Y)" using \<alpha> by (rule HOD_Seg)
  have "Transset(?Y)" using Seg_Transset [of "HOD([p])" ?\<alpha>] HOD_mem unfolding transitive_class_def by blast
  moreover have "A \<subseteq> ?Y"
  proof
    fix x assume x: "x \<in> A"
    then have "rank(x) \<in> ?\<alpha>" using rank_lt [OF x] by (auto dest: ltD)
    then show "x \<in> ?Y" unfolding Seg_iff [OF \<alpha>] using A [OF x] by blast
  qed
  moreover have "\<forall>Z\<in>DPow'(?Y). HOD([p],Z)"
  proof
    fix Z assume "Z \<in> DPow'(?Y)"
    then obtain v q where v: "v \<in> list(?Y)" and q: "q \<in> formula" and Z: "Z = {z\<in>?Y. sats(?Y,q,Cons(z,v))}"
      unfolding DPow'_def by blast
    have m: "HOD([p],y)" if "y \<in> ?Y" for y using that unfolding Seg_def by simp
    show "HOD([p],Z)"
    proof (rule HOD_I)
      show "HOD([p],y)" if "y \<in> Z" for y using that m unfolding Z by blast
      have v: "OD([p],v)" using v by (rule OD_list) (rule HOD_OD [OF m])
      show "OD([p],Z)" unfolding Z
        by (rule OD_closed3 [of "\<lambda>Y q v. {z\<in>Y. sats(Y,q,Cons(z,v))}", OF _ HOD_OD [OF Y] OD_formula [OF q] v])
          (intro defn)
    qed
  qed
  ultimately show "\<exists>Y. HOD([p],Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). HOD([p],Z))" using Y by blast
qed

theorem HOD_choice: "AC_in(HOD([p]))"
  unfolding AC_in_def
proof (intro allI impI)
  fix A assume A: "HOD([p],A)"
  let ?r = "OD_order([p],A)"
  have w: "well_ord(A,?r)" using HOD_OD [OF HOD_mem [OF A]] by (intro OD_order_wo ballI)
  have "HOD([p],?r)"
  proof (rule HOD_I)
    show "OD([p],?r)" by (rule OD_closed2 [of "\<lambda>p A. OD_order([p],A)", OF _ OD_param HOD_OD [OF A]]) (intro defn)
    fix z assume "z \<in> ?r"
    then obtain x y where z: "z = \<langle>x,y\<rangle>" "x \<in> A" "y \<in> A" unfolding OD_order_def rvimage_def by blast
    show "HOD([p],z)" unfolding z(1) using HOD_mem [OF A z(2)] HOD_mem [OF A z(3)] by (rule HOD_Pair)
  qed
  with w show "\<exists>r. HOD([p],r) \<and> well_ord(A,r)" by blast
qed

theorem HOD_model: "inner_model(HOD([]))" "AC_in(HOD([]))"
proof -
  show "inner_model(HOD([]))" using HOD_inner_model [of 0]
    unfolding inner_model_def transitive_class_def almost_universal_def Goedel_closed_def HOD_no_param .
  show "AC_in(HOD([]))" using HOD_choice [of 0] unfolding AC_in_def HOD_no_param .
qed

section \<open>Theorem C for HOD\<close>

text \<open>Every set \<open>a\<close> is an element of \<open>V\<^bsub>\<gamma>+\<omega>\<^sub>1+1\<^esub>\<close> for some \<open>\<gamma> \<ge> \<omega>\<^sub>1\<close>.\<close>

lemma large_VV: "\<exists>\<gamma>. csucc(\<omega>) \<le> \<gamma> \<and> a \<in> VV(\<gamma>)"
proof -
  have o: "Ord(csucc(\<omega>))" using InfCard_is_Limit [OF InfCard_csucc [OF InfCard_nat]] by (rule Limit_is_Ord)
  let ?\<gamma> = "csucc(\<omega>) \<union> rank(a)"
  have \<gamma>: "Ord(?\<gamma>)" using o by simp
  have "rank(a) \<le> ?\<gamma>" using o by (intro Un_upper2_le) simp_all
  also have "?\<gamma> \<le> ?\<gamma> ++ csucc(\<omega>)" using \<gamma> by (rule oadd_le_self)
  finally have "rank(a) < succ(?\<gamma> ++ csucc(\<omega>))" .
  then have "a \<in> VV(?\<gamma>)" unfolding VV_def by (rule VsetI)
  moreover have "csucc(\<omega>) \<le> ?\<gamma>" using o by (intro Un_upper1_le) simp_all
  ultimately show ?thesis by blast
qed

theorem Theorem_C_HOD:
  assumes woc: "WOC" and \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and a: "a \<in> VV(\<gamma>)"
  shows "inner_model(Adjoin(HOD([]),VV(\<gamma>)))" "Adjoin(HOD([]),VV(\<gamma>),a)" "f \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> Adjoin(HOD([]),VV(\<gamma>),f)"
    "WOC_in(Adjoin(HOD([]),VV(\<gamma>)))" "SVC_in(Adjoin(HOD([]),VV(\<gamma>)), VV(\<gamma>))"
proof -
  let ?N = "Adjoin(HOD([]),VV(\<gamma>))"
  show N: "inner_model(?N)" using HOD_model(1) by (rule Adjoin_inner_model)
  interpret inner ?N using N by unfold_locales
  show "?N(a)" using a Adjoin_new by (rule mem_N)
  show "WOC_in(?N)" "SVC_in(?N, VV(\<gamma>))" using woc HOD_model \<gamma> by (rule Theorem_C)+
  show "?N(f)" if f: "f \<in> \<omega> \<rightarrow> \<omega>"
  proof (rule mem_N [OF _ Adjoin_new])
    interpret coding "HOD([])" "VV(\<gamma>)" using HOD_model(1) le_Ord2 [OF \<gamma>] by (rule VV_coding)
    have "\<omega> \<le> csucc(\<omega>)" using lt_csucc [OF Ord_nat] by (rule leI)
    also have "csucc(\<omega>) \<le> \<gamma>" by (rule \<gamma>)
    also have "\<gamma> \<le> \<gamma> ++ csucc(\<omega>)" using le_Ord2 [OF \<gamma>] by (rule oadd_le_self)
    finally have "\<omega> \<le> \<gamma> ++ csucc(\<omega>)" .
    then have "Vset(\<omega>) \<subseteq> Vset(\<gamma> ++ csucc(\<omega>))" by (intro Vfrom_mono subset_refl le_imp_subset)
    moreover have "f \<subseteq> Vset(\<omega>)"
    proof
      fix z assume "z \<in> f"
      with fun_is_rel [OF f] obtain m n where z: "z = \<langle>m,n\<rangle>" "m \<in> \<omega>" "n \<in> \<omega>" by blast
      have "m \<in> Vset(\<omega>)" "n \<in> Vset(\<omega>)" using z(2,3) ordinals_in_Vset [OF Ord_nat] by blast+
      then show "z \<in> Vset(\<omega>)" unfolding z(1) using Limit_nat by (rule Pair_in_VLimit)
    qed
    ultimately show "f \<in> VV(\<gamma>)" unfolding VV_def Vset_succ by blast
  qed
qed

end
