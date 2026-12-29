theory Theorem_D
  imports Uniform_Filter
begin

text \<open>
  Theorem D.

  One symmetric system and one name in \<open>H = HOD(V)\<close> work for all nonempty transitive \<open>X \<subseteq> V_\<eta>\<close>. For each \<open>X\<close> a generic
  filter over \<open>H(X)\<close> gives a witnessing filter. A single generic filter over \<open>V\<close> gives a family of witnessing
  filters for all \<open>X\<close> simultaneously.
\<close>

section \<open>Projections of a generic enumeration of \<open>V_\<eta>\<close>\<close>

text \<open>\<open>retract(X,x)\<close> is \<open>x\<close> if \<open>x \<in> X\<close>, and \<open>0\<close> otherwise. \<open>proj(X,q)\<close> is the composition of this function with \<open>q\<close>.\<close>

definition retract :: "[i,i] \<Rightarrow> i"
  where "retract(X,x) \<equiv> if x \<in> X then x else 0"

definition proj :: "[i,i] \<Rightarrow> i"
  where "proj(X,q) \<equiv> {\<langle>fst(z),retract(X,snd(z))\<rangle>. z \<in> q}"

lemma (in amenable) FN_proj [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> FNK(N,K, \<lambda>e. proj(A(e),B(e)))"
  by (rule FN_app2 [of proj], unfold proj_def retract_def, intro closure)

lemma transitive_0: assumes X: "Transset(X)" "X \<noteq> 0" shows "0 \<in> X"
proof -
  from foundation [of X] X(2) obtain x where x: "x \<in> X" "\<forall>y\<in>x. y \<notin> X" by blast
  then have "x = 0" using X(1) unfolding Transset_def by blast
  then show ?thesis using x(1) by simp
qed

lemma proj_mem: assumes q: "q \<subseteq> nat \<times> W" shows "\<langle>i,x\<rangle> \<in> proj(X,q) \<longleftrightarrow> (\<exists>w. \<langle>i,w\<rangle> \<in> q \<and> x = retract(X,w))"
proof
  assume "\<langle>i,x\<rangle> \<in> proj(X,q)"
  then obtain z where z: "z \<in> q" "i = fst(z)" "x = retract(X,snd(z))" unfolding proj_def by blast
  from z(1) q obtain j w where "z = \<langle>j,w\<rangle>" by blast
  with z show "\<exists>w. \<langle>i,w\<rangle> \<in> q \<and> x = retract(X,w)" by auto
next
  assume "\<exists>w. \<langle>i,w\<rangle> \<in> q \<and> x = retract(X,w)"
  then obtain w where w: "\<langle>i,w\<rangle> \<in> q" "x = retract(X,w)" by blast
  show "\<langle>i,x\<rangle> \<in> proj(X,q)" unfolding proj_def by (rule RepFun_eqI [of _ _ "\<langle>i,w\<rangle>"]) (use w in simp_all)
qed

lemma proj_mono: "p \<subseteq> q \<Longrightarrow> proj(X,p) \<subseteq> proj(X,q)"
  unfolding proj_def by blast

lemma proj_Fn: assumes X: "0 \<in> X" and q: "q \<in> Fn(W)" shows "proj(X,q) \<in> Fn(X)"
  unfolding Fn_def
proof (rule CollectI)
  have r: "retract(X,x) \<in> X" for x unfolding retract_def using X by simp
  have "b \<in> Fin(nat \<times> W) \<Longrightarrow> proj(X,b) \<in> Fin(nat \<times> X)" for b
  proof (induct set: Fin)
    case 0 show ?case unfolding proj_def by simp
  next
    case (cons a b)
    have "proj(X,cons(a,b)) = cons(\<langle>fst(a),retract(X,snd(a))\<rangle>,proj(X,b))" unfolding proj_def by simp
    moreover have "\<langle>fst(a),retract(X,snd(a))\<rangle> \<in> nat \<times> X" using cons(1) r by auto
    ultimately show ?case using cons(4) by simp
  qed
  then show "proj(X,q) \<in> Fin(nat \<times> X)" using FnD(3) [OF q] .
  note m = proj_mem [OF FnD(1) [OF q]]
  show "function(proj(X,q))" unfolding function_def
  proof (intro allI impI)
    fix i x y assume "\<langle>i,x\<rangle> \<in> proj(X,q)" "\<langle>i,y\<rangle> \<in> proj(X,q)"
    then obtain v w where v: "\<langle>i,v\<rangle> \<in> q" "x = retract(X,v)" and w: "\<langle>i,w\<rangle> \<in> q" "y = retract(X,w)" unfolding m by blast
    have "v = w" using FnD(2) [OF q] v(1) w(1) by (rule function_eq)
    then show "x = y" using v(2) w(2) by simp
  qed
qed

text \<open>An extension of the projection of \<open>q\<close> is the projection of an extension of \<open>q\<close>.\<close>

lemma proj_lift:
  assumes X: "0 \<in> X" "X \<subseteq> W" and q: "q \<in> Fn(W)" and d: "d \<in> Fn(X)" "proj(X,q) \<subseteq> d"
  shows "\<exists>r\<in>Fn(W). q \<subseteq> r \<and> proj(X,r) = d"
proof
  let ?d = "{z\<in>d. fst(z) \<notin> domain(q)}"
  let ?r = "q \<union> ?d"
  have dW: "d \<in> Fn(W)" using Fn_mono [OF X(2)] d(1) by blast
  have dd: "?d \<subseteq> d" by blast
  show r: "?r \<in> Fn(W)" unfolding Fn_def
  proof (rule CollectI)
    show "?r \<in> Fin(nat \<times> W)" using FnD(3) [OF q] Fin_subset [OF dd FnD(3) [OF dW]] by simp
    show "function(?r)" unfolding function_def
    proof (intro allI impI)
      fix i x y assume h: "\<langle>i,x\<rangle> \<in> ?r" "\<langle>i,y\<rangle> \<in> ?r"
      show "x = y"
      proof (cases "i \<in> domain(q)")
        case True
        then have "\<langle>i,x\<rangle> \<in> q" "\<langle>i,y\<rangle> \<in> q" using h by auto
        then show ?thesis by (rule function_eq [OF FnD(2) [OF q]])
      next
        case False
        then have "\<langle>i,x\<rangle> \<in> d" "\<langle>i,y\<rangle> \<in> d" using h by blast+
        then show ?thesis by (rule function_eq [OF FnD(2) [OF dW]])
      qed
    qed
  qed
  note m = proj_mem [OF FnD(1) [OF r]] and mq = proj_mem [OF FnD(1) [OF q]]
  have "\<langle>i,x\<rangle> \<in> proj(X,?r) \<longleftrightarrow> \<langle>i,x\<rangle> \<in> d" for i x
  proof
    assume "\<langle>i,x\<rangle> \<in> proj(X,?r)"
    then obtain w where w: "\<langle>i,w\<rangle> \<in> ?r" "x = retract(X,w)" unfolding m by blast
    then have "\<langle>i,w\<rangle> \<in> q \<or> \<langle>i,w\<rangle> \<in> d" by blast
    then show "\<langle>i,x\<rangle> \<in> d"
    proof
      assume "\<langle>i,w\<rangle> \<in> q" then show ?thesis using w(2) d(2) mq by blast
    next
      assume i: "\<langle>i,w\<rangle> \<in> d"
      then have "w \<in> X" using Fn_pair [OF d(1)] by blast
      then show ?thesis using i w(2) unfolding retract_def by simp
    qed
  next
    assume i: "\<langle>i,x\<rangle> \<in> d"
    then have x: "x \<in> X" using Fn_pair [OF d(1)] by blast
    show "\<langle>i,x\<rangle> \<in> proj(X,?r)"
    proof (cases "i \<in> domain(q)")
      case True
      then obtain w where w: "\<langle>i,w\<rangle> \<in> q" by blast
      then have "\<langle>i,retract(X,w)\<rangle> \<in> d" using d(2) mq by blast
      then have "retract(X,w) = x" using i by (rule function_eq [OF FnD(2) [OF d(1)]])
      then show ?thesis unfolding m using w by blast
    next
      case False
      then have "\<langle>i,x\<rangle> \<in> ?r" using i by simp
      moreover have "x = retract(X,x)" using x unfolding retract_def by simp
      ultimately show ?thesis unfolding m by blast
    qed
  qed
  moreover have "proj(X,?r) \<subseteq> nat \<times> X" "d \<subseteq> nat \<times> X" using FnD(1) [OF proj_Fn [OF X(1) r]] FnD(1) [OF d(1)] by blast+
  ultimately have "proj(X,?r) = d" by (intro equalityI subsetI) blast+
  then show "q \<subseteq> ?r \<and> proj(X,?r) = d" by blast
qed

text \<open>The projection of a generic filter is generic.\<close>

lemma (in generic_function) proj_generic:
  assumes Y: "N(Y)" "Y \<noteq> 0" "Transset(Y)" "Y \<subseteq> X"
  shows "generic_over(N,Fn(Y),Fn_order(Y),{proj(Y,q). q \<in> G})"
  unfolding generic_over_def filter_on_def
proof (intro conjI ballI allI impI)
  let ?G = "{proj(Y,q). q \<in> G}"
  have 0: "0 \<in> Y" by (rule transitive_0 [OF Y(3,2)])
  show "?G \<subseteq> Fn(Y)" using proj_Fn [OF 0 G_P] by blast
  show "?G \<noteq> 0" using G_top by blast
  show "r \<in> ?G" if p: "p \<in> ?G" and r: "r \<in> Fn(Y)" "\<langle>p,r\<rangle> \<in> Fn_order(Y)" for p r
  proof -
    from p obtain q where q: "q \<in> G" "p = proj(Y,q)" by blast
    note qF = G_P [OF q(1)]
    let ?q = "{z\<in>q. \<langle>fst(z),retract(Y,snd(z))\<rangle> \<in> r}"
    have s: "?q \<subseteq> q" by blast
    have F: "?q \<in> Fn(X)" using qF s by (rule Fn_subset)
    have qG: "?q \<in> G" using q(1) F by (rule G_up) (use qF F s in \<open>simp add: Fn_order_iff\<close>)
    have "r = proj(Y,?q)"
    proof (rule equalityI [OF subsetI subsetI])
      show "z \<in> r" if "z \<in> proj(Y,?q)" for z using that unfolding proj_def by blast
      fix z assume z: "z \<in> r"
      then have "z \<in> proj(Y,q)" using r(2) unfolding q(2) Fn_order_iff by blast
      then obtain w where w: "w \<in> q" "z = \<langle>fst(w),retract(Y,snd(w))\<rangle>" unfolding proj_def by blast
      then show "z \<in> proj(Y,?q)" unfolding proj_def using z by blast
    qed
    then show ?thesis using qG by (rule RepFun_eqI)
  qed
  show "\<exists>r\<in>?G. \<langle>r,p\<rangle> \<in> Fn_order(Y) \<and> \<langle>r,q\<rangle> \<in> Fn_order(Y)" if p: "p \<in> ?G" and q: "q \<in> ?G" for p q
  proof -
    from p q obtain p' q' where p': "p' \<in> G" "p = proj(Y,p')" and q': "q' \<in> G" "q = proj(Y,q')" by blast
    from G_common [OF p'(1) q'(1)] obtain r where r: "r \<in> G" "p' \<subseteq> r" "q' \<subseteq> r" unfolding Fn_order_iff by blast
    have "proj(Y,r) \<in> ?G" using r(1) by blast
    moreover have "\<langle>proj(Y,r),p\<rangle> \<in> Fn_order(Y) \<and> \<langle>proj(Y,r),q\<rangle> \<in> Fn_order(Y)" unfolding Fn_order_iff p'(2) q'(2)
      using proj_Fn [OF 0 G_P] r(1) p'(1) q'(1) proj_mono [OF r(2)] proj_mono [OF r(3)] by blast
    ultimately show ?thesis by blast
  qed
  fix D assume D: "N(D) \<and> dense_in(Fn(Y),Fn_order(Y),D)"
  then have DN: "N(D)" and Dd: "\<forall>p\<in>Fn(Y). \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> Fn_order(Y)" unfolding dense_in_def by blast+
  let ?D = "{q\<in>Fn(X). proj(Y,q) \<in> D}"
  have "N(?D)" by (rule N_by, intro closure FN_const [OF XN] FN_const [OF Y(1)] FN_const [OF DN])
  moreover have "dense_in(Fn(X),Fn_order(X),?D)" unfolding dense_in_def
  proof (intro conjI ballI)
    fix q assume q: "q \<in> Fn(X)"
    from Dd proj_Fn [OF 0 q] obtain d where d: "d \<in> D" "d \<in> Fn(Y)" "proj(Y,q) \<subseteq> d" unfolding Fn_order_iff by blast
    from proj_lift [OF 0 Y(4) q d(2,3)] obtain r where r: "r \<in> Fn(X)" "q \<subseteq> r" "proj(Y,r) = d" by blast
    show "\<exists>r\<in>?D. \<langle>r,q\<rangle> \<in> Fn_order(X)" by (rule bexI [of _ r]) (use r q d(1) in \<open>simp_all add: Fn_order_iff\<close>)
  qed blast
  ultimately obtain q where "q \<in> G" "q \<in> ?D" using G_dense by blast
  then show "D \<inter> ?G \<noteq> 0" by blast
qed

lemma generic_mono:
  assumes "generic_over(M,P,leq,G)" "\<And>x. N(x) \<Longrightarrow> M(x)" shows "generic_over(N,P,leq,G)"
  using assms unfolding generic_over_def by blast

section \<open>Names for pairs\<close>

definition up_name :: "[i,i,i] \<Rightarrow> i"
  where "up_name(top,\<sigma>,\<tau>) \<equiv> {\<langle>\<sigma>,top\<rangle>,\<langle>\<tau>,top\<rangle>}"

definition op_name :: "[i,i,i] \<Rightarrow> i"
  where "op_name(top,\<sigma>,\<tau>) \<equiv> up_name(top,up_name(top,\<sigma>,\<sigma>),up_name(top,\<sigma>,\<tau>))"

lemma up_name_val: assumes "top \<in> G" shows "val(G,up_name(top,\<sigma>,\<tau>)) = {val(G,\<sigma>),val(G,\<tau>)}"
proof (rule equality_iffI)
  fix x
  have "x \<in> val(G,up_name(top,\<sigma>,\<tau>)) \<longleftrightarrow> (\<exists>\<rho> p. \<langle>\<rho>,p\<rangle> \<in> up_name(top,\<sigma>,\<tau>) \<and> p \<in> G \<and> x = val(G,\<rho>))" by (rule val_mem)
  also have "\<dots> \<longleftrightarrow> x \<in> {val(G,\<sigma>),val(G,\<tau>)}" unfolding up_name_def using assms by auto
  finally show "x \<in> val(G,up_name(top,\<sigma>,\<tau>)) \<longleftrightarrow> x \<in> {val(G,\<sigma>),val(G,\<tau>)}" .
qed

lemma op_name_val: assumes t: "top \<in> G" shows "val(G,op_name(top,\<sigma>,\<tau>)) = \<langle>val(G,\<sigma>),val(G,\<tau>)\<rangle>"
  unfolding op_name_def up_name_val [OF t] Pair_def ..

lemma up_name_P: assumes t: "top \<in> P" and n: "P_name(P,\<sigma>)" "P_name(P,\<tau>)" shows "P_name(P,up_name(top,\<sigma>,\<tau>))"
proof (rule P_name_I)
  fix z assume "z \<in> up_name(top,\<sigma>,\<tau>)"
  then have "z = \<langle>\<sigma>,top\<rangle> \<or> z = \<langle>\<tau>,top\<rangle>" unfolding up_name_def by blast
  then show "\<exists>\<rho> p. z = \<langle>\<rho>,p\<rangle> \<and> p \<in> P \<and> P_name(P,\<rho>)" using t n by blast
qed

lemma op_name_P: "top \<in> P \<Longrightarrow> P_name(P,\<sigma>) \<Longrightarrow> P_name(P,\<tau>) \<Longrightarrow> P_name(P,op_name(top,\<sigma>,\<tau>))"
  unfolding op_name_def by (intro up_name_P)

lemma (in amenable) FN_op_name [closure]:
  "FNK(N,K,T) \<Longrightarrow> FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> FNK(N,K, \<lambda>e. op_name(T(e),A(e),B(e)))"
  unfolding op_name_def up_name_def by (intro closure)

section \<open>The theorem\<close>

text \<open>\<open>witnesses(H,P,leq,Gr,Fl,\<tau>,X,G,I)\<close> says that \<open>I\<close> is a generic filter over \<open>H\<close> in \<open>N[G]\<close>, where \<open>N = H(X)\<close>, that
  \<open>H[I] = N[G]\<close>, that the symmetric extension of \<open>H\<close> by \<open>I\<close> is \<open>N\<close>, and that the value of the name \<open>\<tau>\<close> is \<open>X\<close>.\<close>

definition witnesses :: "[i \<Rightarrow> o,i,i,i,i,i,i,i,i] \<Rightarrow> o"
  where "witnesses(H,P,leq,Gr,Fl,\<tau>,X,G,I) \<equiv>
    Extension(Adjoin(H,X),Fn(X),G,I) \<and> generic_over(H,P,leq,I) \<and>
    (\<forall>x. Extension(H,P,I,x) \<longleftrightarrow> Extension(Adjoin(H,X),Fn(X),G,x)) \<and>
    (\<forall>x. Symmetric_extension(H,P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(H,X,x)) \<and>
    val(I,\<tau>) = X"

context uniform
begin

interpretation O: amenable V "OD_in(V)" by (rule OD_amenable)
interpretation H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)

lemma Grounds_iff: "X \<in> Grounds \<longleftrightarrow> V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>)"
proof
  assume "X \<in> Grounds" then show "V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>)" unfolding Grounds_def Seg_def by blast
next
  assume h: "V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>)"
  then have "X \<subseteq> Seg(V,\<eta>)" unfolding Seg_def using mem_N by blast
  then show "X \<in> Grounds" unfolding Grounds_def using h by blast
qed

text \<open>The filter for a set \<open>X\<close> and a generic filter \<open>G\<close>\<close>

definition filter_for :: "[i,i] \<Rightarrow> i"
  where "filter_for(X,G) \<equiv> {b\<in>Q. \<exists>p\<in>G. p \<in> value(X,b)}"

lemma generic_for_X:
  assumes X: "X \<in> Grounds" and G: "generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G)"
  shows "uniform_generic(V,\<eta>,X,G)"
proof -
  note m = Adjoin_inner_model [OF HOD_inner_model]
  interpret N: inner "Adjoin(HOD_in(V),X)" by unfold_locales (rule m)
  have XN: "Adjoin(HOD_in(V),X,X)" by (rule Adjoin_new)
  show ?thesis
  proof
    show "Adjoin(HOD_in(V),X,Fn(X))" "Adjoin(HOD_in(V),X,Fn_order(X))"
      by (rule N.N_by, intro closure N.FN_const [OF XN])+
    show "forcing_notion(Fn(X),Fn_order(X),0)" by (rule Fn_notion)
    show "X \<noteq> 0" using GroundsD(3) [OF X] .
  qed (rule m G XN X)+
qed

theorem individual:
  assumes X: "X \<in> Grounds" and G: "generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G)"
  shows "witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,filter_for(X,G))"
proof -
  interpret W: uniform_generic V \<eta> X G using X G by (rule generic_for_X)
  have e: "filter_for(X,G) = W.I" unfolding filter_for_def W.I_def ..
  show ?thesis unfolding witnesses_def e
    using W.I_in_extension W.I_generic W.extension_eq W.symmetric_extension_eq W.val_X_name by blast
qed

text \<open>The family of all filters given by one generic filter over \<open>V\<close>\<close>

theorem simultaneous:
  assumes K: "generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K)"
  shows "Extension(V,Fn(Seg(V,\<eta>)),K,\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K}))"
    "X \<in> Grounds \<Longrightarrow> generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),{proj(X,q). q \<in> K})"
proof -
  let ?W = "Seg(V,\<eta>)"
  have WV: "V(?W)" by (rule N_Seg [OF \<eta>(1)])
  have W0: "0 \<in> ?W" using GroundsD(2) [OF Grounds_1] by blast
  interpret K: generic_function V ?W K
  proof
    show "V(Fn(?W))" "V(Fn_order(?W))" by (rule N_by, intro closure FN_const [OF WV])+
    show "forcing_notion(Fn(?W),Fn_order(?W),0)" by (rule Fn_notion)
    show "?W \<noteq> 0" using W0 by blast
  qed (rule K WV)+
  interpret F: inner "Extension(V,Fn(?W),K)" by unfold_locales (rule K.extension_model)
  note g = K.extension_ground
  have Q: "V(Q)" by (rule HOD_V [OF Q_H])
  show "Extension(V,Fn(?W),K,\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K}))" unfolding filter_for_def value_def
    by (rule F.N_by, intro closure F.FN_const [OF g [OF Grounds_V]] F.FN_const [OF g [OF Q]] F.FN_const [OF K.extension_generic])
  show "generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),{proj(X,q). q \<in> K})" if X: "X \<in> Grounds"
  proof (rule generic_mono)
    show "generic_over(V,Fn(X),Fn_order(X),{proj(X,q). q \<in> K})"
      by (rule K.proj_generic [OF GroundsD(1) [OF X] GroundsD(3) [OF X] GroundsD(4) [OF X] GroundsD(2) [OF X]])
    show "V(x)" if "Adjoin(HOD_in(V),X,x)" for x by (rule Adjoin_least [OF HOD_inner_model inner HOD_V GroundsD(1) [OF X] that])
  qed
qed

text \<open>One name in \<open>H(X)\<close> for the filter that every generic \<open>G\<close> over \<open>H(X)\<close> gives\<close>

definition filter_name :: "i \<Rightarrow> i"
  where "filter_name(X) \<equiv> \<Union>b\<in>Q. {\<langle>check(0,b),p\<rangle>. p \<in> value(X,b)}"

lemma filter_name_val: assumes G: "0 \<in> G" shows "val(G,filter_name(X)) = filter_for(X,G)"
proof (rule equality_iffI)
  fix x
  have "x \<in> val(G,filter_name(X)) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> filter_name(X) \<and> p \<in> G \<and> x = val(G,\<sigma>))" by (rule val_mem)
  also have "\<dots> \<longleftrightarrow> (\<exists>b\<in>Q. \<exists>p\<in>G. p \<in> value(X,b) \<and> x = val(G,check(0,b)))" unfolding filter_name_def by blast
  also have "\<dots> \<longleftrightarrow> x \<in> filter_for(X,G)" unfolding check_val [OF G] filter_for_def by blast
  finally show "x \<in> val(G,filter_name(X)) \<longleftrightarrow> x \<in> filter_for(X,G)" .
qed

lemma filter_name_P: "P_name(Fn(X),filter_name(X))"
proof (rule P_name_I)
  fix z assume "z \<in> filter_name(X)"
  then obtain b p where z: "z = \<langle>check(0,b),p\<rangle>" "p \<in> value(X,b)" unfolding filter_name_def by blast
  have "p \<in> Fn(X)" by (rule open_D(2) [OF value_open z(2)])
  moreover have "P_name(Fn(X),check(0,b))" by (rule check_name [OF Fn_0])
  ultimately show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> Fn(X) \<and> P_name(Fn(X),\<sigma>)" using z(1) by blast
qed

lemma filter_name_N: "Adjoin(HOD_in(V),X,filter_name(X))"
proof -
  interpret N: inner "Adjoin(HOD_in(V),X)" by unfold_locales (rule Adjoin_inner_model [OF HOD_inner_model])
  show ?thesis unfolding filter_name_def value_def
    by (rule N.N_by, intro closure N.FN_const [OF Adjoin_new] N.FN_const [OF Adjoin_extends [of "HOD_in(V)" Q X, OF Q_H]])
qed

text \<open>One name in \<open>V\<close> for the family of all the filters that a generic filter \<open>K\<close> over \<open>V\<close> gives\<close>

definition family_name :: i
  where "family_name \<equiv> {\<langle>op_name(0,check(0,X),\<Union>b\<in>Q. {\<langle>check(0,b),p\<rangle>. p \<in> {p\<in>Fn(Seg(V,\<eta>)). proj(X,p) \<in> value(X,b)}}),0\<rangle>. X \<in> Grounds}"

lemma family_name_val: assumes K: "0 \<in> K" "K \<subseteq> Fn(Seg(V,\<eta>))"
  shows "val(K,family_name) = (\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K}))"
proof -
  let ?J = "\<lambda>X. \<Union>b\<in>Q. {\<langle>check(0,b),p\<rangle>. p \<in> {p\<in>Fn(Seg(V,\<eta>)). proj(X,p) \<in> value(X,b)}}"
  have J: "val(K,?J(X)) = filter_for(X,{proj(X,q). q \<in> K})" for X
  proof (rule equality_iffI)
    fix x
    have "x \<in> val(K,?J(X)) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> ?J(X) \<and> p \<in> K \<and> x = val(K,\<sigma>))" by (rule val_mem)
    also have "\<dots> \<longleftrightarrow> (\<exists>b\<in>Q. \<exists>p\<in>K. proj(X,p) \<in> value(X,b) \<and> x = val(K,check(0,b)))" using K(2) by blast
    also have "\<dots> \<longleftrightarrow> x \<in> filter_for(X,{proj(X,q). q \<in> K})" unfolding check_val [OF K(1)] filter_for_def by blast
    finally show "x \<in> val(K,?J(X)) \<longleftrightarrow> x \<in> filter_for(X,{proj(X,q). q \<in> K})" .
  qed
  have "x \<in> val(K,family_name) \<longleftrightarrow> (\<exists>X\<in>Grounds. x = \<langle>X,filter_for(X,{proj(X,q). q \<in> K})\<rangle>)" for x
  proof -
    have "x \<in> val(K,family_name) \<longleftrightarrow> (\<exists>\<sigma> p. \<langle>\<sigma>,p\<rangle> \<in> family_name \<and> p \<in> K \<and> x = val(K,\<sigma>))" by (rule val_mem)
    also have "\<dots> \<longleftrightarrow> (\<exists>X\<in>Grounds. x = val(K,op_name(0,check(0,X),?J(X))))" unfolding family_name_def using K(1) by blast
    also have "\<dots> \<longleftrightarrow> (\<exists>X\<in>Grounds. x = \<langle>X,filter_for(X,{proj(X,q). q \<in> K})\<rangle>)" unfolding op_name_val [OF K(1)] check_val [OF K(1)] J ..
    finally show ?thesis .
  qed
  then show ?thesis unfolding lam_def by blast
qed

lemma family_name_P: "P_name(Fn(Seg(V,\<eta>)),family_name)"
proof (rule P_name_I)
  let ?P = "Fn(Seg(V,\<eta>))"
  let ?J = "\<lambda>X. \<Union>b\<in>Q. {\<langle>check(0,b),p\<rangle>. p \<in> {p\<in>?P. proj(X,p) \<in> value(X,b)}}"
  have J: "P_name(?P,?J(X))" for X
  proof (rule P_name_I)
    fix z assume "z \<in> ?J(X)"
    then obtain b p where "z = \<langle>check(0,b),p\<rangle>" "p \<in> ?P" by blast
    moreover have "P_name(?P,check(0,b))" for b by (rule check_name [OF Fn_0])
    ultimately show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> ?P \<and> P_name(?P,\<sigma>)" by blast
  qed
  fix z assume "z \<in> family_name"
  then obtain X where "z = \<langle>op_name(0,check(0,X),?J(X)),0\<rangle>" unfolding family_name_def by blast
  moreover have "P_name(?P,op_name(0,check(0,X),?J(X)))" for X by (rule op_name_P [OF Fn_0 check_name [OF Fn_0] J])
  ultimately show "\<exists>\<sigma> p. z = \<langle>\<sigma>,p\<rangle> \<and> p \<in> ?P \<and> P_name(?P,\<sigma>)" using Fn_0 by blast
qed

lemma family_name_V: "V(family_name)"
  unfolding family_name_def value_def
  by (rule N_by, intro closure FN_const [OF Grounds_V] FN_const [OF HOD_V [OF Q_H]] FN_const [OF N_Seg [OF \<eta>(1)]])

end

text \<open>An inner model contains \<open>a\<close> if and only if it contains the transitive closure of \<open>{a}\<close>.\<close>

lemma Adjoin_eclose:
  assumes M: "inner_model(M)" shows "Adjoin(M,a,x) \<longleftrightarrow> Adjoin(M,eclose({a}),x)"
proof
  let ?X = "eclose({a})"
  assume x: "Adjoin(M,a,x)"
  have a: "Adjoin(M,?X,a)"
  proof -
    interpret N: inner "Adjoin(M,?X)" by unfold_locales (rule Adjoin_inner_model [OF M])
    show ?thesis by (rule N.mem_N [OF arg_in_eclose_sing Adjoin_new])
  qed
  show "Adjoin(M,?X,x)" by (rule Adjoin_least [OF M Adjoin_inner_model [OF M] Adjoin_extends a x])
next
  let ?X = "eclose({a})"
  assume x: "Adjoin(M,?X,x)"
  have a: "Adjoin(M,a,?X)"
  proof -
    interpret N: inner "Adjoin(M,a)" by unfold_locales (rule Adjoin_inner_model [OF M])
    show ?thesis by (rule N.N_by, intro closure N.FN_const [OF Adjoin_new])
  qed
  show "Adjoin(M,a,x)" by (rule Adjoin_least [OF M Adjoin_inner_model [OF M] Adjoin_extends a x])
qed

text \<open>
  Theorem D. Here \<open>V\<close> is any inner model of the universe in which the generic filters are taken, \<open>H\<close> is HOD of \<open>V\<close>, and
  \<open>Seg(V,\<eta>)\<close> is \<open>V_\<eta>\<close> in the sense of \<open>V\<close>. The forcing notion is \<open>C - {bot}\<close> with the order of \<open>C\<close>.
\<close>

theorem Theorem_D:
  assumes V: "inner_model(V)" and \<eta>: "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>C leq bot top Gr Fl \<tau> Q Qleq.
    HOD_in(V,C) \<and> HOD_in(V,leq) \<and> Boolean_algebra(C,leq,bot,top) \<and> complete_in(HOD_in(V),C,leq) \<and>
    countably_generated_in(HOD_in(V),C,leq,bot,top) \<and>
    Q = C - {bot} \<and> Qleq = leq \<inter> Q \<times> Q \<and>
    symmetric_system_in(HOD_in(V),Q,Qleq,top,Gr,Fl) \<and> countable_in(HOD_in(V),Gr) \<and>
    HOD_in(V,\<tau>) \<and> HS_name(Q,Gr,Fl,\<tau>) \<and> (\<forall>a\<in>Gr. act(a,\<tau>) = \<tau>) \<and>
    (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow>
      (\<exists>\<iota>. Adjoin(HOD_in(V),X,\<iota>) \<and> P_name(Fn(X),\<iota>) \<and>
        (\<forall>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<longrightarrow>
          witnesses(HOD_in(V),Q,Qleq,Gr,Fl,\<tau>,X,G,val(G,\<iota>))))) \<and>
    (\<exists>\<iota>. V(\<iota>) \<and> P_name(Fn(Seg(V,\<eta>)),\<iota>) \<and>
      (\<forall>K. generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K) \<longrightarrow> function(val(K,\<iota>)) \<and>
        (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow> X \<in> domain(val(K,\<iota>)) \<and>
          (\<exists>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<and>
            witnesses(HOD_in(V),Q,Qleq,Gr,Fl,\<tau>,X,G,val(K,\<iota>)`X))))) \<and>
    (\<forall>a. V(a) \<and> a \<in> Vset(\<eta>) \<longrightarrow>
      (\<exists>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<and> (\<forall>x. Adjoin(HOD_in(V),a,x) \<longleftrightarrow> Adjoin(HOD_in(V),X,x))))"
proof -
  interpret uniform V \<eta> using V \<eta> by unfold_locales (auto dest: ltD)
  have le: "Q_leq = C_leq \<inter> Q \<times> Q"
  proof (rule equality_iffI)
    fix d
    show "d \<in> Q_leq \<longleftrightarrow> d \<in> C_leq \<inter> Q \<times> Q" unfolding Q_leq_def C_leq_def by auto
  qed
  have ind: "\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow>
      (\<exists>\<iota>. Adjoin(HOD_in(V),X,\<iota>) \<and> P_name(Fn(X),\<iota>) \<and>
        (\<forall>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<longrightarrow>
          witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,val(G,\<iota>))))"
  proof (intro allI impI)
    fix X assume "V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>)"
    then have X: "X \<in> Grounds" unfolding Grounds_iff .
    have w: "witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,val(G,filter_name(X)))"
      if G: "generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G)" for G
    proof -
      interpret W: uniform_generic V \<eta> X G using X G by (rule generic_for_X)
      show ?thesis unfolding filter_name_val [OF W.G.G_top] using X G by (rule individual)
    qed
    show "\<exists>\<iota>. Adjoin(HOD_in(V),X,\<iota>) \<and> P_name(Fn(X),\<iota>) \<and>
        (\<forall>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<longrightarrow>
          witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,val(G,\<iota>)))"
      by (rule exI [of _ "filter_name(X)"], intro conjI filter_name_N filter_name_P allI impI w)
  qed
  have sim: "function(val(K,family_name)) \<and>
        (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow> X \<in> domain(val(K,family_name)) \<and>
          (\<exists>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<and>
            witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,val(K,family_name)`X)))"
    if K: "generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K)" for K
  proof -
    interpret K: generic V "Fn(Seg(V,\<eta>))" "Fn_order(Seg(V,\<eta>))" 0 K
    proof
      show "V(Fn(Seg(V,\<eta>)))" "V(Fn_order(Seg(V,\<eta>)))" by (rule N_by, intro closure FN_const [OF N_Seg [OF \<eta>(1)]])+
      show "forcing_notion(Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),0)" by (rule Fn_notion)
    qed (rule K)
    let ?F = "\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K})"
    have e: "val(K,family_name) = ?F" by (rule family_name_val [OF K.G_top]) (use K.G_P in blast)
    show ?thesis unfolding e
    proof (intro conjI allI impI)
      show "function(?F)" by (rule function_lam)
      fix X assume "V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>)"
      then have X: "X \<in> Grounds" unfolding Grounds_iff .
      then show "X \<in> domain(?F)" by simp
      note g = simultaneous(2) [OF K X]
      have "witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,{proj(X,q). q \<in> K},?F`X)" using individual [OF X g] X by simp
      with g show "\<exists>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<and>
            witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,?F`X)" by blast
    qed
  qed
  have cl: "\<exists>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<and> (\<forall>x. Adjoin(HOD_in(V),a,x) \<longleftrightarrow> Adjoin(HOD_in(V),X,x))"
    if a: "V(a) \<and> a \<in> Vset(\<eta>)" for a
  proof (intro exI conjI allI)
    show "V(eclose({a}))" by (rule N_by, intro closure FN_const [OF conjunct1 [OF a]])
    show "eclose({a}) \<noteq> 0" using arg_in_eclose_sing [of a] by blast
    show "Transset(eclose({a}))" by (rule Transset_eclose)
    show "eclose({a}) \<subseteq> Vset(\<eta>)" using a by (intro eclose_least Transset_Vset) blast
    show "Adjoin(HOD_in(V),a,x) \<longleftrightarrow> Adjoin(HOD_in(V),eclose({a}),x)" for x by (rule Adjoin_eclose [OF HOD_inner_model])
  qed
  have Q: "Q = C - {C_bot}" unfolding Q_def ..
  have inv: "\<forall>a\<in>Gp. act(a,X_name) = X_name" using X_name_invariant by blast
  show ?thesis
  proof (rule exI [of _ C], rule exI [of _ C_leq], rule exI [of _ C_bot], rule exI [of _ C_top], rule exI [of _ Gp],
      rule exI [of _ Flt], rule exI [of _ X_name], rule exI [of _ Q], rule exI [of _ Q_leq], intro conjI)
    show "\<exists>\<iota>. V(\<iota>) \<and> P_name(Fn(Seg(V,\<eta>)),\<iota>) \<and>
      (\<forall>K. generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K) \<longrightarrow> function(val(K,\<iota>)) \<and>
        (\<forall>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<longrightarrow> X \<in> domain(val(K,\<iota>)) \<and>
          (\<exists>G. generic_over(Adjoin(HOD_in(V),X),Fn(X),Fn_order(X),G) \<and>
            witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,X,G,val(K,\<iota>)`X))))"
      by (rule exI [of _ family_name], intro conjI family_name_V family_name_P, rule allI, rule impI, rule sim)
    show "\<forall>a. V(a) \<and> a \<in> Vset(\<eta>) \<longrightarrow>
      (\<exists>X. V(X) \<and> X \<noteq> 0 \<and> Transset(X) \<and> X \<subseteq> Vset(\<eta>) \<and> (\<forall>x. Adjoin(HOD_in(V),a,x) \<longleftrightarrow> Adjoin(HOD_in(V),X,x)))"
      by (intro allI impI, rule cl)
  qed (rule C_H C_leq_H C_Boolean C_complete C_generated Q le Q_system Gp_countable X_name_H X_name_HS inv ind)+
qed

section \<open>The symmetric extension in Theorem C\<close>

text \<open>
  Let \<open>X\<close> be \<open>V_\<eta>\<close> in the sense of \<open>V\<close>. Then \<open>H(X)\<close> is a symmetric extension of \<open>H\<close> by a system in \<open>H\<close>, and there is a forcing
  notion in \<open>V\<close> such that every generic extension of \<open>V\<close> for it contains a generic filter that witnesses this. In Theorem
  C this is used for \<open>\<eta> = \<gamma> + \<omega>\<^sub>1 + 1\<close>.
\<close>

theorem Theorem_C_symmetric:
  assumes V: "inner_model(V)" and \<eta>: "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>P leq top Gr Fl. symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
    (\<exists>R Rleq Rtop. V(R) \<and> V(Rleq) \<and> forcing_notion(R,Rleq,Rtop) \<and>
      (\<forall>K. generic_over(V,R,Rleq,K) \<longrightarrow>
        (\<exists>I. Extension(V,R,K,I) \<and> generic_over(HOD_in(V),P,leq,I) \<and>
          (\<forall>x. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),Seg(V,\<eta>),x)))))"
proof -
  interpret uniform V \<eta> using V \<eta> by unfold_locales (auto dest: ltD)
  let ?W = "Seg(V,\<eta>)"
  have WV: "V(?W)" by (rule N_Seg [OF \<eta>(1)])
  have W: "?W \<in> Grounds"
  proof -
    have "0 \<in> ?W" using GroundsD(2) [OF Grounds_1] by blast
    moreover have "Transset(?W)" using V_trans by (rule Seg_Transset)
    moreover have "?W \<subseteq> Vset(\<eta>)" unfolding Seg_def by blast
    ultimately show ?thesis unfolding Grounds_iff using WV by blast
  qed
  have e: "\<exists>I. Extension(V,Fn(?W),K,I) \<and> generic_over(HOD_in(V),Q,Q_leq,I) \<and>
      (\<forall>x. Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),?W,x))"
    if K: "generic_over(V,Fn(?W),Fn_order(?W),K)" for K
  proof -
    let ?F = "\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K})"
    let ?I = "?F`?W"
    have w: "witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,?W,{proj(?W,q). q \<in> K},?I)"
      using individual [OF W simultaneous(2) [OF K W]] W by simp
    interpret K: generic V "Fn(?W)" "Fn_order(?W)" 0 K
    proof
      show "V(Fn(?W))" "V(Fn_order(?W))" by (rule N_by, intro closure FN_const [OF WV])+
      show "forcing_notion(Fn(?W),Fn_order(?W),0)" by (rule Fn_notion)
    qed (rule K)
    interpret F: inner "Extension(V,Fn(?W),K)" by unfold_locales (rule K.extension_model)
    have "Extension(V,Fn(?W),K,?I)"
      by (rule F.N_by, intro closure F.FN_const [OF simultaneous(1) [OF K]] F.FN_const [OF K.extension_ground [OF WV]])
    then show ?thesis using w unfolding witnesses_def by blast
  qed
  have R: "V(Fn(?W))" "V(Fn_order(?W))" by (rule N_by, intro closure FN_const [OF WV])+
  show ?thesis
    by (rule exI [of _ Q], rule exI [of _ Q_leq], rule exI [of _ C_top], rule exI [of _ Gp], rule exI [of _ Flt],
      rule conjI [OF Q_system], rule exI [of _ "Fn(?W)"], rule exI [of _ "Fn_order(?W)"], rule exI [of _ 0],
      intro conjI R Fn_notion allI impI e)
qed

text \<open>The last sentence of Theorem D: one system presents \<open>H(a)\<close> for every \<open>a \<in> V_\<eta>\<close>, with generic filters from one extension of \<open>V\<close>.\<close>

theorem Theorem_D_for_elements:
  assumes V: "inner_model(V)" and \<eta>: "Ord(\<eta>)" "0 < \<eta>"
  shows "\<exists>P leq top Gr Fl. symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
    (\<forall>K a. generic_over(V,Fn(Seg(V,\<eta>)),Fn_order(Seg(V,\<eta>)),K) \<and> V(a) \<and> a \<in> Vset(\<eta>) \<longrightarrow>
      (\<exists>I. Extension(V,Fn(Seg(V,\<eta>)),K,I) \<and> generic_over(HOD_in(V),P,leq,I) \<and>
        (\<forall>x. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),a,x))))"
proof -
  interpret uniform V \<eta> using V \<eta> by unfold_locales (auto dest: ltD)
  let ?W = "Seg(V,\<eta>)"
  have WV: "V(?W)" by (rule N_Seg [OF \<eta>(1)])
  have e: "\<exists>I. Extension(V,Fn(?W),K,I) \<and> generic_over(HOD_in(V),Q,Q_leq,I) \<and>
      (\<forall>x. Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,x) \<longleftrightarrow> Adjoin(HOD_in(V),a,x))"
    if h: "generic_over(V,Fn(?W),Fn_order(?W),K) \<and> V(a) \<and> a \<in> Vset(\<eta>)" for K a
  proof -
    have K: "generic_over(V,Fn(?W),Fn_order(?W),K)" and a: "V(a)" "a \<in> Vset(\<eta>)" using h by blast+
    let ?X = "eclose({a})"
    have XV: "V(?X)" by (rule N_by, intro closure FN_const [OF a(1)])
    have X: "?X \<in> Grounds" unfolding Grounds_iff
    proof (intro conjI XV)
      show "?X \<noteq> 0" using arg_in_eclose_sing [of a] by blast
      show "Transset(?X)" by (rule Transset_eclose)
      show "?X \<subseteq> Vset(\<eta>)" using a(2) by (intro eclose_least Transset_Vset) blast
    qed
    let ?F = "\<lambda>X\<in>Grounds. filter_for(X,{proj(X,q). q \<in> K})"
    let ?I = "?F`?X"
    have w: "witnesses(HOD_in(V),Q,Q_leq,Gp,Flt,X_name,?X,{proj(?X,q). q \<in> K},?I)"
      using individual [OF X simultaneous(2) [OF K X]] X by simp
    interpret K: generic V "Fn(?W)" "Fn_order(?W)" 0 K
    proof
      show "V(Fn(?W))" "V(Fn_order(?W))" by (rule N_by, intro closure FN_const [OF WV])+
      show "forcing_notion(Fn(?W),Fn_order(?W),0)" by (rule Fn_notion)
    qed (rule K)
    interpret F: inner "Extension(V,Fn(?W),K)" by unfold_locales (rule K.extension_model)
    have "Extension(V,Fn(?W),K,?I)"
      by (rule F.N_by, intro closure F.FN_const [OF simultaneous(1) [OF K]] F.FN_const [OF K.extension_ground [OF XV]])
    moreover have "generic_over(HOD_in(V),Q,Q_leq,?I)" using w unfolding witnesses_def by blast
    moreover have "Symmetric_extension(HOD_in(V),Q,Gp,Flt,?I,x) \<longleftrightarrow> Adjoin(HOD_in(V),a,x)" for x
      using w unfolding witnesses_def Adjoin_eclose [OF HOD_inner_model, of a x] by blast
    ultimately show ?thesis by blast
  qed
  show ?thesis
    by (rule exI [of _ Q], rule exI [of _ Q_leq], rule exI [of _ C_top], rule exI [of _ Gp], rule exI [of _ Flt],
      rule conjI [OF Q_system], rule allI, rule allI, rule impI, rule e)
qed

section \<open>The case in which \<open>V\<close> is the whole universe\<close>

lemma universe_inner: "inner_model(\<lambda>x. True)"
  unfolding inner_model_def transitive_class_def almost_universal_def Goedel_closed_def by blast

lemma Seg_universe: "Seg(\<lambda>x. True, \<alpha>) = Vset(\<alpha>)"
  unfolding Seg_def by simp

lemma OD_universe: "OD_in(\<lambda>x. True, y) \<longleftrightarrow> OD([],y)"
  unfolding OD_in_def OD_def Seg_universe Codes_def code_defines_def by auto

text \<open>In this case \<open>HOD_in(V)\<close> is the class HOD of the earlier theories.\<close>

theorem HOD_universe: "HOD_in(\<lambda>x. True, x) \<longleftrightarrow> HOD([],x)"
  unfolding HOD_in_def HOD_def OD_universe ..

end
