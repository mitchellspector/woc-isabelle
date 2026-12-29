theory Uniform_Filter
  imports Uniform_Names
begin

text \<open>
  The individual part of Theorem D.

  Let \<open>X \<subseteq> V_\<eta>\<close> be a nonempty transitive set and let \<open>G\<close> be generic over \<open>H(X)\<close> for the finite partial functions from \<open>\<omega>\<close> to
  \<open>X\<close>. The set \<open>I\<close> of all \<open>b\<close> whose value at \<open>X\<close> meets \<open>G\<close> is a generic filter over \<open>H\<close>. The value of \<open>X_name\<close> is \<open>X\<close>, the
  symmetric extension of \<open>H\<close> by \<open>I\<close> is \<open>H(X)\<close>, and the full extension \<open>H[I]\<close> is \<open>H(X)[G]\<close>.
\<close>

section \<open>The filter given by a generic enumeration of \<open>X\<close>\<close>

locale uniform_generic = uniform V \<eta> + G: generic_function "Adjoin(HOD_in(V),X)" X G for V \<eta> X G +
  assumes X: "X \<in> Grounds"
begin

interpretation O: amenable V "OD_in(V)" by (rule OD_amenable)
interpretation H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)

abbreviation (input) "NX \<equiv> Adjoin(HOD_in(V),X)"

lemma H_N: "HOD_in(V,x) \<Longrightarrow> NX(x)"
  by (rule Adjoin_extends)

lemma N_V: "NX(x) \<Longrightarrow> V(x)"
  by (rule Adjoin_least [OF HOD_inner_model inner HOD_V GroundsD(1) [OF X]])

lemma FN_value_N [closure]: "FN(NX,A) \<Longrightarrow> FN(NX,B) \<Longrightarrow> FN(NX, \<lambda>e. value(A(e),B(e)))"
  by (rule G.FN_app2 [of value], unfold value_def, intro closure)

lemma value_N: "NX(b) \<Longrightarrow> NX(value(X,b))"
  by (rule G.N_by, intro closure G.FN_const [OF G.XN] G.FN_const)

text \<open>The filter on \<open>Q\<close> that corresponds to \<open>G\<close>\<close>

definition I :: i
  where "I \<equiv> {b\<in>Q. \<exists>p\<in>G. p \<in> value(X,b)}"

lemma I_iff: assumes b: "b \<in> C" shows "b \<in> I \<longleftrightarrow> (\<exists>p\<in>G. p \<in> value(X,b))"
proof -
  have "b \<noteq> C_bot" if "p \<in> value(X,b)" for p using that value_ops(2) [OF X] by auto
  then show ?thesis unfolding I_def Q_def using b by blast
qed

lemma I_C: "b \<in> I \<Longrightarrow> b \<in> C"
  unfolding I_def using Q_C by blast

lemma I_neg: assumes A: "HOD_in(V,A)" "A \<subseteq> C" shows "neg(A) \<in> I \<longleftrightarrow> (\<forall>b\<in>A. b \<notin> I)"
proof -
  let ?A = "\<Union>b\<in>A. value(X,b)"
  have N: "NX(?A)" by (rule G.N_by, intro closure G.FN_const [OF G.XN] G.FN_const [OF H_N [OF A(1)]])
  have o: "open_set(Fn(X),Fn_order(X),?A)" by (rule open_UN [OF value_open])
  have "neg(A) \<in> I \<longleftrightarrow> (\<exists>p\<in>G. p \<in> none_below(Fn(X),Fn_order(X),?A))"
    unfolding I_iff [OF neg_C [OF A]] value_neg [OF A X] ..
  also have "\<dots> \<longleftrightarrow> \<not> (\<exists>p\<in>G. p \<in> ?A)" using N o by (rule G.meets_none)
  also have "\<dots> \<longleftrightarrow> (\<forall>b\<in>A. \<not> (\<exists>p\<in>G. p \<in> value(X,b)))" by blast
  also have "\<dots> \<longleftrightarrow> (\<forall>b\<in>A. b \<notin> I)" using I_iff A(2) by (intro ball_cong refl) blast
  finally show ?thesis .
qed

lemma I_not: assumes b: "b \<in> C" shows "neg({b}) \<in> I \<longleftrightarrow> b \<notin> I"
  using I_neg [OF single_H [OF b]] b by simp

lemma I_inf: assumes b: "b \<in> C" and c: "c \<in> C" shows "C_inf(b,c) \<in> I \<longleftrightarrow> b \<in> I \<and> c \<in> I"
proof -
  note n = C_closed(4) [OF b] C_closed(4) [OF c]
  have "C_inf(b,c) \<in> I \<longleftrightarrow> (\<forall>d\<in>{neg({b}),neg({c})}. d \<notin> I)"
    unfolding C_inf_def by (rule I_neg [OF double_H [OF n]]) (use n in blast)
  also have "\<dots> \<longleftrightarrow> b \<in> I \<and> c \<in> I" using I_not [OF b] I_not [OF c] by simp
  finally show ?thesis .
qed

lemma I_top: "C_top \<in> I"
  unfolding C_top_def using I_neg [OF H.N_0] by simp

text \<open>The tests have their intended meaning.\<close>

lemma I_gtest: assumes i: "i \<in> nat" and j: "j \<in> nat" shows "gtest(i,j) \<in> I \<longleftrightarrow> G.gen`i \<in> G.gen`j"
proof -
  let ?n = "\<lambda>A. none_below(Fn(X),Fn_order(X),A)"
  let ?T = "test_set(X,i,j)"
  have N: "NX(?T)" by (rule G.N_by, intro closure G.FN_const [OF G.XN] G.FN_const [OF G.nat_K [OF i]] G.FN_const [OF G.nat_K [OF j]])
  have o: "open_set(Fn(X),Fn_order(X),?T)" unfolding open_set_def test_set_def Fn_order_iff by blast
  have Nn: "NX(?n(?T))" by (rule G.N_by, intro closure G.FN_const [OF G.XN] G.FN_const [OF N])
  have "gtest(i,j) \<in> I \<longleftrightarrow> (\<exists>p\<in>G. p \<in> ?n(?n(?T)))" unfolding I_iff [OF gtest_C [OF i j]] value_gtest [OF i j X] ..
  also have "\<dots> \<longleftrightarrow> \<not> (\<exists>p\<in>G. p \<in> ?n(?T))" using Nn open_none_below [OF Fn_notion] by (rule G.meets_none)
  also have "\<dots> \<longleftrightarrow> (\<exists>p\<in>G. p \<in> ?T)" using G.meets_none [OF N o] by blast
  also have "\<dots> \<longleftrightarrow> G.gen`i \<in> G.gen`j"
  proof
    assume "\<exists>p\<in>G. p \<in> ?T"
    then obtain p x y where p: "p \<in> G" "\<langle>i,x\<rangle> \<in> p" "\<langle>j,y\<rangle> \<in> p" "x \<in> y" unfolding test_set_def by blast
    then have "\<langle>i,x\<rangle> \<in> G.gen" "\<langle>j,y\<rangle> \<in> G.gen" unfolding G.gen_iff by blast+
    then show "G.gen`i \<in> G.gen`j" using p(4) unfolding G.gen_apply [OF i] G.gen_apply [OF j] by simp
  next
    assume h: "G.gen`i \<in> G.gen`j"
    have "\<langle>i,G.gen`i\<rangle> \<in> G.gen" "\<langle>j,G.gen`j\<rangle> \<in> G.gen" unfolding G.gen_apply [OF i] G.gen_apply [OF j] by (rule refl)+
    then obtain p q where p: "p \<in> G" "\<langle>i,G.gen`i\<rangle> \<in> p" and q: "q \<in> G" "\<langle>j,G.gen`j\<rangle> \<in> q" unfolding G.gen_iff by blast
    from G.G_common [OF p(1) q(1)] obtain r where r: "r \<in> G" "p \<subseteq> r" "q \<subseteq> r" unfolding Fn_order_iff by blast
    have "r \<in> ?T" unfolding test_set_def
      using G.G_P [OF r(1)] apply_type [OF G.gen_type i] apply_type [OF G.gen_type j] subsetD [OF r(2) p(2)] subsetD [OF r(3) q(2)] h
      by blast
    then show "\<exists>p\<in>G. p \<in> ?T" using r(1) by blast
  qed
  finally show ?thesis .
qed

text \<open>The filter is generic over \<open>H\<close>.\<close>

lemma I_leq: assumes b: "b \<in> I" and c: "c \<in> C" "\<langle>b,c\<rangle> \<in> C_leq" shows "c \<in> I"
  using b c(2) X unfolding I_iff [OF I_C [OF b]] I_iff [OF c(1)] C_leq_iff by blast

theorem I_generic: "generic_over(HOD_in(V),Q,Q_leq,I)"
  unfolding generic_over_def filter_on_def
proof (intro conjI ballI allI impI)
  show "I \<subseteq> Q" unfolding I_def by blast
  show "I \<noteq> 0" using I_top by blast
  show "c \<in> I" if "b \<in> I" "c \<in> Q" "\<langle>b,c\<rangle> \<in> Q_leq" for b c
    using that Q_C unfolding Q_leq_iff by (blast intro: I_leq)
  show "\<exists>d\<in>I. \<langle>d,b\<rangle> \<in> Q_leq \<and> \<langle>d,c\<rangle> \<in> Q_leq" if b: "b \<in> I" and c: "c \<in> I" for b c
  proof
    note bC = I_C [OF b] and cC = I_C [OF c]
    show i: "C_inf(b,c) \<in> I" using I_inf [OF bC cC] b c by blast
    show "\<langle>C_inf(b,c),b\<rangle> \<in> Q_leq \<and> \<langle>C_inf(b,c),c\<rangle> \<in> Q_leq"
      using C_inf [OF bC cC] b c i unfolding Q_leq_iff is_inf_def I_def by blast
  qed
  fix D assume D: "HOD_in(V,D) \<and> dense_in(Q,Q_leq,D)"
  then have DH: "HOD_in(V,D)" and DQ: "D \<subseteq> Q" and dense: "\<forall>p\<in>Q. \<exists>d\<in>D. \<langle>d,p\<rangle> \<in> Q_leq" unfolding dense_in_def by blast+
  have DC: "D \<subseteq> C" using DQ Q_C by blast
  have "neg(D) = C_bot"
  proof (rule ccontr)
    assume "neg(D) \<noteq> C_bot"
    then have "neg(D) \<in> Q" unfolding Q_def using neg_C [OF DH DC] by blast
    then obtain d where d: "d \<in> D" "\<langle>d,neg(D)\<rangle> \<in> Q_leq" using dense by blast
    have dC: "d \<in> C" using d(1) DC by blast
    have "d = C_bot"
    proof (rule C_eqI [OF dC C_closed(2)])
      fix Y assume Y: "Y \<in> Grounds"
      have "value(Y,d) \<subseteq> value(Y,neg(D))" using d(2) Y unfolding Q_leq_iff C_leq_iff by blast
      then have "value(Y,d) \<subseteq> none_below(Fn(Y),Fn_order(Y),value(Y,d))"
        unfolding value_neg [OF DH DC Y] none_below_def using d(1) by blast
      then have "value(Y,d) = 0"
        unfolding none_below_def using forcing_notionD(2) [OF Fn_notion] open_D(2) [OF value_open] by blast
      then show "value(Y,d) = value(Y,C_bot)" unfolding value_ops(2) [OF Y] .
    qed
    then show False using d(1) DQ unfolding Q_def by blast
  qed
  moreover have "C_bot \<notin> I" unfolding I_def Q_def by blast
  ultimately have "neg(D) \<notin> I" by simp
  then show "D \<inter> I \<noteq> 0" using I_neg [OF DH DC] by blast
qed

section \<open>The values of the names\<close>

lemma X_trans: "x \<in> X \<Longrightarrow> y \<in> x \<Longrightarrow> y \<in> X"
  using GroundsD(4) [OF X] unfolding Transset_def by blast

lemma gen_X: "i \<in> nat \<Longrightarrow> G.gen`i \<in> X"
  by (rule apply_type [OF G.gen_type])

lemma X_gen: "x \<in> X \<Longrightarrow> \<exists>i\<in>nat. G.gen`i = x"
  using G.gen_surj unfolding surj_def by blast

lemma I_rkt: assumes \<beta>: "Ord(\<beta>)" shows "\<forall>j\<in>nat. rkt(\<beta>)`j \<in> I \<longleftrightarrow> rank(G.gen`j) \<subseteq> \<beta>"
  using \<beta>
proof (induct \<beta> rule: trans_induct)
  case (step \<beta>)
  have C: "\<forall>\<xi>\<in>\<beta>. \<forall>k\<in>nat. rkt(\<xi>)`k \<in> C" using rkt_C Ord_in_Ord [OF step(1)] by blast
  show ?case
  proof
    fix j assume j: "j \<in> nat"
    let ?X = "\<lambda>k. {neg({gtest(k,j)})} \<union> {rkt(\<xi>)`k. \<xi> \<in> \<beta>}"
    have X: "neg(?X(k)) \<notin> I \<longleftrightarrow> (G.gen`k \<in> G.gen`j \<longrightarrow> (\<exists>\<xi>\<in>\<beta>. rank(G.gen`k) \<subseteq> \<xi>))" if k: "k \<in> nat" for k
    proof -
      have "neg(?X(k)) \<in> I \<longleftrightarrow> (\<forall>b\<in>?X(k). b \<notin> I)" by (rule I_neg [OF rkt_sets(1,2) [OF step(1) C j k]])
      also have "\<dots> \<longleftrightarrow> neg({gtest(k,j)}) \<notin> I \<and> (\<forall>\<xi>\<in>\<beta>. rkt(\<xi>)`k \<notin> I)" by blast
      also have "\<dots> \<longleftrightarrow> G.gen`k \<in> G.gen`j \<and> (\<forall>\<xi>\<in>\<beta>. \<not> rank(G.gen`k) \<subseteq> \<xi>)"
        using I_not [OF gtest_C [OF k j]] I_gtest [OF k j] step(2) k by simp
      finally show ?thesis by blast
    qed
    have "rkt(\<beta>)`j \<in> I \<longleftrightarrow> (\<forall>b\<in>{neg(?X(k)). k \<in> nat}. b \<notin> I)"
      unfolding rkt_apply [OF j] by (rule I_neg [OF rkt_sets(3,4) [OF step(1) C j]])
    also have "\<dots> \<longleftrightarrow> (\<forall>k\<in>nat. neg(?X(k)) \<notin> I)" by blast
    also have "\<dots> \<longleftrightarrow> (\<forall>k\<in>nat. G.gen`k \<in> G.gen`j \<longrightarrow> (\<exists>\<xi>\<in>\<beta>. rank(G.gen`k) \<subseteq> \<xi>))" using X by simp
    also have "\<dots> \<longleftrightarrow> rank(G.gen`j) \<subseteq> \<beta>"
    proof
      assume h: "\<forall>k\<in>nat. G.gen`k \<in> G.gen`j \<longrightarrow> (\<exists>\<xi>\<in>\<beta>. rank(G.gen`k) \<subseteq> \<xi>)"
      show "rank(G.gen`j) \<subseteq> \<beta>"
      proof
        fix \<zeta> assume "\<zeta> \<in> rank(G.gen`j)"
        then obtain y where y: "y \<in> G.gen`j" "\<zeta> \<in> succ(rank(y))" by (subst (asm) rank) blast
        from X_gen [OF X_trans [OF gen_X [OF j] y(1)]] obtain k where k: "k \<in> nat" "G.gen`k = y" by blast
        then obtain \<xi> where \<xi>: "\<xi> \<in> \<beta>" "rank(y) \<subseteq> \<xi>" using h y(1) by blast
        have o\<xi>: "Ord(\<xi>)" using step(1) \<xi>(1) by (rule Ord_in_Ord)
        have "rank(y) \<le> \<xi>" using \<xi>(2) o\<xi> by (rule subset_imp_le) (rule Ord_rank)
        moreover have "\<zeta> \<le> rank(y)" using y(2) by (rule ltI) simp
        ultimately have "\<zeta> \<le> \<xi>" by (rule le_trans [rotated])
        also have "\<xi> < \<beta>" using \<xi>(1) step(1) by (rule ltI)
        finally show "\<zeta> \<in> \<beta>" by (rule ltD)
      qed
    next
      assume h: "rank(G.gen`j) \<subseteq> \<beta>"
      show "\<forall>k\<in>nat. G.gen`k \<in> G.gen`j \<longrightarrow> (\<exists>\<xi>\<in>\<beta>. rank(G.gen`k) \<subseteq> \<xi>)"
        using h ltD [OF rank_lt] by blast
    qed
    finally show "rkt(\<beta>)`j \<in> I \<longleftrightarrow> rank(G.gen`j) \<subseteq> \<beta>" .
  qed
qed

lemma I_coef: "Ord(\<beta>) \<Longrightarrow> j \<in> nat \<Longrightarrow> i \<in> nat \<Longrightarrow> coef(\<beta>,j,i) \<in> I \<longleftrightarrow> rank(G.gen`j) \<subseteq> \<beta> \<and> G.gen`j \<in> G.gen`i"
  unfolding coef_def using I_inf [OF rkt_C [THEN bspec] gtest_C] I_rkt I_gtest by simp

lemma val_nm: assumes \<alpha>: "Ord(\<alpha>)" shows "\<forall>i\<in>nat. val(I,nm(\<alpha>)`i) = {y \<in> G.gen`i. rank(y) \<in> \<alpha>}"
  using \<alpha>
proof (induct \<alpha> rule: trans_induct)
  case (step \<alpha>)
  show ?case
  proof
    fix i assume i: "i \<in> nat"
    show "val(I,nm(\<alpha>)`i) = {y \<in> G.gen`i. rank(y) \<in> \<alpha>}"
    proof (intro equalityI subsetI)
      fix x assume "x \<in> val(I,nm(\<alpha>)`i)"
      then obtain \<sigma> b where s: "\<langle>\<sigma>,b\<rangle> \<in> nm(\<alpha>)`i" "b \<in> I" "x = val(I,\<sigma>)" unfolding val_mem by blast
      then obtain \<beta> j where b: "\<beta> \<in> \<alpha>" "j \<in> nat" "\<sigma> = nm(\<beta>)`j" "b = coef(\<beta>,j,i)" unfolding nm_mem [OF i] by blast
      have o\<beta>: "Ord(\<beta>)" using step(1) b(1) by (rule Ord_in_Ord)
      have r: "rank(G.gen`j) \<subseteq> \<beta>" "G.gen`j \<in> G.gen`i" using s(2) unfolding b(4) I_coef [OF o\<beta> b(2) i] by blast+
      have "x = {y \<in> G.gen`j. rank(y) \<in> \<beta>}" using step(2) [OF b(1)] b(2) unfolding s(3) b(3) by blast
      also have "\<dots> = G.gen`j" using r(1) ltD [OF rank_lt] by blast
      finally have x: "x = G.gen`j" .
      have "rank(G.gen`j) \<le> \<beta>" using r(1) o\<beta> by (rule subset_imp_le) (rule Ord_rank)
      also have "\<beta> < \<alpha>" using b(1) step(1) by (rule ltI)
      finally have "rank(x) \<in> \<alpha>" unfolding x by (rule ltD)
      then show "x \<in> {y \<in> G.gen`i. rank(y) \<in> \<alpha>}" using r(2) unfolding x by blast
    next
      fix x assume "x \<in> {y \<in> G.gen`i. rank(y) \<in> \<alpha>}"
      then have x: "x \<in> G.gen`i" "rank(x) \<in> \<alpha>" by blast+
      from X_gen [OF X_trans [OF gen_X [OF i] x(1)]] obtain j where j: "j \<in> nat" "G.gen`j = x" by blast
      let ?\<beta> = "rank(x)"
      have c: "coef(?\<beta>,j,i) \<in> I" unfolding I_coef [OF Ord_rank j(1) i] j(2) using x(1) by blast
      then have "coef(?\<beta>,j,i) \<noteq> C_bot" unfolding I_def Q_def by blast
      then have m: "\<langle>nm(?\<beta>)`j,coef(?\<beta>,j,i)\<rangle> \<in> nm(\<alpha>)`i" unfolding nm_mem [OF i] using x(2) j(1) by blast
      have "val(I,nm(?\<beta>)`j) = {y \<in> G.gen`j. rank(y) \<in> ?\<beta>}" using step(2) [OF x(2)] j(1) by blast
      also have "\<dots> = x" unfolding j(2) using ltD [OF rank_lt] by blast
      finally have v: "x = val(I,nm(?\<beta>)`j)" ..
      show "x \<in> val(I,nm(\<alpha>)`i)" unfolding val_mem by (intro exI conjI, rule m, rule c, rule v)
    qed
  qed
qed

lemma val_nm_top: assumes i: "i \<in> nat" shows "val(I,nm(\<eta>)`i) = G.gen`i"
proof -
  have r: "rank(y) \<in> \<eta>" if "y \<in> G.gen`i" for y
    using GroundsD(2) [OF X] X_trans [OF gen_X [OF i] that] Seg_iff [OF \<eta>(1), of y V] by blast
  have "val(I,nm(\<eta>)`i) = {y \<in> G.gen`i. rank(y) \<in> \<eta>}" by (rule bspec [OF val_nm [OF \<eta>(1)] i])
  also have "\<dots> = G.gen`i" using r by blast
  finally show ?thesis .
qed

theorem val_X_name: "val(I,X_name) = X"
proof (rule equality_iffI)
  fix x
  have "x \<in> val(I,X_name) \<longleftrightarrow> (\<exists>i\<in>nat. x = val(I,nm(\<eta>)`i))" unfolding val_mem X_name_def using I_top by blast
  also have "\<dots> \<longleftrightarrow> (\<exists>i\<in>nat. x = G.gen`i)" using val_nm_top by simp
  also have "\<dots> \<longleftrightarrow> x \<in> X" using X_gen gen_X by blast
  finally show "x \<in> val(I,X_name) \<longleftrightarrow> x \<in> X" .
qed

section \<open>The symmetric extension is \<open>H(X)\<close>\<close>

interpretation E: symmetric_generic "HOD_in(V)" Q Q_leq C_top I Gp Flt
  by unfold_locales (rule Q_H Q_leq_H Q_notion I_generic Q_system)+

lemma X_in_extension: "Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,X)"
  unfolding Symmetric_extension_def
  by (intro exI conjI, rule X_name_H, rule X_name_HS, rule val_X_name [symmetric])

text \<open>One inclusion: the symmetric extension is an inner model that includes \<open>H\<close> and has \<open>X\<close> as an element.\<close>

lemma N_in_symmetric: "NX(x) \<Longrightarrow> Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,x)"
  by (rule Adjoin_least [OF HOD_inner_model E.symmetric_model E.ground_in_extension X_in_extension])

text \<open>For the other inclusion, let \<open>s\<close> be a finite support of the name \<open>\<sigma>\<close>. The value of \<open>\<sigma>\<close> is determined by the entries of
  \<open>g\<close> at \<open>s\<close>. The function \<open>Kf\<close> computes it in \<open>H(X)\<close>: \<open>Kf(\<sigma>)`p\<close> is the set of all \<open>Kf(\<nu>)`q\<close> such that \<open>\<langle>\<nu>,b\<rangle> \<in> \<sigma>\<close>,
  \<open>q\<close> is an extension of \<open>p\<close> in the value of \<open>b\<close> at \<open>X\<close>, and the domain of \<open>q\<close> is a support of \<open>\<nu>\<close>.\<close>

definition support :: "[i,i] \<Rightarrow> o"
  where "support(\<sigma>,s) \<equiv> \<forall>f\<in>Perms. (\<forall>i\<in>s. f`i = i) \<longrightarrow> act(aut(f),\<sigma>) = \<sigma>"

definition Kf :: "i \<Rightarrow> i"
  where "Kf \<equiv> Vrecursor(\<lambda>h \<sigma>. \<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>.
    {(h`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"

lemma Kf_eq: "Kf(\<sigma>) = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>.
    {Kf(fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"
proof -
  let ?h = "\<lambda>x\<in>Vset(rank(\<sigma>)). Kf(x)"
  have h: "?h`fst(z) = Kf(fst(z))" if "z \<in> \<sigma>" for z using fst_rank [OF that] by simp
  have "Kf(\<sigma>) = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>. {(?h`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"
    by (rule def_Vrecursor [OF Kf_def])
  also have "\<dots> = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>. {Kf(fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"
    by (rule lam_cong [OF refl], rule UN_cong [OF refl]) (simp only: h)
  finally show ?thesis .
qed

lemma Kf_mem:
  assumes p: "p \<in> Fn(X)"
  shows "y \<in> Kf(\<sigma>)`p \<longleftrightarrow> (\<exists>z\<in>\<sigma>. \<exists>q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q)) \<and> y = Kf(fst(z))`q)"
proof -
  have e: "Kf(\<sigma>)`p = (\<Union>z\<in>\<sigma>. {Kf(fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"
    by (subst Kf_eq) (rule beta [OF p])
  show ?thesis unfolding e by blast
qed

lemma FN_aut_N [closure]: "FN(NX,A) \<Longrightarrow> FN(NX, \<lambda>e. aut(A(e)))"
  by (rule G.FN_app1 [of aut], unfold aut_def cact_def, intro closure G.FN_const [OF H_N [OF Q_H]])

lemma SEP_support_N [closure]: "FN(NX,A) \<Longrightarrow> FN(NX,B) \<Longrightarrow> SEP(NX, \<lambda>e. support(A(e),B(e)))"
  by (rule G.SEP_app2 [of support], unfold support_def, intro closure)

lemma Kf_N: assumes \<sigma>: "NX(\<sigma>)" shows "NX(Kf(\<sigma>))"
proof -
  have "FN(NX, \<lambda>d. Kf(fst(d)))"
  proof (rule G.rank_recursion [of "\<lambda>\<sigma> h e. \<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>.
      {(h`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}}" "\<lambda>\<sigma> e. {fst(z). z \<in> \<sigma>}" "\<lambda>\<sigma> e. Kf(\<sigma>)"])
    show "FN(NX, \<lambda>d. \<lambda>p\<in>Fn(X). \<Union>z\<in>fst(d).
        {(fst(snd(d))`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})"
      by (intro closure G.FN_const [OF G.XN])
    show "FN(NX, \<lambda>d. {fst(z). z \<in> fst(d)})" by (intro closure)
    show "rank(y) < rank(\<sigma>)" if "y \<in> {fst(z). z \<in> \<sigma>}" for \<sigma> y using that fst_rank by blast
    show "Kf(\<sigma>) = (\<lambda>p\<in>Fn(X). \<Union>z\<in>\<sigma>. {((\<lambda>y\<in>{fst(z). z \<in> \<sigma>}. Kf(y))`fst(z))`q. q \<in> {q\<in>Fn(X). p \<subseteq> q \<and>
        q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q))}})" for \<sigma>
    proof -
      have h: "(\<lambda>y\<in>{fst(z). z \<in> \<sigma>}. Kf(y))`fst(z) = Kf(fst(z))" if "z \<in> \<sigma>" for z using RepFunI [OF that, of fst] by (rule beta)
      show ?thesis by (rule trans [OF Kf_eq], rule lam_cong [OF refl], rule UN_cong [OF refl]) (simp only: h)
    qed
  qed
  from G.FN_N [OF this G.N_pair [OF \<sigma> G.N_0]] show ?thesis by simp
qed

text \<open>Supports\<close>

lemma support_mono: "support(\<sigma>,s) \<Longrightarrow> s \<subseteq> t \<Longrightarrow> support(\<sigma>,t)"
  unfolding support_def by blast

lemma support_act: assumes f: "f \<in> Perms" and n: "P_name(Q,\<sigma>)" and s: "s \<subseteq> nat"
  shows "support(act(aut(f),\<sigma>),{f`i. i \<in> s}) \<longleftrightarrow> support(\<sigma>,s)"
proof -
  have one: "support(act(aut(f),\<sigma>),{f`i. i \<in> s})" if f: "f \<in> Perms" and n: "P_name(Q,\<sigma>)" and s: "s \<subseteq> nat" and h: "support(\<sigma>,s)" for f \<sigma> s
    unfolding support_def
  proof (intro ballI impI)
    fix g assume g: "g \<in> Perms" "\<forall>i\<in>{f`i. i \<in> s}. g`i = i"
    have "aut(g) \<in> Fix({f`i. i \<in> s})" unfolding Fix_def using g by blast
    from Fix_conj [OF f s this] obtain h' where h': "h' \<in> Perms" "\<forall>i\<in>s. h'`i = i" "aut(g) = aut(f) O (aut(h') O converse(aut(f)))"
      unfolding Fix_def by blast
    note af = aut_automorphism [OF f] and ah = aut_automorphism [OF h'(1)]
    have fn: "P_name(Q,act(aut(f),\<sigma>))" using act_name [OF aut_type [OF f]] n by blast
    have "act(aut(g),act(aut(f),\<sigma>)) = act(aut(f),act(aut(h') O converse(aut(f)),act(aut(f),\<sigma>)))"
      unfolding h'(3) using act_comp [OF comp_fun [OF automorphismD(3) [OF af] aut_type [OF h'(1)]]] fn by blast
    also have "act(aut(h') O converse(aut(f)),act(aut(f),\<sigma>)) = act(aut(h'),act(converse(aut(f)),act(aut(f),\<sigma>)))"
      using act_comp [OF automorphismD(3) [OF af]] fn by blast
    also have "act(converse(aut(f)),act(aut(f),\<sigma>)) = \<sigma>" by (rule act_inverse(1) [OF af n])
    also have "act(aut(h'),\<sigma>) = \<sigma>" using h h'(1,2) unfolding support_def by blast
    finally show "act(aut(g),act(aut(f),\<sigma>)) = act(aut(f),\<sigma>)" .
  qed
  show ?thesis
  proof
    assume h: "support(act(aut(f),\<sigma>),{f`i. i \<in> s})"
    note c = Perms_converse [OF f]
    have fn: "P_name(Q,act(aut(f),\<sigma>))" using act_name [OF aut_type [OF f]] n by blast
    have fs: "{f`i. i \<in> s} \<subseteq> nat" using PermsD(4) [OF f] s by blast
    have "{converse(f)`i. i \<in> {f`i. i \<in> s}} = {i. i \<in> s}" unfolding RepFun_twice
      by (rule RepFun_cong [OF refl]) (use Perms_inverse(1) [OF f] s in blast)
    moreover have "act(aut(converse(f)),act(aut(f),\<sigma>)) = \<sigma>" unfolding aut_converse [OF f] by (rule act_inverse(1) [OF aut_automorphism [OF f] n])
    ultimately show "support(\<sigma>,s)" using one [OF c fn fs h] by simp
  qed (rule one [OF f n s])
qed

lemma HS_support: assumes "HS_name(Q,Gp,Flt,\<sigma>)" shows "\<exists>s\<in>Fin(nat). support(\<sigma>,s)"
proof -
  from assms have "stabilizer(Gp,\<sigma>) \<in> Flt" unfolding HS_name_def by blast
  from FltD(4) [OF this] obtain s where s: "s \<in> Fin(nat)" "Fix(s) \<subseteq> stabilizer(Gp,\<sigma>)" by blast
  have "support(\<sigma>,s)" unfolding support_def
  proof (intro ballI impI)
    fix f assume "f \<in> Perms" "\<forall>i\<in>s. f`i = i"
    then have "aut(f) \<in> Fix(s)" unfolding Fix_def by blast
    then show "act(aut(f),\<sigma>) = \<sigma>" using s(2) unfolding stabilizer_def by blast
  qed
  then show ?thesis using s(1) by blast
qed

lemma HS_sub: assumes "HS_name(Q,Gp,Flt,\<sigma>)" "z \<in> \<sigma>" shows "z = \<langle>fst(z),snd(z)\<rangle>" "snd(z) \<in> Q" "HS_name(Q,Gp,Flt,fst(z))"
proof -
  from assms(1) obtain T where T: "\<sigma> \<in> T" "\<forall>\<rho>\<in>T. \<rho> \<subseteq> T \<times> Q \<and> stabilizer(Gp,\<rho>) \<in> Flt" unfolding HS_name_def by blast
  have "z \<in> T \<times> Q" using T assms(2) by blast
  then have z: "z = \<langle>fst(z),snd(z)\<rangle>" "fst(z) \<in> T" "snd(z) \<in> Q" by auto
  show "z = \<langle>fst(z),snd(z)\<rangle>" "snd(z) \<in> Q" by (rule z)+
  show "HS_name(Q,Gp,Flt,fst(z))" unfolding HS_name_def using z(2) T(2) by blast
qed

text \<open>The function \<open>Kf\<close> is invariant under permutations.\<close>

lemma Kf_shift: assumes f: "f \<in> Perms" shows "P_name(Q,\<sigma>) \<longrightarrow> (\<forall>p\<in>Fn(X). Kf(act(aut(f),\<sigma>))`shift(f,p) = Kf(\<sigma>)`p)"
proof (rule name_induct [of _ \<sigma>], intro impI ballI)
  fix \<sigma> p
  assume IH: "\<And>\<nu> b. \<langle>\<nu>,b\<rangle> \<in> \<sigma> \<Longrightarrow> P_name(Q,\<nu>) \<longrightarrow> (\<forall>p\<in>Fn(X). Kf(act(aut(f),\<nu>))`shift(f,p) = Kf(\<nu>)`p)"
    and n: "P_name(Q,\<sigma>)" and p: "p \<in> Fn(X)"
  have fp: "shift(f,p) \<in> Fn(X)" by (rule shift_Fn [OF f p])
  have key: "(p \<subseteq> q \<and> q \<in> value(X,b) \<and> support(\<nu>,domain(q)) \<and> y = Kf(\<nu>)`q) \<longleftrightarrow>
      (shift(f,p) \<subseteq> shift(f,q) \<and> shift(f,q) \<in> value(X,aut(f)`b) \<and> support(act(aut(f),\<nu>),domain(shift(f,q))) \<and>
        y = Kf(act(aut(f),\<nu>))`shift(f,q))"
    if s: "\<langle>\<nu>,b\<rangle> \<in> \<sigma>" and q: "q \<in> Fn(X)" for \<nu> b q y
  proof -
    have nb: "b \<in> Q" "P_name(Q,\<nu>)" using P_name_pair [OF n s] by blast+
    have 1: "p \<subseteq> q \<longleftrightarrow> shift(f,p) \<subseteq> shift(f,q)"
      using automorphismD(5) [OF Fn_auto [OF f] q p] q p fp shift_Fn [OF f q] unfolding Fn_auto_def Fn_order_iff by simp
    have 2: "q \<in> value(X,b) \<longleftrightarrow> shift(f,q) \<in> value(X,aut(f)`b)"
      unfolding aut_apply [OF nb(1)] using value_cact [OF f Q_C [OF nb(1)] X q] by blast
    have 3: "support(\<nu>,domain(q)) \<longleftrightarrow> support(act(aut(f),\<nu>),domain(shift(f,q)))"
      unfolding shift_domain [OF FnD(1) [OF q]] using support_act [OF f nb(2) FinD [OF Fn_domain [OF q]]] by blast
    have 4: "Kf(act(aut(f),\<nu>))`shift(f,q) = Kf(\<nu>)`q" using IH [OF s] nb(2) q by blast
    show ?thesis unfolding 4 using 1 2 3 by blast
  qed
  show "Kf(act(aut(f),\<sigma>))`shift(f,p) = Kf(\<sigma>)`p"
  proof (rule equality_iffI)
    fix y
    show "y \<in> Kf(act(aut(f),\<sigma>))`shift(f,p) \<longleftrightarrow> y \<in> Kf(\<sigma>)`p" unfolding Kf_mem [OF fp] Kf_mem [OF p]
    proof
      assume "\<exists>z\<in>act(aut(f),\<sigma>). \<exists>q\<in>Fn(X). shift(f,p) \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q)) \<and> y = Kf(fst(z))`q"
      then obtain z q where z: "z \<in> act(aut(f),\<sigma>)" and q: "q \<in> Fn(X)"
        and h: "shift(f,p) \<subseteq> q" "q \<in> value(X,snd(z))" "support(fst(z),domain(q))" "y = Kf(fst(z))`q" by blast
      from act_pair_D [OF n z] obtain \<nu> b where s: "\<langle>\<nu>,b\<rangle> \<in> \<sigma>" "z = \<langle>act(aut(f),\<nu>),aut(f)`b\<rangle>" by blast
      let ?q = "shift(converse(f),q)"
      have q': "?q \<in> Fn(X)" "shift(f,?q) = q" using shift_Fn [OF Perms_converse [OF f] q] shift_inverse(2) [OF f q] by blast+
      have "p \<subseteq> ?q \<and> ?q \<in> value(X,b) \<and> support(\<nu>,domain(?q)) \<and> y = Kf(\<nu>)`?q"
        unfolding key [OF s(1) q'(1)] q'(2) using h unfolding s(2) by simp
      then show "\<exists>z\<in>\<sigma>. \<exists>q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q)) \<and> y = Kf(fst(z))`q"
        by (intro bexI [OF _ s(1)] bexI [OF _ q'(1)]) simp
    next
      assume "\<exists>z\<in>\<sigma>. \<exists>q\<in>Fn(X). p \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q)) \<and> y = Kf(fst(z))`q"
      then obtain z q where z: "z \<in> \<sigma>" and q: "q \<in> Fn(X)"
        and h: "p \<subseteq> q" "q \<in> value(X,snd(z))" "support(fst(z),domain(q))" "y = Kf(fst(z))`q" by blast
      from P_name_mem [OF n z] obtain \<nu> b where s: "z = \<langle>\<nu>,b\<rangle>" by blast
      have s': "\<langle>\<nu>,b\<rangle> \<in> \<sigma>" using z unfolding s .
      have "shift(f,p) \<subseteq> shift(f,q) \<and> shift(f,q) \<in> value(X,aut(f)`b) \<and> support(act(aut(f),\<nu>),domain(shift(f,q))) \<and>
          y = Kf(act(aut(f),\<nu>))`shift(f,q)"
        unfolding key [OF s' q, symmetric] using h unfolding s by simp
      then show "\<exists>z\<in>act(aut(f),\<sigma>). \<exists>q\<in>Fn(X). shift(f,p) \<subseteq> q \<and> q \<in> value(X,snd(z)) \<and> support(fst(z),domain(q)) \<and> y = Kf(fst(z))`q"
        by (intro bexI [OF _ act_pair_I [OF s']] bexI [OF _ shift_Fn [OF f q]]) simp
    qed
  qed
qed

text \<open>The value of a hereditarily symmetric name is computed by \<open>Kf\<close>.\<close>

lemma HS_act: assumes f: "f \<in> Perms" and h: "HS_name(Q,Gp,Flt,\<sigma>)" and m: "HOD_in(V,\<sigma>)" shows "HS_name(Q,Gp,Flt,act(aut(f),\<sigma>))"
proof -
  have a: "aut(f) \<in> Gp" unfolding Gp_def using f by blast
  from E.HS_HN [OF h m] obtain \<xi> where \<xi>: "Ord(\<xi>)" "\<sigma> \<in> HN(HOD_in(V),Q,Gp,Flt,\<xi>)" by blast
  have "act(aut(f),\<sigma>) \<in> HN(HOD_in(V),Q,Gp,Flt,\<xi>)" using E.HN_act [OF a \<xi>(1)] \<xi>(2) by blast
  then show ?thesis by (rule HN_HS [OF \<xi>(1)])
qed

lemma name_mem_H: "HOD_in(V,\<sigma>) \<Longrightarrow> z \<in> \<sigma> \<Longrightarrow> HOD_in(V,fst(z))"
  using H.N_fst HOD_mem by blast

theorem Kf_val:
  "HS_name(Q,Gp,Flt,\<sigma>) \<and> HOD_in(V,\<sigma>) \<longrightarrow> (\<forall>p\<in>G. support(\<sigma>,domain(p)) \<longrightarrow> Kf(\<sigma>)`p = val(I,\<sigma>))"
proof (rule name_induct [of _ \<sigma>], intro impI ballI, elim conjE)
  fix \<sigma> p
  assume IH: "\<And>\<nu> b. \<langle>\<nu>,b\<rangle> \<in> \<sigma> \<Longrightarrow> HS_name(Q,Gp,Flt,\<nu>) \<and> HOD_in(V,\<nu>) \<longrightarrow> (\<forall>p\<in>G. support(\<nu>,domain(p)) \<longrightarrow> Kf(\<nu>)`p = val(I,\<nu>))"
    and h: "HS_name(Q,Gp,Flt,\<sigma>)" "HOD_in(V,\<sigma>)" and p: "p \<in> G" and sp: "support(\<sigma>,domain(p))"
  have pF: "p \<in> Fn(X)" by (rule G.G_P [OF p])
  show "Kf(\<sigma>)`p = val(I,\<sigma>)"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> Kf(\<sigma>)`p"
    then obtain z q where z: "z \<in> \<sigma>" and q: "q \<in> Fn(X)"
      and c: "p \<subseteq> q" "q \<in> value(X,snd(z))" "support(fst(z),domain(q))" "y = Kf(fst(z))`q" unfolding Kf_mem [OF pF] by blast
    note zd = HS_sub [OF h(1) z] and zH = name_mem_H [OF h(2) z]
    let ?\<nu> = "fst(z)" and ?b = "snd(z)"
    have s: "\<langle>?\<nu>,?b\<rangle> \<in> \<sigma>" using z zd(1) by simp
    from G.homogeneous [OF p q c(1)] obtain f where f: "f \<in> Perms" "\<forall>i\<in>domain(p). f`i = i" "shift(f,q) \<in> G" by blast
    have "act(aut(f),\<sigma>) = \<sigma>" using sp f(1,2) unfolding support_def by blast
    then have s': "\<langle>act(aut(f),?\<nu>),aut(f)`?b\<rangle> \<in> \<sigma>" using act_pair_I [OF s, of "aut(f)"] by simp
    have "shift(f,q) \<in> value(X,cact(f,?b))" using value_cact [OF f(1) Q_C [OF zd(2)] X q] c(2) by blast
    then have "cact(f,?b) \<in> I" unfolding I_iff [OF cact_C [OF f(1) Q_C [OF zd(2)]]] using f(3) by blast
    then have bI: "aut(f)`?b \<in> I" unfolding aut_apply [OF zd(2)] .
    have n: "P_name(Q,?\<nu>)" by (rule HS_P_name [OF zd(3)])
    have "support(act(aut(f),?\<nu>),domain(shift(f,q)))"
      unfolding shift_domain [OF FnD(1) [OF q]] using support_act [OF f(1) n FinD [OF Fn_domain [OF q]]] c(3) by blast
    moreover have "HS_name(Q,Gp,Flt,act(aut(f),?\<nu>))" by (rule HS_act [OF f(1) zd(3) zH])
    moreover have "HOD_in(V,act(aut(f),?\<nu>))" using name_mem_H [OF h(2) s'] by simp
    ultimately have "Kf(act(aut(f),?\<nu>))`shift(f,q) = val(I,act(aut(f),?\<nu>))" using IH [OF s'] f(3) by blast
    moreover have "Kf(act(aut(f),?\<nu>))`shift(f,q) = Kf(?\<nu>)`q" using Kf_shift [OF f(1), of ?\<nu>] n q by blast
    ultimately have y: "y = val(I,act(aut(f),?\<nu>))" unfolding c(4) by simp
    show "y \<in> val(I,\<sigma>)" unfolding val_mem by (intro exI conjI, rule s', rule bI, rule y)
  next
    fix y assume "y \<in> val(I,\<sigma>)"
    then obtain \<nu> b where s: "\<langle>\<nu>,b\<rangle> \<in> \<sigma>" "b \<in> I" "y = val(I,\<nu>)" unfolding val_mem by blast
    have zd: "b \<in> Q" "HS_name(Q,Gp,Flt,\<nu>)" using HS_sub(2,3) [OF h(1) s(1)] by simp_all
    have zH: "HOD_in(V,\<nu>)" using name_mem_H [OF h(2) s(1)] by simp
    from s(2) obtain r where r: "r \<in> G" "r \<in> value(X,b)" unfolding I_def by blast
    from HS_support [OF zd(2)] obtain t where t: "t \<in> Fin(nat)" "support(\<nu>,t)" by blast
    from G.G_covers [OF t(1)] obtain u where u: "u \<in> G" "t \<subseteq> domain(u)" by blast
    from G.G_common [OF p r(1)] obtain v where v: "v \<in> G" "p \<subseteq> v" "r \<subseteq> v" unfolding Fn_order_iff by blast
    from G.G_common [OF v(1) u(1)] obtain q where q: "q \<in> G" "v \<subseteq> q" "u \<subseteq> q" unfolding Fn_order_iff by blast
    have qF: "q \<in> Fn(X)" by (rule G.G_P [OF q(1)])
    have "\<langle>q,r\<rangle> \<in> Fn_order(X)" unfolding Fn_order_iff using qF G.G_P [OF r(1)] v(3) q(2) by blast
    then have 1: "q \<in> value(X,b)" using open_D(1) [OF value_open r(2) qF] by blast
    have "t \<subseteq> domain(q)" using u(2) domain_mono [OF q(3)] by (rule subset_trans)
    with t(2) have 2: "support(\<nu>,domain(q))" by (rule support_mono)
    have "Kf(\<nu>)`q = y" using IH [OF s(1)] zd(2) zH q(1) 2 unfolding s(3) by blast
    moreover have "p \<subseteq> q" using v(2) q(2) by blast
    ultimately show "y \<in> Kf(\<sigma>)`p" unfolding Kf_mem [OF pF]
      by (intro bexI [OF _ s(1)] bexI [OF _ qF]) (use 1 2 in simp)
  qed
qed

lemma symmetric_in_N: assumes x: "Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,x)" shows "NX(x)"
proof -
  from x obtain \<sigma> where \<sigma>: "HOD_in(V,\<sigma>)" "HS_name(Q,Gp,Flt,\<sigma>)" "x = val(I,\<sigma>)" unfolding Symmetric_extension_def by blast
  from HS_support [OF \<sigma>(2)] obtain s where s: "s \<in> Fin(nat)" "support(\<sigma>,s)" by blast
  from G.G_covers [OF s(1)] obtain p where p: "p \<in> G" "s \<subseteq> domain(p)" by blast
  have "support(\<sigma>,domain(p))" using s(2) p(2) by (rule support_mono)
  then have "x = Kf(\<sigma>)`p" using Kf_val [of \<sigma>] \<sigma> p(1) by simp
  moreover have "NX(Kf(\<sigma>)`p)"
    by (rule G.N_by, intro closure G.FN_const [OF Kf_N [OF H_N [OF \<sigma>(1)]]] G.FN_const [OF G.mem_N [OF G.G_P [OF p(1)] G.PM]])
  ultimately show ?thesis by simp
qed

text \<open>\<open>H[I]\<^sub>\<S> = H(X)\<close>\<close>

theorem symmetric_extension_eq: "Symmetric_extension(HOD_in(V),Q,Gp,Flt,I,x) \<longleftrightarrow> NX(x)"
  using N_in_symmetric symmetric_in_N by blast

section \<open>The full extension is \<open>H(X)[g]\<close>\<close>

lemma I_in_extension: "Extension(NX,Fn(X),G,I)"
proof -
  interpret F: inner "Extension(NX,Fn(X),G)" by unfold_locales (rule G.extension_model)
  note g = G.extension_ground
  have "I = {b\<in>Q. \<exists>p\<in>G. p \<in> (\<Union>t\<in>b. ev(X,t))}" unfolding I_def value_def ..
  also have "Extension(NX,Fn(X),G,\<dots>)"
    by (rule F.N_by, intro closure F.FN_const [OF g [OF H_N [OF Q_H]]] F.FN_const [OF G.extension_generic] F.FN_const [OF g [OF G.XN]])
  finally show ?thesis .
qed

lemma G_in_extension: "Extension(HOD_in(V),Q,I,G)"
proof -
  interpret F: inner "Extension(HOD_in(V),Q,I)" by unfold_locales (rule E.extension_model)
  note g = E.extension_ground and n = E.symmetric_in_full [OF N_in_symmetric]
  have "G.gen = (\<lambda>i\<in>nat. val(I,nm(\<eta>)`i))"
  proof -
    have "G.gen = (\<lambda>i\<in>nat. G.gen`i)" by (rule eta [OF G.gen_type, symmetric])
    also have "\<dots> = (\<lambda>i\<in>nat. val(I,nm(\<eta>)`i))" by (rule lam_cong [OF refl]) (simp add: val_nm_top)
    finally show ?thesis .
  qed
  also have "Extension(HOD_in(V),Q,I,\<dots>)"
    by (rule F.N_by, intro closure F.FN_const [OF E.extension_generic] F.FN_const [OF g [OF H.FN_N [OF FN_nm [OF H.FN_id] H.N_Ord [OF \<eta>(1)]]]])
  finally have e: "Extension(HOD_in(V),Q,I,G.gen)" .
  have "G = {p\<in>Fn(X). p \<subseteq> G.gen}" using G.G_iff by blast
  also have "Extension(HOD_in(V),Q,I,\<dots>)" by (rule F.N_by, intro closure F.FN_const [OF e] F.FN_const [OF n [OF G.XN]])
  finally show ?thesis .
qed

text \<open>\<open>H[I] = H(X)[g]\<close>\<close>

theorem extension_eq: "Extension(HOD_in(V),Q,I,x) \<longleftrightarrow> Extension(NX,Fn(X),G,x)"
proof
  assume "Extension(HOD_in(V),Q,I,x)"
  with G.extension_model G.extension_ground [OF H_N] I_in_extension show "Extension(NX,Fn(X),G,x)"
    by (rule E.extension_least)
next
  assume "Extension(NX,Fn(X),G,x)"
  with E.extension_model E.symmetric_in_full [OF N_in_symmetric] G_in_extension show "Extension(HOD_in(V),Q,I,x)"
    by (rule G.extension_least)
qed

end

end
