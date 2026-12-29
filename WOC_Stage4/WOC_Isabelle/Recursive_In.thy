theory Recursive_In
  imports Lemma_5_5
begin

text \<open>
  Functions that are recursive in an oracle.

  The definition is the usual one of Kleene. A \<open>k\<close>-ary function on \<open>\<omega>\<close> is a function from \<open>k \<rightarrow> \<omega>\<close> to \<open>\<omega>\<close>, where \<open>k \<rightarrow> \<omega>\<close> is the
  set of the \<open>k\<close>-tuples. The functions that are recursive in a set \<open>Y\<close> of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> are the members of the least
  set that contains the zero functions, the successor function, the projections and the members of \<open>Y\<close>, and that is closed
  under composition, primitive recursion and minimization.

  The rest of the file derives rules by which explicit functions and relations are recognized as recursive in \<open>Y\<close>. Several
  arguments are coded as one number with Cantor's pairing function.
\<close>

section \<open>The definition\<close>

text \<open>The \<open>(k+1)\<close>-tuple \<open>(a_0, \<dots>, a_(k-1), n)\<close>\<close>

definition snoc :: "[i,i,i] \<Rightarrow> i"
  where "snoc(k,a,n) \<equiv> cons(\<langle>k,n\<rangle>,a)"

definition recursive_closed :: "[i,i] \<Rightarrow> o"
  where "recursive_closed(Y,R) \<equiv>
    (\<forall>k\<in>\<omega>. (\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> R) \<and>
    (\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> R \<and>
    (\<forall>k\<in>\<omega>. \<forall>i\<in>k. (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> R) \<and>
    (\<forall>y\<in>Y. (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R) \<and>
    (\<forall>k\<in>\<omega>. \<forall>m\<in>\<omega>. \<forall>g h. g \<in> R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> R) \<and>
    (\<forall>k\<in>\<omega>. \<forall>g h f. g \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
      (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and>
        (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))) \<longrightarrow> f \<in> R) \<and>
    (\<forall>k\<in>\<omega>. \<forall>g f. g \<in> R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
      (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)) \<longrightarrow> f \<in> R)"

definition recursive_in :: "[i,i,i] \<Rightarrow> o"
  where "recursive_in(Y,k,f) \<equiv> k \<in> \<omega> \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and> (\<forall>R. recursive_closed(Y,R) \<longrightarrow> f \<in> R)"

text \<open>A function that is recursive is recursive in every \<open>Y\<close>.\<close>

lemma recursive_in_any: assumes "recursive_in(0,k,f)" shows "recursive_in(Y,k,f)"
  using assms unfolding recursive_in_def recursive_closed_def by blast

section \<open>Tuples\<close>

lemma snoc_type: assumes a: "a \<in> k \<rightarrow> \<omega>" and n: "n \<in> \<omega>" shows "snoc(k,a,n) \<in> succ(k) \<rightarrow> \<omega>"
proof -
  have "cons(\<langle>k,n\<rangle>,a) \<in> cons(k,k) \<rightarrow> \<omega>" using a mem_not_refl n by (rule fun_extend3)
  then show ?thesis unfolding snoc_def succ_def .
qed

lemma snoc_last: assumes a: "a \<in> k \<rightarrow> \<omega>" shows "snoc(k,a,n)`k = n"
  unfolding snoc_def using fun_extend_apply [OF a mem_not_refl] by simp

lemma snoc_old: assumes a: "a \<in> k \<rightarrow> \<omega>" and i: "i \<in> k" shows "snoc(k,a,n)`i = a`i"
proof -
  have "i \<noteq> k" using i by (blast elim: mem_irrefl)
  then show ?thesis unfolding snoc_def using fun_extend_apply [OF a mem_not_refl] by simp
qed

lemma small [simp]: "0 \<in> 1" "0 \<in> 2" "1 \<in> 2" "0 \<in> succ(2)" "1 \<in> succ(2)" "2 \<in> succ(2)" "1 \<in> \<omega>" "2 \<in> \<omega>" "succ(2) \<in> \<omega>"
  by (blast, blast, blast, blast, blast, blast, simp_all)

section \<open>Closure rules for functions of several arguments\<close>

definition RK :: "[i,i,i \<Rightarrow> i] \<Rightarrow> o"
  where "RK(Y,k,F) \<equiv> recursive_in(Y,k,\<lambda>a\<in>k\<rightarrow>\<omega>. F(a))"

lemma RK_nat: "RK(Y,k,F) \<Longrightarrow> k \<in> \<omega>"
  unfolding RK_def recursive_in_def by blast

lemma RK_type: assumes F: "RK(Y,k,F)" and a: "a \<in> k \<rightarrow> \<omega>" shows "F(a) \<in> \<omega>"
proof -
  have "(\<lambda>a\<in>k\<rightarrow>\<omega>. F(a)) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" using F unfolding RK_def recursive_in_def by blast
  from apply_type [OF this a] show ?thesis using a by simp
qed

lemma RK_cong: assumes e: "\<And>a. a \<in> k \<rightarrow> \<omega> \<Longrightarrow> F(a) = G(a)" and F: "RK(Y,k,F)" shows "RK(Y,k,G)"
proof -
  have "(\<lambda>a\<in>k\<rightarrow>\<omega>. F(a)) = (\<lambda>a\<in>k\<rightarrow>\<omega>. G(a))" by (rule lam_cong [OF refl e])
  then show ?thesis using F unfolding RK_def by simp
qed

lemma RK_I: assumes "k \<in> \<omega>" "\<And>a. a \<in> k \<rightarrow> \<omega> \<Longrightarrow> F(a) \<in> \<omega>" "\<And>R. recursive_closed(Y,R) \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. F(a)) \<in> R" shows "RK(Y,k,F)"
  unfolding RK_def recursive_in_def using assms by (intro conjI allI impI lam_type)

lemma RK_D: assumes "RK(Y,k,F)" "recursive_closed(Y,R)" shows "(\<lambda>a\<in>k\<rightarrow>\<omega>. F(a)) \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)"
  using assms unfolding RK_def recursive_in_def by blast

lemma closedD:
  assumes R: "recursive_closed(Y,R)"
  shows "k \<in> \<omega> \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> R" "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> R" "k \<in> \<omega> \<Longrightarrow> i \<in> k \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> R"
    "y \<in> Y \<Longrightarrow> (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R"
    "k \<in> \<omega> \<Longrightarrow> m \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> R"
    "k \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> h \<in> R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<Longrightarrow>
      (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))) \<Longrightarrow> f \<in> R"
    "k \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<Longrightarrow>
      (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)) \<Longrightarrow> f \<in> R"
proof -
  note d = R [unfolded recursive_closed_def]
  have c1: "\<forall>k\<in>\<omega>. (\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> R" using d by (elim conjE)
  show "k \<in> \<omega> \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> R" by (rule bspec [OF c1])
  show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> R" using d by (elim conjE)
  have c3: "\<forall>k\<in>\<omega>. \<forall>i\<in>k. (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> R" using d by (elim conjE)
  show "k \<in> \<omega> \<Longrightarrow> i \<in> k \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> R" by (rule bspec [OF bspec [OF c3]])
  have c4: "\<forall>y\<in>Y. (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R" using d by (elim conjE)
  show "y \<in> Y \<Longrightarrow> (\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R" by (rule bspec [OF c4])
  have c5: "\<forall>k\<in>\<omega>. \<forall>m\<in>\<omega>. \<forall>g h. g \<in> R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> R"
    using d by (elim conjE)
  show "k \<in> \<omega> \<Longrightarrow> m \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> (\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> R"
    by (rule c5 [THEN bspec, THEN bspec, THEN spec, THEN spec, THEN mp, OF _ _ conjI])
  have c6: "\<forall>k\<in>\<omega>. \<forall>g h f. g \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
      (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and>
        (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))) \<longrightarrow> f \<in> R"
    using d by (elim conjE)
  show "k \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> h \<in> R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<Longrightarrow>
      (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))) \<Longrightarrow> f \<in> R"
    by (rule c6 [THEN bspec, THEN spec, THEN spec, THEN spec, THEN mp, OF _ conjI [OF _ conjI [OF _ conjI]]])
  have c7: "\<forall>k\<in>\<omega>. \<forall>g f. g \<in> R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
      (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)) \<longrightarrow> f \<in> R"
    using d by (elim conjE)
  show "k \<in> \<omega> \<Longrightarrow> g \<in> R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<Longrightarrow> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<Longrightarrow>
      (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)) \<Longrightarrow> f \<in> R"
    by (rule c7 [THEN bspec, THEN spec, THEN spec, THEN mp, OF _ conjI [OF _ conjI]])
qed

lemma RK_zero: "k \<in> \<omega> \<Longrightarrow> RK(Y,k,\<lambda>a. 0)"
  by (intro RK_I closedD(1)) simp_all

lemma RK_succ1: "RK(Y,1,\<lambda>a. succ(a`0))"
proof (rule RK_I)
  show "succ(a`0) \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using apply_type [OF that] by simp
qed (simp, rule closedD(2))

lemma RK_proj: assumes k: "k \<in> \<omega>" and i: "i \<in> k" shows "RK(Y,k,\<lambda>a. a`i)"
  using k apply_type i by (intro RK_I closedD(3))

lemma RK_oracle1: assumes y: "y \<in> Y" "y \<in> \<omega> \<rightarrow> \<omega>" shows "RK(Y,1,\<lambda>a. y`(a`0))"
proof (rule RK_I)
  show "y`(a`0) \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using apply_type [OF that] by (intro apply_type [OF y(2)]) simp
  show "(\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> R" if "recursive_closed(Y,R)" for R using that y(1) by (rule closedD(4))
qed simp

lemma RK_comp:
  assumes G: "RK(Y,m,G)" and k: "k \<in> \<omega>" and H: "\<And>i. i \<in> m \<Longrightarrow> RK(Y,k,\<lambda>a. H(i,a))"
  shows "RK(Y,k,\<lambda>a. G(\<lambda>i\<in>m. H(i,a)))"
proof (rule RK_I [OF k])
  have t: "(\<lambda>i\<in>m. H(i,a)) \<in> m \<rightarrow> \<omega>" if a: "a \<in> k \<rightarrow> \<omega>" for a using RK_type [OF H a] by (rule lam_type)
  show "G(\<lambda>i\<in>m. H(i,a)) \<in> \<omega>" if "a \<in> k \<rightarrow> \<omega>" for a using G t [OF that] by (rule RK_type)
  fix R assume R: "recursive_closed(Y,R)"
  let ?g = "\<lambda>b\<in>m\<rightarrow>\<omega>. G(b)" and ?h = "\<lambda>i\<in>m. \<lambda>a\<in>k\<rightarrow>\<omega>. H(i,a)"
  have "?h \<in> m \<rightarrow> R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" by (rule lam_type [OF RK_D [OF H R]])
  from closedD(5) [OF R k RK_nat [OF G] RK_D [OF G R] this] have "(\<lambda>a\<in>k\<rightarrow>\<omega>. ?g`(\<lambda>i\<in>m. ?h`i`a)) \<in> R" .
  also have "(\<lambda>a\<in>k\<rightarrow>\<omega>. ?g`(\<lambda>i\<in>m. ?h`i`a)) = (\<lambda>a\<in>k\<rightarrow>\<omega>. G(\<lambda>i\<in>m. H(i,a)))"
  proof (rule lam_cong [OF refl])
    fix a assume a: "a \<in> k \<rightarrow> \<omega>"
    have "(\<lambda>i\<in>m. ?h`i`a) = (\<lambda>i\<in>m. H(i,a))" by (rule lam_cong [OF refl]) (simp add: a)
    then show "?g`(\<lambda>i\<in>m. ?h`i`a) = G(\<lambda>i\<in>m. H(i,a))" using t [OF a] by simp
  qed
  finally show "(\<lambda>a\<in>k\<rightarrow>\<omega>. G(\<lambda>i\<in>m. H(i,a))) \<in> R" .
qed

lemma RK_comp1: assumes G: "RK(Y,1,\<lambda>b. G(b`0))" and F: "RK(Y,k,F)" shows "RK(Y,k,\<lambda>a. G(F(a)))"
proof -
  have "RK(Y,k,\<lambda>a. G((\<lambda>i\<in>1. F(a))`0))" by (rule RK_comp [OF G RK_nat [OF F] F])
  then show ?thesis by simp
qed

lemma RK_comp2:
  assumes G: "RK(Y,2,\<lambda>b. G(b`0,b`1))" and A: "RK(Y,k,A)" and B: "RK(Y,k,B)" shows "RK(Y,k,\<lambda>a. G(A(a),B(a)))"
proof -
  have "RK(Y,k,\<lambda>a. if i = 0 then A(a) else B(a))" for i using A B by (cases "i = 0") simp_all
  then have "RK(Y,k,\<lambda>a. G((\<lambda>i\<in>2. if i = 0 then A(a) else B(a))`0,(\<lambda>i\<in>2. if i = 0 then A(a) else B(a))`1))"
    by (rule RK_comp [OF G RK_nat [OF A]])
  then show ?thesis by simp
qed

lemma RK_const: assumes k: "k \<in> \<omega>" and c: "c \<in> \<omega>" shows "RK(Y,k,\<lambda>a. c)"
  using c
proof induct
  case 0 show ?case by (rule RK_zero [OF k])
next
  case (succ c) show ?case by (rule RK_comp1 [OF RK_succ1 succ(2)])
qed

text \<open>Primitive recursion without parameters and with one parameter\<close>

lemma RK_rec0:
  assumes c: "c \<in> \<omega>" and H: "RK(Y,2,\<lambda>a. H(a`0,a`1))"
    and F0: "F(0) = c" and Fs: "\<And>n. n \<in> \<omega> \<Longrightarrow> F(succ(n)) = H(n,F(n))"
  shows "RK(Y,1,\<lambda>a. F(a`0))"
proof (rule RK_I)
  have Hw: "H(m,n) \<in> \<omega>" if mn: "m \<in> \<omega>" "n \<in> \<omega>" for m n
  proof -
    have "(\<lambda>i\<in>2. if i = 0 then m else n) \<in> 2 \<rightarrow> \<omega>" using mn by (intro lam_type) simp
    from RK_type [OF H this] show ?thesis by simp
  qed
  have Fw: "F(n) \<in> \<omega>" if "n \<in> \<omega>" for n using that by induct (simp_all add: F0 c Fs Hw)
  show Fa: "F(a`0) \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using apply_type [OF that] by (intro Fw) simp
  fix R assume R: "recursive_closed(Y,R)"
  let ?f = "\<lambda>a\<in>1\<rightarrow>\<omega>. F(a`0)" and ?g = "\<lambda>a\<in>0\<rightarrow>\<omega>. c" and ?h = "\<lambda>a\<in>2\<rightarrow>\<omega>. H(a`0,a`1)"
  have v: "?f`snoc(0,a,n) = F(n)" if a: "a \<in> 0 \<rightarrow> \<omega>" and n: "n \<in> \<omega>" for a n
    using snoc_type [OF a n] snoc_last [OF a] by simp
  show "?f \<in> R"
  proof (rule closedD(6) [OF R nat_0I RK_D [OF RK_const [OF nat_0I c] R] RK_D [OF H R]])
    show "?f \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" using Fa by (rule lam_type)
    show "\<forall>a\<in>0\<rightarrow>\<omega>. ?f`snoc(0,a,0) = ?g`a \<and> (\<forall>n\<in>\<omega>. ?f`snoc(0,a,succ(n)) = ?h`snoc(1,snoc(0,a,n),?f`snoc(0,a,n)))"
    proof (intro ballI conjI)
      fix a assume a: "a \<in> 0 \<rightarrow> \<omega>"
      show "?f`snoc(0,a,0) = ?g`a" unfolding v [OF a nat_0I] F0 using a by simp
      fix n assume n: "n \<in> \<omega>"
      note s = snoc_type [OF a n] and t = snoc_type [OF snoc_type [OF a n] Fw [OF n]]
      show "?f`snoc(0,a,succ(n)) = ?h`snoc(1,snoc(0,a,n),?f`snoc(0,a,n))"
        unfolding v [OF a n] v [OF a nat_succI [OF n]] Fs [OF n]
        using t snoc_last [OF s] snoc_old [OF s] snoc_last [OF a] by simp
    qed
  qed
qed simp

lemma RK_rec1:
  assumes B: "RK(Y,1,\<lambda>a. B(a`0))" and H: "RK(Y,succ(2),\<lambda>a. H(a`0,a`1,a`2))"
    and F0: "\<And>e. e \<in> \<omega> \<Longrightarrow> F(e,0) = B(e)" and Fs: "\<And>e n. e \<in> \<omega> \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> F(e,succ(n)) = H(e,n,F(e,n))"
  shows "RK(Y,2,\<lambda>a. F(a`0,a`1))"
proof (rule RK_I)
  have Bw: "B(e) \<in> \<omega>" if e: "e \<in> \<omega>" for e
  proof -
    have "(\<lambda>i\<in>1. e) \<in> 1 \<rightarrow> \<omega>" using e by (intro lam_type)
    from RK_type [OF B this] show ?thesis by simp
  qed
  have Hw: "H(e,m,n) \<in> \<omega>" if emn: "e \<in> \<omega>" "m \<in> \<omega>" "n \<in> \<omega>" for e m n
  proof -
    have "(\<lambda>i\<in>succ(2). if i = 0 then e else if i = 1 then m else n) \<in> succ(2) \<rightarrow> \<omega>" using emn by (intro lam_type) simp
    from RK_type [OF H this] show ?thesis by simp
  qed
  have Fw: "F(e,n) \<in> \<omega>" if e: "e \<in> \<omega>" and n: "n \<in> \<omega>" for e n using n by induct (simp_all add: F0 Bw Fs Hw e)
  show Fa: "F(a`0,a`1) \<in> \<omega>" if "a \<in> 2 \<rightarrow> \<omega>" for a using apply_type [OF that] by (intro Fw) simp_all
  fix R assume R: "recursive_closed(Y,R)"
  let ?f = "\<lambda>a\<in>2\<rightarrow>\<omega>. F(a`0,a`1)" and ?g = "\<lambda>a\<in>1\<rightarrow>\<omega>. B(a`0)" and ?h = "\<lambda>a\<in>succ(2)\<rightarrow>\<omega>. H(a`0,a`1,a`2)"
  have one: "1 \<in> \<omega>" by simp
  have a0: "a`0 \<in> \<omega>" if "a \<in> 1 \<rightarrow> \<omega>" for a using that by (rule apply_type) simp
  have v: "?f`snoc(1,a,n) = F(a`0,n)" if a: "a \<in> 1 \<rightarrow> \<omega>" and n: "n \<in> \<omega>" for a n
    using snoc_type [OF a n] snoc_last [OF a] snoc_old [OF a] by simp
  show "?f \<in> R"
  proof (rule closedD(6) [OF R one RK_D [OF B R] RK_D [OF H R]])
    show "?f \<in> (2\<rightarrow>\<omega>)\<rightarrow>\<omega>" using Fa by (rule lam_type)
    show "\<forall>a\<in>1\<rightarrow>\<omega>. ?f`snoc(1,a,0) = ?g`a \<and> (\<forall>n\<in>\<omega>. ?f`snoc(1,a,succ(n)) = ?h`snoc(2,snoc(1,a,n),?f`snoc(1,a,n)))"
    proof (intro ballI conjI)
      fix a assume a: "a \<in> 1 \<rightarrow> \<omega>"
      show "?f`snoc(1,a,0) = ?g`a" unfolding v [OF a nat_0I] F0 [OF a0 [OF a]] using a by simp
      fix n assume n: "n \<in> \<omega>"
      note s = snoc_type [OF a n] and t = snoc_type [OF snoc_type [OF a n] Fw [OF a0 [OF a] n]]
      show "?f`snoc(1,a,succ(n)) = ?h`snoc(2,snoc(1,a,n),?f`snoc(1,a,n))"
        unfolding v [OF a n] v [OF a nat_succI [OF n]] Fs [OF a0 [OF a] n]
        using t snoc_last [OF s] snoc_old [OF s] snoc_last [OF a] snoc_old [OF a] by simp
    qed
  qed
qed simp

section \<open>Cantor's pairing function\<close>

text \<open>\<open>tri(n) = 0 + 1 + \<dots> + n\<close> and \<open>cantor(x,y) = tri(x + y) + x\<close>\<close>

definition tri :: "i \<Rightarrow> i"
  where "tri(n) \<equiv> nat_rec(n, 0, \<lambda>m r. r #+ succ(m))"

definition cantor :: "[i,i] \<Rightarrow> i"
  where "cantor(x,y) \<equiv> tri(x #+ y) #+ x"

text \<open>\<open>root(z)\<close> is the greatest \<open>n\<close> with \<open>tri(n) \<le> z\<close>. The functions \<open>cfst\<close> and \<open>csnd\<close> are the inverse functions.\<close>

definition root :: "i \<Rightarrow> i"
  where "root(z) \<equiv> nat_rec(z, 0, \<lambda>m r. if tri(succ(r)) = succ(m) then succ(r) else r)"

definition cfst :: "i \<Rightarrow> i"
  where "cfst(z) \<equiv> z #- tri(root(z))"

definition csnd :: "i \<Rightarrow> i"
  where "csnd(z) \<equiv> root(z) #- cfst(z)"

lemma tri_0 [simp]: "tri(0) = 0"
  unfolding tri_def by (rule nat_rec_0)

lemma tri_succ: "n \<in> \<omega> \<Longrightarrow> tri(succ(n)) = tri(n) #+ succ(n)"
  unfolding tri_def by (rule nat_rec_succ)

lemma tri_type [simp,TC]: "n \<in> \<omega> \<Longrightarrow> tri(n) \<in> \<omega>"
  by (induct n rule: nat_induct) (simp_all add: tri_succ)

lemma tri_less: "n \<in> \<omega> \<Longrightarrow> tri(n) < tri(succ(n))"
  by (simp add: tri_succ add_le_self)

lemma tri_mono: assumes n: "n \<in> \<omega>" shows "m \<le> n \<Longrightarrow> tri(m) \<le> tri(n)"
  using n
proof (induct n)
  case 0 then show ?case by simp
next
  case (succ n)
  from succ(3) have "m \<le> n \<or> m = succ(n)" using succ(1) by (auto simp: le_iff)
  then show ?case
  proof
    assume "m \<le> n"
    then have "tri(m) \<le> tri(n)" by (rule succ(2))
    also have "tri(n) \<le> tri(succ(n))" using tri_less [OF succ(1)] by (rule leI)
    finally show ?thesis .
  qed (use succ(1) in simp)
qed

lemma tri_upper: "n \<in> \<omega> \<Longrightarrow> n \<le> tri(n)"
proof (induct n rule: nat_induct)
  case (succ n)
  have "succ(n) \<le> tri(n) #+ succ(n)" using succ(1) by (intro add_le_self2) simp
  then show ?case unfolding tri_succ [OF succ(1)] .
qed simp

lemma cantor_type [simp,TC]: "cantor(x,y) \<in> \<omega>"
  unfolding cantor_def by simp

lemma root_props: "z \<in> \<omega> \<Longrightarrow> root(z) \<in> \<omega> \<and> tri(root(z)) \<le> z \<and> z < tri(succ(root(z)))"
proof (induct z rule: nat_induct)
  case 0
  have "root(0) = 0" unfolding root_def by (rule nat_rec_0)
  then show ?case by (simp add: tri_succ)
next
  case (succ m)
  let ?r = "root(m)"
  from succ have r: "?r \<in> \<omega>" "tri(?r) \<le> m" "m < tri(succ(?r))" by blast+
  have e: "root(succ(m)) = (if tri(succ(?r)) = succ(m) then succ(?r) else ?r)"
    unfolding root_def by (rule nat_rec_succ [OF succ(1)])
  show ?case
  proof (cases "tri(succ(?r)) = succ(m)")
    case True
    then have "root(succ(m)) = succ(?r)" unfolding e by simp
    then show ?thesis using tri_less [OF nat_succI [OF r(1)]] r(1) True succ(1) by simp
  next
    case False
    then have e: "root(succ(m)) = ?r" unfolding e by simp
    have "succ(m) \<le> tri(succ(?r))" using r(3) by (rule succ_leI)
    then have "succ(m) < tri(succ(?r))" using False by (auto simp: le_iff)
    moreover have "tri(?r) \<le> succ(m)" using r(2) succ(1) by (blast intro: le_trans leI)
    ultimately show ?thesis unfolding e using r(1) by blast
  qed
qed

lemma root_unique:
  assumes "a \<in> \<omega>" "b \<in> \<omega>" and a: "tri(a) \<le> z" "z < tri(succ(a))" and b: "tri(b) \<le> z" "z < tri(succ(b))"
  shows "a = b"
proof -
  have no: "\<not> m < n" if "n \<in> \<omega>" "z < tri(succ(m))" "tri(n) \<le> z" for m n
  proof
    assume "m < n"
    then have "succ(m) \<le> n" by (rule succ_leI)
    from tri_mono [OF that(1) this] have "tri(succ(m)) \<le> z" using that(3) by (rule le_trans)
    with that(2) have "z < z" by (rule lt_trans2)
    then show False by (rule lt_irrefl)
  qed
  have "a < b \<or> a = b \<or> b < a"
    by (rule Ord_linear_lt [OF nat_into_Ord [OF assms(1)] nat_into_Ord [OF assms(2)]]) blast+
  then show ?thesis using no [OF assms(2) a(2) b(1)] no [OF assms(1) b(2) a(1)] by blast
qed

lemma root_cantor: assumes x: "x \<in> \<omega>" and y: "y \<in> \<omega>" shows "root(cantor(x,y)) = x #+ y"
proof (rule root_unique)
  note r = root_props [OF cantor_type, of x y]
  show "root(cantor(x,y)) \<in> \<omega>" "tri(root(cantor(x,y))) \<le> cantor(x,y)" "cantor(x,y) < tri(succ(root(cantor(x,y))))"
    using r by blast+
  show "tri(x #+ y) \<le> cantor(x,y)" unfolding cantor_def by (intro add_le_self) simp
  have "x < succ(x #+ y)" using x by (rule add_le_self)
  then have "tri(x #+ y) #+ x < tri(x #+ y) #+ succ(x #+ y)" by (rule add_lt_mono2) simp
  then show "cantor(x,y) < tri(succ(x #+ y))" unfolding cantor_def using tri_succ [of "x #+ y"] by simp
qed simp

lemma cfst_cantor [simp]: "x \<in> \<omega> \<Longrightarrow> y \<in> \<omega> \<Longrightarrow> cfst(cantor(x,y)) = x"
  unfolding cfst_def root_cantor unfolding cantor_def by (simp add: diff_add_inverse)

lemma csnd_cantor [simp]: "x \<in> \<omega> \<Longrightarrow> y \<in> \<omega> \<Longrightarrow> csnd(cantor(x,y)) = y"
  unfolding csnd_def root_cantor cfst_cantor by (simp add: diff_add_inverse)

lemma cfst_type [simp,TC]: "cfst(z) \<in> \<omega>" and csnd_type [simp,TC]: "csnd(z) \<in> \<omega>"
  unfolding cfst_def csnd_def by simp_all

lemma cantor_cfst_csnd: assumes z: "z \<in> \<omega>" shows "cantor(cfst(z),csnd(z)) = z"
proof -
  let ?r = "root(z)"
  from root_props [OF z] have r: "?r \<in> \<omega>" "tri(?r) \<le> z" "z < tri(succ(?r))" by blast+
  have e: "tri(?r) #+ cfst(z) = z" unfolding cfst_def using r(2) z by (rule add_diff_inverse)
  have "tri(?r) #+ cfst(z) < tri(?r) #+ succ(?r)" using r(3) unfolding e tri_succ [OF r(1)] .
  then have "cfst(z) < succ(?r)" by (rule add_lt_elim1) (use r(1) in simp_all)
  then have "cfst(z) \<le> ?r" .
  then have "cfst(z) #+ csnd(z) = ?r" unfolding csnd_def using r(1) by (rule add_diff_inverse)
  then show ?thesis unfolding cantor_def using e by simp
qed

lemma cantor_mono: assumes "x \<le> x'" "y \<le> y'" "x' \<in> \<omega>" "y' \<in> \<omega>" shows "cantor(x,y) \<le> cantor(x',y')"
proof -
  have "tri(x #+ y) \<le> tri(x' #+ y')" by (rule tri_mono) (use add_le_mono [OF assms] in simp_all)
  then show ?thesis unfolding cantor_def using assms by (intro add_le_mono) simp_all
qed

lemma cantor_less: assumes "x < x'" "y \<le> y'" "x' \<in> \<omega>" "y' \<in> \<omega>" shows "cantor(x,y) < cantor(x',y')"
proof -
  have "tri(x #+ y) \<le> tri(x' #+ y')" by (rule tri_mono) (use add_le_mono [OF leI [OF assms(1)] assms(2-4)] in simp_all)
  then show ?thesis unfolding cantor_def using assms by (intro add_le_lt_mono) simp_all
qed

lemma cantor_upper1: "x \<in> \<omega> \<Longrightarrow> x \<le> cantor(x,y)"
  unfolding cantor_def by (rule add_le_self2)

lemma cantor_upper2: assumes "y \<in> \<omega>" shows "y \<le> cantor(x,y)"
proof -
  have "y \<le> x #+ y" using assms by (rule add_le_self2)
  also have "x #+ y \<le> tri(x #+ y)" by (rule tri_upper) simp
  also have "tri(x #+ y) \<le> tri(x #+ y) #+ x" by (rule add_le_self) simp
  finally show ?thesis unfolding cantor_def .
qed

text \<open>These functions are recursive.\<close>

lemma RK_add: "RK(Y,2,\<lambda>a. a`0 #+ a`1)"
proof (rule RK_rec1 [where B = "\<lambda>x. x" and H = "\<lambda>e n r. succ(r)" and F = "\<lambda>e n. e #+ n"])
  show "RK(Y,1,\<lambda>a. a`0)" by (rule RK_proj) simp_all
  show "RK(Y,succ(2),\<lambda>a. succ(a`2))" by (rule RK_comp1 [OF RK_succ1 RK_proj]) simp_all
qed simp_all

lemma RK_pred: "RK(Y,1,\<lambda>a. pred(a`0))"
proof (rule RK_rec0 [where c = 0 and H = "\<lambda>n r. n" and F = pred])
  show "RK(Y,2,\<lambda>a. a`0)" by (rule RK_proj) simp_all
qed simp_all

lemma RK_diff: "RK(Y,2,\<lambda>a. a`0 #- a`1)"
proof (rule RK_rec1 [where B = "\<lambda>x. x" and H = "\<lambda>e n r. pred(r)" and F = "\<lambda>e n. e #- n"])
  show "RK(Y,1,\<lambda>a. a`0)" by (rule RK_proj) simp_all
  show "RK(Y,succ(2),\<lambda>a. pred(a`2))" by (rule RK_comp1 [OF RK_pred RK_proj]) simp_all
qed (simp_all add: diff_succ_eq_pred)

lemma RK_tri: "RK(Y,1,\<lambda>a. tri(a`0))"
proof (rule RK_rec0 [where c = 0 and H = "\<lambda>n r. r #+ succ(n)" and F = tri])
  show "RK(Y,2,\<lambda>a. a`1 #+ succ(a`0))"
    by (intro RK_comp2 [OF RK_add] RK_comp1 [OF RK_succ1] RK_proj) simp_all
qed (simp_all add: tri_succ)

lemma RK_cantor: "RK(Y,2,\<lambda>a. cantor(a`0,a`1))"
  unfolding cantor_def by (intro RK_comp2 [OF RK_add] RK_comp1 [OF RK_tri] RK_add RK_proj) simp_all

lemma diff_0_iff: "m \<in> \<omega> \<Longrightarrow> n \<in> \<omega> \<Longrightarrow> m #- n = 0 \<longleftrightarrow> m \<le> n"
proof -
  assume mn: "m \<in> \<omega>" "n \<in> \<omega>"
  have "0 < m #- n \<longleftrightarrow> n < m" using mn by (intro zero_less_diff)
  moreover have "0 < m #- n \<longleftrightarrow> m #- n \<noteq> 0" using Ord_0_lt_iff [of "m #- n"] by simp
  ultimately show ?thesis using not_lt_iff_le [of n m] mn by (blast intro: nat_into_Ord)
qed

lemma equal_number:
  assumes mn: "m \<in> \<omega>" "n \<in> \<omega>" shows "1 #- ((m #- n) #+ (n #- m)) = (if m = n then 1 else 0)"
proof (cases "m = n")
  case True then show ?thesis by simp
next
  case False
  then have "\<not> (m #- n = 0 \<and> n #- m = 0)" unfolding diff_0_iff [OF mn] diff_0_iff [OF mn(2,1)] by (blast intro: le_anti_sym)
  then have "(m #- n) #+ (n #- m) \<noteq> 0" by simp
  then obtain k where "k \<in> \<omega>" "(m #- n) #+ (n #- m) = succ(k)" by (rule_tac n = "(m #- n) #+ (n #- m)" in natE) simp_all
  then show ?thesis using False by simp
qed

lemma RK_root: "RK(Y,1,\<lambda>a. root(a`0))"
proof (rule RK_rec0 [where c = 0 and F = root and
      H = "\<lambda>m r. r #+ (1 #- ((tri(succ(r)) #- succ(m)) #+ (succ(m) #- tri(succ(r)))))"])
  show "RK(Y,2,\<lambda>a. a`1 #+ (1 #- ((tri(succ(a`1)) #- succ(a`0)) #+ (succ(a`0) #- tri(succ(a`1))))))"
    by (intro RK_comp2 [OF RK_add] RK_comp2 [OF RK_diff] RK_comp1 [OF RK_tri] RK_comp1 [OF RK_succ1] RK_proj RK_const) simp_all
  show "root(0) = 0" unfolding root_def by (rule nat_rec_0)
  fix n assume n: "n \<in> \<omega>"
  have r: "root(n) \<in> \<omega>" using root_props [OF n] by blast
  have "root(succ(n)) = (if tri(succ(root(n))) = succ(n) then succ(root(n)) else root(n))"
    unfolding root_def by (rule nat_rec_succ [OF n])
  then show "root(succ(n)) = root(n) #+ (1 #- ((tri(succ(root(n))) #- succ(n)) #+ (succ(n) #- tri(succ(root(n))))))"
    unfolding equal_number [OF tri_type [OF nat_succI [OF r]] nat_succI [OF n]] using r by simp
qed simp

lemma RK_cfst: "RK(Y,1,\<lambda>a. cfst(a`0))"
  unfolding cfst_def by (intro RK_comp2 [OF RK_diff] RK_comp1 [OF RK_tri] RK_root RK_proj) simp_all

lemma RK_csnd: "RK(Y,1,\<lambda>a. csnd(a`0))"
  unfolding csnd_def by (intro RK_comp2 [OF RK_diff] RK_root RK_cfst)

section \<open>Rules for functions and relations of one variable\<close>

text \<open>
  \<open>REC(Y,F)\<close> says that \<open>F\<close> is a function from \<open>\<omega>\<close> to \<open>\<omega>\<close> that is recursive in \<open>Y\<close>, and \<open>DEC(Y,P)\<close> says that the property \<open>P\<close> of natural
  numbers is recursive in \<open>Y\<close>. Under a quantifier, the variable \<open>d\<close> stands for the pair of the bound variable and the
  variables that were there before. The two entries of the pair are \<open>cfst(d)\<close> and \<open>csnd(d)\<close>.
\<close>

named_theorems recs "rules for functions and relations that are recursive in an oracle"

definition REC :: "[i,i \<Rightarrow> i] \<Rightarrow> o"
  where "REC(Y,F) \<equiv> RK(Y,1,\<lambda>a. F(a`0))"

definition DEC :: "[i,i \<Rightarrow> o] \<Rightarrow> o"
  where "DEC(Y,P) \<equiv> REC(Y,\<lambda>e. if P(e) then 1 else 0)"

lemma REC_type: assumes F: "REC(Y,F)" and e: "e \<in> \<omega>" shows "F(e) \<in> \<omega>"
proof -
  have "(\<lambda>i\<in>1. e) \<in> 1 \<rightarrow> \<omega>" using e by (intro lam_type)
  from RK_type [OF F [unfolded REC_def] this] show ?thesis by simp
qed

lemma REC_cong: assumes F: "REC(Y,F)" and e: "\<And>e. e \<in> \<omega> \<Longrightarrow> F(e) = G(e)" shows "REC(Y,G)"
  unfolding REC_def
proof (rule RK_cong [OF _ F [unfolded REC_def]])
  fix a assume "a \<in> 1 \<rightarrow> \<omega>"
  then have "a`0 \<in> \<omega>" by (rule apply_type) simp
  then show "F(a`0) = G(a`0)" by (rule e)
qed

lemma REC_id [recs]: "REC(Y,\<lambda>e. e)"
  unfolding REC_def by (rule RK_proj) simp_all

lemma REC_const: "c \<in> \<omega> \<Longrightarrow> REC(Y,\<lambda>e. c)"
  unfolding REC_def by (rule RK_const) simp_all

lemma REC_numbers [recs]: "REC(Y,\<lambda>e. 0)" "REC(Y,\<lambda>e. 1)"
  by (rule REC_const, simp)+

lemma REC_subst: "REC(Y,G) \<Longrightarrow> REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. G(F(e)))"
  unfolding REC_def by (rule RK_comp1)

lemma REC_app2: "RK(Y,2,\<lambda>b. G(b`0,b`1)) \<Longrightarrow> REC(Y,A) \<Longrightarrow> REC(Y,B) \<Longrightarrow> REC(Y,\<lambda>e. G(A(e),B(e)))"
  unfolding REC_def by (rule RK_comp2)

lemma REC_succ [recs]: "REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. succ(F(e)))"
  by (rule REC_subst [OF RK_succ1 [folded REC_def]])

lemma REC_pred [recs]: "REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. pred(F(e)))"
  by (rule REC_subst [OF RK_pred [folded REC_def]])

lemma REC_cfst [recs]: "REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. cfst(F(e)))"
  by (rule REC_subst [OF RK_cfst [folded REC_def]])

lemma REC_csnd [recs]: "REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. csnd(F(e)))"
  by (rule REC_subst [OF RK_csnd [folded REC_def]])

lemma REC_add [recs]: "REC(Y,A) \<Longrightarrow> REC(Y,B) \<Longrightarrow> REC(Y,\<lambda>e. A(e) #+ B(e))"
  by (rule REC_app2 [OF RK_add])

lemma REC_diff [recs]: "REC(Y,A) \<Longrightarrow> REC(Y,B) \<Longrightarrow> REC(Y,\<lambda>e. A(e) #- B(e))"
  by (rule REC_app2 [OF RK_diff])

lemma REC_cantor [recs]: "REC(Y,A) \<Longrightarrow> REC(Y,B) \<Longrightarrow> REC(Y,\<lambda>e. cantor(A(e),B(e)))"
  by (rule REC_app2 [OF RK_cantor])

lemma REC_oracle: "y \<in> Y \<Longrightarrow> y \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> REC(Y,F) \<Longrightarrow> REC(Y,\<lambda>e. y`F(e))"
  by (rule REC_subst [OF RK_oracle1 [folded REC_def]])

lemma REC_pair:
  assumes G: "REC(Y,\<lambda>d. G(cfst(d),csnd(d)))" and A: "REC(Y,A)" and B: "REC(Y,B)" shows "REC(Y,\<lambda>e. G(A(e),B(e)))"
  by (rule REC_cong [OF REC_subst [OF G REC_cantor [OF A B]]]) (simp add: REC_type [OF A] REC_type [OF B])

lemma REC_natrec:
  assumes A: "REC(Y,A)" and B: "REC(Y,B)" and H: "REC(Y,\<lambda>d. H(cfst(d),cfst(csnd(d)),csnd(csnd(d))))"
  shows "REC(Y,\<lambda>e. nat_rec(A(e), B(e), \<lambda>n r. H(n,r,e)))"
proof -
  let ?F = "\<lambda>e n. nat_rec(n, B(e), \<lambda>n r. H(n,r,e))"
  have "RK(Y,2,\<lambda>a. ?F(a`0,a`1))"
  proof (rule RK_rec1 [where B = B and H = "\<lambda>e n r. H(n,r,e)" and F = ?F])
    show "RK(Y,1,\<lambda>a. B(a`0))" using B unfolding REC_def .
    show "RK(Y,succ(2),\<lambda>a. H(a`1,a`2,a`0))"
    proof (rule RK_cong)
      let ?p = "\<lambda>a. cantor(a`1,cantor(a`2,a`0))"
      have "RK(Y,succ(2),?p)" by (intro RK_comp2 [OF RK_cantor] RK_proj) simp_all
      from RK_comp1 [OF H [unfolded REC_def] this]
      show "RK(Y,succ(2),\<lambda>a. H(cfst(?p(a)),cfst(csnd(?p(a))),csnd(csnd(?p(a)))))" .
      fix a assume a: "a \<in> succ(2) \<rightarrow> \<omega>"
      have "a`0 \<in> \<omega>" "a`1 \<in> \<omega>" "a`2 \<in> \<omega>" using apply_type [OF a] by simp_all
      then show "H(cfst(?p(a)),cfst(csnd(?p(a))),csnd(csnd(?p(a)))) = H(a`1,a`2,a`0)" by simp
    qed
  qed (rule nat_rec_0, rule nat_rec_succ)
  from REC_app2 [where G = ?F, OF this REC_id A] show ?thesis .
qed

lemma REC_if [recs]:
  assumes P: "DEC(Y,P)" and F: "REC(Y,F)" and G: "REC(Y,G)" shows "REC(Y,\<lambda>e. if P(e) then F(e) else G(e))"
proof (rule REC_cong)
  show "REC(Y,\<lambda>e. nat_rec(if P(e) then 1 else 0, G(e), \<lambda>n r. F(e)))"
    by (rule REC_natrec [OF P [unfolded DEC_def] G]) (intro REC_subst [OF F] recs)
  show "nat_rec(if P(e) then 1 else 0, G(e), \<lambda>n r. F(e)) = (if P(e) then F(e) else G(e))" for e
    using nat_rec_0 [of "G(e)" "\<lambda>n r. F(e)"] nat_rec_succ [OF nat_0I, of "G(e)" "\<lambda>n r. F(e)"] by simp
qed

lemma DEC_cong: assumes P: "DEC(Y,P)" and e: "\<And>e. e \<in> \<omega> \<Longrightarrow> P(e) \<longleftrightarrow> Q(e)" shows "DEC(Y,Q)"
  unfolding DEC_def by (rule REC_cong [OF P [unfolded DEC_def]]) (simp add: e)

lemma DEC_subst: "DEC(Y,P) \<Longrightarrow> REC(Y,F) \<Longrightarrow> DEC(Y,\<lambda>e. P(F(e)))"
  unfolding DEC_def by (rule REC_subst)

lemma DEC_pair:
  assumes G: "DEC(Y,\<lambda>d. P(cfst(d),csnd(d)))" and A: "REC(Y,A)" and B: "REC(Y,B)" shows "DEC(Y,\<lambda>e. P(A(e),B(e)))"
  by (rule DEC_cong [OF DEC_subst [OF G REC_cantor [OF A B]]]) (simp add: REC_type [OF A] REC_type [OF B])

lemma DEC_not [recs]: assumes P: "DEC(Y,P)" shows "DEC(Y,\<lambda>e. \<not> P(e))"
  unfolding DEC_def by (rule REC_cong [OF REC_if [OF P REC_numbers]]) simp

lemma DEC_conj [recs]: assumes P: "DEC(Y,P)" and Q: "DEC(Y,Q)" shows "DEC(Y,\<lambda>e. P(e) \<and> Q(e))"
  unfolding DEC_def by (rule REC_cong [OF REC_if [OF P Q [unfolded DEC_def] REC_numbers(1)]]) simp

lemma DEC_disj [recs]: assumes P: "DEC(Y,P)" and Q: "DEC(Y,Q)" shows "DEC(Y,\<lambda>e. P(e) \<or> Q(e))"
  by (rule DEC_cong [OF DEC_not [OF DEC_conj [OF DEC_not [OF P] DEC_not [OF Q]]]]) blast

lemma DEC_imp [recs]: assumes P: "DEC(Y,P)" and Q: "DEC(Y,Q)" shows "DEC(Y,\<lambda>e. P(e) \<longrightarrow> Q(e))"
  by (rule DEC_cong [OF DEC_disj [OF DEC_not [OF P] Q]]) blast

lemma DEC_eq [recs]: assumes A: "REC(Y,A)" and B: "REC(Y,B)" shows "DEC(Y,\<lambda>e. A(e) = B(e))"
  unfolding DEC_def
proof (rule REC_cong)
  show "REC(Y,\<lambda>e. 1 #- ((A(e) #- B(e)) #+ (B(e) #- A(e))))" by (intro recs A B)
  show "1 #- ((A(e) #- B(e)) #+ (B(e) #- A(e))) = (if A(e) = B(e) then 1 else 0)" if "e \<in> \<omega>" for e
    using REC_type [OF A that] REC_type [OF B that] by (rule equal_number)
qed

lemma DEC_le [recs]: assumes A: "REC(Y,A)" and B: "REC(Y,B)" shows "DEC(Y,\<lambda>e. A(e) \<le> B(e))"
  by (rule DEC_cong [OF DEC_eq [OF REC_diff [OF A B] REC_numbers(1)]]) (rule diff_0_iff [OF REC_type [OF A] REC_type [OF B]])

lemma DEC_bex [recs]:
  assumes A: "REC(Y,A)" and Q: "DEC(Y,\<lambda>d. Q(cfst(d),csnd(d)))" shows "DEC(Y,\<lambda>e. \<exists>n\<in>A(e). Q(n,e))"
  unfolding DEC_def
proof (rule REC_cong)
  show "REC(Y,\<lambda>e. nat_rec(A(e), 0, \<lambda>n r. if Q(n,e) \<or> r \<noteq> 0 then 1 else 0))"
  proof (rule REC_natrec [OF A REC_numbers(1)])
    have "DEC(Y,\<lambda>d. Q(cfst(d),csnd(csnd(d))))" by (rule DEC_pair [OF Q]) (intro recs)+
    then show "REC(Y,\<lambda>d. if Q(cfst(d),csnd(csnd(d))) \<or> cfst(csnd(d)) \<noteq> 0 then 1 else 0)" by (intro recs)
  qed
  fix e assume "e \<in> \<omega>"
  have "nat_rec(k, 0, \<lambda>n r. if Q(n,e) \<or> r \<noteq> 0 then 1 else 0) = (if \<exists>n\<in>k. Q(n,e) then 1 else 0)" if "k \<in> \<omega>" for k
    using that
  proof (induct k rule: nat_induct)
    case 0 show ?case by (simp add: nat_rec_0)
  next
    case (succ k)
    have "(\<exists>n\<in>succ(k). Q(n,e)) \<longleftrightarrow> Q(k,e) \<or> (\<exists>n\<in>k. Q(n,e))" by blast
    then show ?case unfolding nat_rec_succ [OF succ(1)] succ(2) by simp
  qed
  from this [OF REC_type [OF A \<open>e \<in> \<omega>\<close>]]
  show "nat_rec(A(e), 0, \<lambda>n r. if Q(n,e) \<or> r \<noteq> 0 then 1 else 0) = (if \<exists>n\<in>A(e). Q(n,e) then 1 else 0)" .
qed

lemma DEC_ball [recs]:
  assumes A: "REC(Y,A)" and Q: "DEC(Y,\<lambda>d. Q(cfst(d),csnd(d)))" shows "DEC(Y,\<lambda>e. \<forall>n\<in>A(e). Q(n,e))"
  by (rule DEC_cong [OF DEC_not [OF DEC_bex [OF A DEC_not [OF Q]]]]) blast

section \<open>Finite sequences and finite sets of natural numbers coded by numbers\<close>

text \<open>The code of \<open>(b_0, \<dots>, b_(k-1))\<close> is \<open>bar(b,k)\<close>. The code of the empty sequence is \<open>0\<close>, and the code of a sequence with last
  term \<open>x\<close> is \<open>cantor(c,x) + 1\<close>, where \<open>c\<close> is the code of the sequence without its last term.\<close>

definition bar :: "[i,i] \<Rightarrow> i"
  where "bar(b,k) \<equiv> nat_rec(k, 0, \<lambda>i r. succ(cantor(r,b`i)))"

lemma bar_0 [simp]: "bar(b,0) = 0"
  unfolding bar_def by (rule nat_rec_0)

lemma bar_succ: "k \<in> \<omega> \<Longrightarrow> bar(b,succ(k)) = succ(cantor(bar(b,k),b`k))"
  unfolding bar_def by (rule nat_rec_succ)

lemma bar_type [simp,TC]: "k \<in> \<omega> \<Longrightarrow> bar(b,k) \<in> \<omega>"
  by (induct k rule: nat_induct) (simp_all add: bar_succ)

lemma bar_cong: "k \<in> \<omega> \<Longrightarrow> (\<And>i. i \<in> k \<Longrightarrow> b`i = c`i) \<Longrightarrow> bar(b,k) = bar(c,k)"
proof (induct k rule: nat_induct)
  case (succ k)
  have "bar(b,k) = bar(c,k)" by (rule succ(2), rule succ(3)) blast
  moreover have "b`k = c`k" by (rule succ(3)) blast
  ultimately show ?case unfolding bar_succ [OF succ(1)] by simp
qed simp

lemma bar_upper: "k \<in> \<omega> \<Longrightarrow> k \<le> bar(b,k)"
proof (induct k rule: nat_induct)
  case (succ k)
  have "bar(b,k) \<le> cantor(bar(b,k),b`k)" using succ(1) by (intro cantor_upper1) simp
  with succ(2) have "k \<le> cantor(bar(b,k),b`k)" by (rule le_trans)
  then show ?case unfolding bar_succ [OF succ(1)] by simp
qed simp

text \<open>\<open>chop(i,c)\<close> is the code of the sequence without its last \<open>i\<close> terms, and \<open>top_of(c)\<close> is the last term.\<close>

definition chop :: "[i,i] \<Rightarrow> i"
  where "chop(i,c) \<equiv> nat_rec(i, c, \<lambda>n r. cfst(pred(r)))"

definition top_of :: "i \<Rightarrow> i"
  where "top_of(c) \<equiv> csnd(pred(c))"

lemma chop_0 [simp]: "chop(0,c) = c"
  unfolding chop_def by (rule nat_rec_0)

lemma chop_succ: "i \<in> \<omega> \<Longrightarrow> chop(succ(i),c) = cfst(pred(chop(i,c)))"
  unfolding chop_def by (rule nat_rec_succ)

lemma cfst_0 [simp]: "cfst(0) = 0"
  unfolding cfst_def by simp

lemma chop_type: "i \<in> \<omega> \<Longrightarrow> c \<in> \<omega> \<Longrightarrow> chop(i,c) \<in> \<omega>"
  by (induct i rule: nat_induct) (simp_all add: chop_succ)

lemma top_of_cons [simp]: "c \<in> \<omega> \<Longrightarrow> x \<in> \<omega> \<Longrightarrow> top_of(succ(cantor(c,x))) = x"
  unfolding top_of_def by simp

lemma chop_bar:
  assumes k: "k \<in> \<omega>" and b: "\<forall>i\<in>k. b`i \<in> \<omega>" and i: "i \<in> \<omega>" shows "chop(i,bar(b,k)) = bar(b,k #- i)"
  using i
proof (induct i rule: nat_induct)
  case 0 show ?case using k by simp
next
  case (succ i)
  have e: "chop(succ(i),bar(b,k)) = cfst(pred(bar(b,k #- i)))" "k #- succ(i) = pred(k #- i)"
    unfolding chop_succ [OF succ(1)] succ(2) by (rule refl, rule diff_succ_eq_pred)
  have "k #- i = 0 \<or> (\<exists>m\<in>\<omega>. k #- i = succ(m))" by (rule natE [of "k #- i"]) simp_all
  then show ?case
  proof
    assume "k #- i = 0"
    then show ?thesis unfolding e by simp
  next
    assume "\<exists>m\<in>\<omega>. k #- i = succ(m)"
    then obtain m where m: "m \<in> \<omega>" "k #- i = succ(m)" by blast
    have "k #- i \<le> k" using k by (rule diff_le_self)
    then have "m \<in> k" unfolding m(2) by (rule ltD [OF succ_leE])
    then show ?thesis unfolding e m(2) bar_succ [OF m(1)] using b m(1) by simp
  qed
qed

text \<open>The length and the entries of a coded sequence\<close>

definition code_len :: "i \<Rightarrow> i"
  where "code_len(c) \<equiv> nat_rec(c, 0, \<lambda>i r. if chop(i,c) \<noteq> 0 then succ(i) else r)"

definition code_ent :: "[i,i] \<Rightarrow> i"
  where "code_ent(c,i) \<equiv> top_of(chop(code_len(c) #- succ(i),c))"

lemma bar_eq_0: "k \<in> \<omega> \<Longrightarrow> bar(b,k) = 0 \<longleftrightarrow> k = 0"
  by (erule natE) (simp_all add: bar_succ)

lemma code_len_bar: assumes k: "k \<in> \<omega>" and b: "\<forall>i\<in>k. b`i \<in> \<omega>" shows "code_len(bar(b,k)) = k"
proof -
  let ?c = "bar(b,k)"
  have n: "nat_rec(n, 0, \<lambda>i r. if chop(i,?c) \<noteq> 0 then succ(i) else r) = n \<inter> k" if "n \<in> \<omega>" for n using that
  proof (induct n rule: nat_induct)
    case 0 show ?case by (simp add: nat_rec_0)
  next
    case (succ n)
    have z: "chop(n,?c) = 0 \<longleftrightarrow> k \<le> n"
      unfolding chop_bar [OF k b succ(1)] using bar_eq_0 [of "k #- n" b] diff_0_iff [OF k succ(1)] by simp
    show ?case unfolding nat_rec_succ [OF succ(1)] succ(2)
    proof (cases "k \<le> n")
      case True
      then have "k \<subseteq> n" by (rule le_imp_subset)
      then have "n \<inter> k = k" "succ(n) \<inter> k = k" by blast+
      then show "(if chop(n,?c) \<noteq> 0 then succ(n) else n \<inter> k) = succ(n) \<inter> k" using z True by simp
    next
      case False
      then have "n < k" using not_le_iff_lt k succ(1) by (blast intro: nat_into_Ord)
      then have "succ(n) \<subseteq> k" by (intro le_imp_subset succ_leI)
      then have "succ(n) \<inter> k = succ(n)" by blast
      then show "(if chop(n,?c) \<noteq> 0 then succ(n) else n \<inter> k) = succ(n) \<inter> k" using z False by simp
    qed
  qed
  have "k \<subseteq> ?c" using bar_upper [OF k] by (rule le_imp_subset)
  then have "?c \<inter> k = k" by blast
  then show ?thesis unfolding code_len_def using n [of ?c] k by simp
qed

lemma code_ent_bar: assumes k: "k \<in> \<omega>" and b: "\<forall>i\<in>k. b`i \<in> \<omega>" and i: "i \<in> k" shows "code_ent(bar(b,k),i) = b`i"
proof -
  have iw: "i \<in> \<omega>" using i k by (rule Ord_trans [OF _ _ Ord_nat])
  let ?m = "k #- succ(i)"
  have "succ(i) \<le> k" using i k by (intro succ_leI ltI) (blast intro: nat_into_Ord)+
  then have "succ(i) #+ ?m = k" using k by (rule add_diff_inverse)
  then have "k #- ?m = (succ(i) #+ ?m) #- ?m" by simp
  also have "\<dots> = succ(i)" using iw by (simp only: diff_add_inverse2 natify_ident nat_succI)
  finally have "k #- ?m = succ(i)" .
  then show ?thesis unfolding code_ent_def code_len_bar [OF k b] chop_bar [OF k b diff_type]
    using bar_succ [OF iw] iw bspec [OF b i] by simp
qed

text \<open>Every natural number is the code of a finite sequence.\<close>

lemma decode: assumes c: "c \<in> \<omega>" shows "\<exists>k\<in>\<omega>. \<exists>s \<in> k \<rightarrow> \<omega>. c = bar(s,k)"
  using c
proof (induct c rule: complete_induct_rule)
  case (less c)
  have "c = 0 \<or> (\<exists>z\<in>\<omega>. c = succ(z))" using less(1) by (rule natE) simp_all
  then show ?case
  proof
    assume "c = 0" then show ?thesis by (intro bexI [of _ 0]) simp_all
  next
    assume "\<exists>z\<in>\<omega>. c = succ(z)"
    then obtain z where z: "z \<in> \<omega>" "c = succ(z)" by blast
    have e: "cantor(cfst(z),csnd(z)) = z" using z(1) by (rule cantor_cfst_csnd)
    have "cfst(z) \<le> z" using cantor_upper1 [of "cfst(z)" "csnd(z)"] unfolding e by simp
    then have "cfst(z) \<in> c" unfolding z(2) by (rule ltD)
    from less(2) [OF this] obtain k s where s: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" "cfst(z) = bar(s,k)" by blast
    let ?t = "snoc(k,s,csnd(z))"
    have "bar(?t,k) = bar(s,k)" by (rule bar_cong [OF s(1) snoc_old [OF s(2)]])
    then have "bar(?t,succ(k)) = c" unfolding bar_succ [OF s(1)] snoc_last [OF s(2)] z(2) s(3) [symmetric] using e by simp
    then show ?thesis using snoc_type [OF s(2) csnd_type] s(1) by (intro bexI [of _ "succ(k)"] bexI [of _ ?t]) simp_all
  qed
qed

lemma REC_chop [recs]: "REC(Y,A) \<Longrightarrow> REC(Y,C) \<Longrightarrow> REC(Y,\<lambda>e. chop(A(e),C(e)))"
  unfolding chop_def by (rule REC_natrec) (assumption | intro recs)+

lemma REC_top_of [recs]: "REC(Y,C) \<Longrightarrow> REC(Y,\<lambda>e. top_of(C(e)))"
  unfolding top_of_def by (intro recs)

lemma REC_code_len [recs]: "REC(Y,C) \<Longrightarrow> REC(Y,\<lambda>e. code_len(C(e)))"
proof (rule REC_subst [of _ code_len])
  show "REC(Y,\<lambda>e. code_len(e))" unfolding code_len_def by (rule REC_natrec) (intro recs)+
qed

lemma REC_code_ent [recs]: "REC(Y,C) \<Longrightarrow> REC(Y,A) \<Longrightarrow> REC(Y,\<lambda>e. code_ent(C(e),A(e)))"
proof (rule REC_pair [of _ code_ent])
  show "REC(Y,\<lambda>d. code_ent(cfst(d),csnd(d)))" unfolding code_ent_def by (intro recs)
qed

text \<open>The same numbers serve as codes of finite sets: \<open>code_mem(x,c)\<close> says that \<open>x\<close> is a term of the sequence with code \<open>c\<close>.\<close>

definition code_mem :: "[i,i] \<Rightarrow> o"
  where "code_mem(x,c) \<equiv> \<exists>i\<in>c. chop(i,c) \<noteq> 0 \<and> top_of(chop(i,c)) = x"

lemma DEC_code_mem [recs]: "REC(Y,A) \<Longrightarrow> REC(Y,C) \<Longrightarrow> DEC(Y,\<lambda>e. code_mem(A(e),C(e)))"
proof (rule DEC_pair [of _ code_mem])
  show "DEC(Y,\<lambda>d. code_mem(cfst(d),csnd(d)))" unfolding code_mem_def by (intro recs)
qed

lemma code_mem_0: "\<not> code_mem(x,0)"
  unfolding code_mem_def by simp

lemma chop_cons: assumes c: "c \<in> \<omega>" "x \<in> \<omega>" shows "i \<in> \<omega> \<Longrightarrow> chop(succ(i),succ(cantor(c,x))) = chop(i,c)"
proof (induct i rule: nat_induct)
  case 0 show ?case using c by (simp add: chop_succ)
next
  case (succ i)
  show ?case unfolding chop_succ [OF nat_succI [OF succ(1)]] succ(2) chop_succ [OF succ(1), of c] ..
qed

lemma chop_bound: assumes c: "c \<in> \<omega>" and i: "i \<in> \<omega>" and n: "chop(i,c) \<noteq> 0" shows "i \<in> c"
proof -
  from decode [OF c] obtain k s where s: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" "c = bar(s,k)" by blast
  have t: "\<forall>i\<in>k. s`i \<in> \<omega>" using apply_type [OF s(2)] by blast
  have "bar(s,k #- i) \<noteq> 0" using n unfolding s(3) chop_bar [OF s(1) t i] .
  then have "k #- i \<noteq> 0" by (rule contrapos) simp
  then have "\<not> k \<le> i" using diff_0_iff [OF s(1) i] by blast
  then have "i < k" using not_le_iff_lt s(1) i by (blast intro: nat_into_Ord)
  then have "i < c" unfolding s(3) using bar_upper [OF s(1)] by (rule lt_trans2)
  then show ?thesis by (rule ltD)
qed

lemma code_mem_cons: assumes c: "c \<in> \<omega>" "m \<in> \<omega>" shows "code_mem(x,succ(cantor(c,m))) \<longleftrightarrow> x = m \<or> code_mem(x,c)"
proof
  let ?w = "succ(cantor(c,m))"
  assume "code_mem(x,?w)"
  then obtain i where i: "i \<in> ?w" "chop(i,?w) \<noteq> 0" "top_of(chop(i,?w)) = x" unfolding code_mem_def by blast
  have "?w \<in> \<omega>" by simp
  with i(1) have "i \<in> \<omega>" by (rule Ord_trans [OF _ _ Ord_nat])
  then have "i = 0 \<or> (\<exists>j\<in>\<omega>. i = succ(j))" by (rule natE) simp_all
  then show "x = m \<or> code_mem(x,c)"
  proof
    assume "i = 0" then show ?thesis using i(3) c by simp
  next
    assume "\<exists>j\<in>\<omega>. i = succ(j)"
    then obtain j where j: "j \<in> \<omega>" "i = succ(j)" by blast
    have "chop(j,c) \<noteq> 0" "top_of(chop(j,c)) = x" using i(2,3) unfolding j(2) chop_cons [OF c j(1)] by blast+
    then show ?thesis unfolding code_mem_def using chop_bound [OF c(1) j(1)] by blast
  qed
next
  let ?w = "succ(cantor(c,m))"
  assume "x = m \<or> code_mem(x,c)"
  then show "code_mem(x,?w)"
  proof
    assume "x = m"
    have "0 \<in> ?w" by (rule ltD) simp
    then show ?thesis unfolding code_mem_def using c \<open>x = m\<close> by (intro bexI [of _ 0]) simp_all
  next
    assume "code_mem(x,c)"
    then obtain i where i: "i \<in> c" "chop(i,c) \<noteq> 0" "top_of(chop(i,c)) = x" unfolding code_mem_def by blast
    have iw: "i \<in> \<omega>" using i(1) c(1) by (rule Ord_trans [OF _ _ Ord_nat])
    have "i < c" using i(1) c(1) by (blast intro: ltI nat_into_Ord)
    also have "c \<le> cantor(c,m)" using c(1) by (rule cantor_upper1)
    finally have "succ(i) \<in> ?w" by (intro ltD) simp
    then show ?thesis unfolding code_mem_def using i(2,3) chop_cons [OF c iw] by (intro bexI [of _ "succ(i)"]) simp_all
  qed
qed

text \<open>
  Recursion on all smaller numbers. \<open>table(Q,n)\<close> codes the set of all \<open>x < n\<close> that are accepted. Whether \<open>x\<close> is accepted is
  decided by the relation \<open>Q\<close> from \<open>x\<close> and the table for the numbers less than \<open>x\<close>.
\<close>

definition table :: "[[i,i] \<Rightarrow> o,i] \<Rightarrow> i"
  where "table(Q,n) \<equiv> nat_rec(n, 0, \<lambda>m w. if Q(m,w) then succ(cantor(w,m)) else w)"

lemma table_succ: "n \<in> \<omega> \<Longrightarrow> table(Q,succ(n)) = (if Q(n,table(Q,n)) then succ(cantor(table(Q,n),n)) else table(Q,n))"
  unfolding table_def by (rule nat_rec_succ)

lemma table_0: "table(Q,0) = 0"
  unfolding table_def by (rule nat_rec_0)

lemma table_type: "n \<in> \<omega> \<Longrightarrow> table(Q,n) \<in> \<omega>"
  by (induct n rule: nat_induct) (simp_all add: table_0 table_succ)

lemma table_mem: "n \<in> \<omega> \<Longrightarrow> code_mem(x,table(Q,n)) \<longleftrightarrow> x \<in> n \<and> Q(x,table(Q,x))"
proof (induct n rule: nat_induct)
  case 0 show ?case unfolding table_0 using code_mem_0 by simp
next
  case (succ n)
  show ?case
  proof (cases "Q(n,table(Q,n))")
    case True
    then have "code_mem(x,table(Q,succ(n))) \<longleftrightarrow> x = n \<or> code_mem(x,table(Q,n))"
      unfolding table_succ [OF succ(1)] using code_mem_cons [OF table_type [OF succ(1)] succ(1)] by simp
    then show ?thesis unfolding succ(2) using True by blast
  next
    case False
    then have "code_mem(x,table(Q,succ(n))) \<longleftrightarrow> code_mem(x,table(Q,n))" unfolding table_succ [OF succ(1)] by simp
    then show ?thesis unfolding succ(2) using False by blast
  qed
qed

lemma REC_table: assumes Q: "DEC(Y,\<lambda>d. Q(cfst(d),csnd(d)))" and A: "REC(Y,A)" shows "REC(Y,\<lambda>e. table(Q,A(e)))"
  unfolding table_def
proof (rule REC_natrec [OF A REC_numbers(1)])
  have "DEC(Y,\<lambda>d. Q(cfst(d),cfst(csnd(d))))" by (rule DEC_pair [OF Q]) (intro recs)+
  then show "REC(Y,\<lambda>d. if Q(cfst(d),cfst(csnd(d))) then succ(cantor(cfst(csnd(d)),cfst(d))) else cfst(csnd(d)))" by (intro recs)
qed

section \<open>Sets of numbers and sets of finite sequences that are recursive in an oracle\<close>

definition recursive_set :: "[i,i] \<Rightarrow> o"
  where "recursive_set(Y,A) \<equiv> A \<subseteq> \<omega> \<and> recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. if a`0 \<in> A then 1 else 0)"

lemma recursive_set_I: assumes P: "DEC(Y,P)" shows "recursive_set(Y,{n\<in>\<omega>. P(n)})"
proof -
  have "recursive_in(Y,1,\<lambda>a\<in>1\<rightarrow>\<omega>. if P(a`0) then 1 else 0)" using P unfolding DEC_def REC_def RK_def .
  moreover have "(\<lambda>a\<in>1\<rightarrow>\<omega>. if a`0 \<in> {n\<in>\<omega>. P(n)} then 1 else 0) = (\<lambda>a\<in>1\<rightarrow>\<omega>. if P(a`0) then 1 else 0)"
  proof (rule lam_cong [OF refl])
    fix a assume "a \<in> 1 \<rightarrow> \<omega>"
    then have "a`0 \<in> \<omega>" by (rule apply_type) simp
    then show "(if a`0 \<in> {n\<in>\<omega>. P(n)} then 1 else 0) = (if P(a`0) then 1 else 0)" by simp
  qed
  ultimately show ?thesis unfolding recursive_set_def by auto
qed

text \<open>The code of a finite sequence \<open>s\<close>, which is a function on \<open>k = {0, \<dots>, k-1}\<close> for some \<open>k \<in> \<omega>\<close>\<close>

definition seq_code :: "i \<Rightarrow> i"
  where "seq_code(s) \<equiv> bar(s,domain(s))"

lemma seq_code: "s \<in> k \<rightarrow> \<omega> \<Longrightarrow> seq_code(s) = bar(s,k)"
  unfolding seq_code_def by (simp add: domain_of_fun)

lemma seq_code_inj: assumes s: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" and t: "m \<in> \<omega>" "t \<in> m \<rightarrow> \<omega>" and e: "seq_code(s) = seq_code(t)" shows "s = t"
proof -
  have sw: "\<forall>i\<in>k. s`i \<in> \<omega>" and tw: "\<forall>i\<in>m. t`i \<in> \<omega>" using apply_type [OF s(2)] apply_type [OF t(2)] by blast+
  have e: "bar(s,k) = bar(t,m)" using e unfolding seq_code [OF s(2)] seq_code [OF t(2)] .
  have km: "k = m" using code_len_bar [OF s(1) sw] code_len_bar [OF t(1) tw] unfolding e by simp
  have "s`i = t`i" if i: "i \<in> k" for i
    using code_ent_bar [OF s(1) sw i] code_ent_bar [OF t(1) tw i [unfolded km]] unfolding e by simp
  then show ?thesis by (rule fun_extension [OF s(2) t(2) [folded km]])
qed

text \<open>Cantor's function is a recursive bijection.\<close>

definition cantor_map :: i
  where "cantor_map \<equiv> \<lambda>z\<in>\<omega> \<times> \<omega>. cantor(fst(z),snd(z))"

lemma cantor_map_bij: "cantor_map \<in> bij(\<omega> \<times> \<omega>,\<omega>)"
  unfolding cantor_map_def
proof (rule lam_bijective [where d = "\<lambda>n. \<langle>cfst(n),csnd(n)\<rangle>"])
  show "\<langle>cfst(n),csnd(n)\<rangle> \<in> \<omega> \<times> \<omega>" for n by simp
  show "\<langle>cfst(cantor(fst(z),snd(z))),csnd(cantor(fst(z),snd(z)))\<rangle> = z" if "z \<in> \<omega> \<times> \<omega>" for z using that by auto
  show "cantor(fst(\<langle>cfst(n),csnd(n)\<rangle>),snd(\<langle>cfst(n),csnd(n)\<rangle>)) = n" if "n \<in> \<omega>" for n using cantor_cfst_csnd [OF that] by simp
qed simp

lemma cantor_map_recursive: "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. cantor_map`\<langle>a`0,a`1\<rangle>)"
proof -
  have "(\<lambda>a\<in>2\<rightarrow>\<omega>. cantor_map`\<langle>a`0,a`1\<rangle>) = (\<lambda>a\<in>2\<rightarrow>\<omega>. cantor(a`0,a`1))"
  proof (rule lam_cong [OF refl])
    fix a assume a: "a \<in> 2 \<rightarrow> \<omega>"
    have "a`0 \<in> \<omega>" "a`1 \<in> \<omega>" by (simp_all add: apply_type [OF a])
    then show "cantor_map`\<langle>a`0,a`1\<rangle> = cantor(a`0,a`1)" unfolding cantor_map_def by simp
  qed
  then show ?thesis using RK_cantor [of 0, unfolded RK_def] by simp
qed

section \<open>Explicit forms of primitive recursion and minimization\<close>

lemma rec_explicit:
  assumes f: "f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>"
    and e: "\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n)))"
  shows "f = (\<lambda>b\<in>succ(k)\<rightarrow>\<omega>. nat_rec(b`k, g`(\<lambda>i\<in>k. b`i), \<lambda>n r. h`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r)))"
proof (rule sym, rule trans [OF lam_cong [OF refl] eta [OF f]])
  have val: "f`snoc(k,a,n) = nat_rec(n, g`a, \<lambda>n r. h`snoc(succ(k),snoc(k,a,n),r))" if a: "a \<in> k \<rightarrow> \<omega>" and n: "n \<in> \<omega>" for a n
    using n
  proof (induct n rule: nat_induct)
    case 0 show ?case using e a by (simp add: nat_rec_0)
  next
    case (succ n) show ?case unfolding nat_rec_succ [OF succ(1)] succ(2) [symmetric] using e a succ(1) by blast
  qed
  fix b assume b: "b \<in> succ(k) \<rightarrow> \<omega>"
  have "seg(b,k) \<in> k \<rightarrow> \<omega>" using b by (rule seg_type) blast
  moreover have "b`k \<in> \<omega>" using b by (rule apply_type) blast
  moreover have "snoc(k,seg(b,k),b`k) = b" unfolding snoc_def seg_succ [symmetric] by (rule seg_self [OF b])
  ultimately show "nat_rec(b`k, g`(\<lambda>i\<in>k. b`i), \<lambda>n r. h`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r)) = f`b"
    using val [of "seg(b,k)" "b`k"] unfolding seg_def by simp
qed

lemma min_explicit:
  assumes f: "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" and e: "\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0)"
  shows "f = (\<lambda>a\<in>k\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> g`snoc(k,a,n) = 0)"
proof (rule sym, rule trans [OF lam_cong [OF refl] eta [OF f]])
  fix a assume a: "a \<in> k \<rightarrow> \<omega>"
  have fa: "f`a \<in> \<omega>" using f a by (rule apply_type)
  show "(\<mu> n. n \<in> \<omega> \<and> g`snoc(k,a,n) = 0) = f`a"
  proof (rule Least_equality)
    show "f`a \<in> \<omega> \<and> g`snoc(k,a,f`a) = 0" using fa e a by blast
    show "Ord(f`a)" using fa by (rule nat_into_Ord)
    show "\<not> (n \<in> \<omega> \<and> g`snoc(k,a,n) = 0)" if "n < f`a" for n using ltD [OF that] e a by blast
  qed
qed

end
