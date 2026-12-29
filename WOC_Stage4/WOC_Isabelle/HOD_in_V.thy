theory HOD_in_V
  imports Adjoining_a_Set
begin

text \<open>
  Ordinal definability in an inner model \<open>V\<close>.

  In this part of the development the universe of sets is an extension of \<open>V\<close>, for instance a forcing extension.
  \<open>V\<close> is a class, and it is an inner model of the universe. A set is ordinal definable in \<open>V\<close> if, for some ordinal \<open>\<theta>\<close>,
  it is the only element of \<open>V\<^sub>\<theta>\<close> (computed in \<open>V\<close>) that satisfies some formula with some ordinals below \<open>\<theta>\<close> as parameters.
  If \<open>V\<close> is the class of all sets, this is the notion used in the file \<open>Ordinal_Definability\<close>.

  It is shown that the sets that are ordinal definable in \<open>V\<close> are closed under the Goedel operations. So the rules of
  the file \<open>Inner_Model_Operations\<close> apply to them. It follows that the class HOD of \<open>V\<close> is an inner model, and that
  it contains every subset of one of its members that is defined in \<open>V\<close> by a formula with ordinals as parameters.
\<close>

declare iff_trans [trans] lt_trans1 [trans] lt_trans2 [trans]

section \<open>Translations of formulas\<close>

text \<open>\<open>bounded(p)`n\<close> is the formula \<open>p\<close> with all quantifiers restricted to the set that is inserted into the list of
  parameters at position \<open>n\<close>.\<close>

consts bounded :: "i \<Rightarrow> i"
primrec
  "bounded(Member(x,y)) = (\<lambda>n\<in>nat. Member(incr_var(x,n), incr_var(y,n)))"
  "bounded(Equal(x,y)) = (\<lambda>n\<in>nat. Equal(incr_var(x,n), incr_var(y,n)))"
  "bounded(Nand(p,q)) = (\<lambda>n\<in>nat. Nand(bounded(p)`n, bounded(q)`n))"
  "bounded(Forall(p)) = (\<lambda>n\<in>nat. Forall(Implies(Member(0,succ(n)), bounded(p)`succ(n))))"

lemma bounded_type [TC]: "p \<in> formula \<Longrightarrow> bounded(p) \<in> nat \<rightarrow> formula"
  by (induct_tac p) simp_all

lemma sats_bounded:
  assumes p: "p \<in> formula" and A: "A \<in> M" "A \<subseteq> M" and e: "e \<in> list(A)"
  shows "\<forall>b\<in>list(A). sats(M, bounded(p)`length(b), b @ Cons(A,e)) \<longleftrightarrow> sats(A, p, b @ e)"
proof -
  have lM: "l \<in> list(M)" if "l \<in> list(A)" for l using list_mono [OF A(2)] that by blast
  have nth_ins: "nth(incr_var(i,length(b)), b @ Cons(A,e)) = nth(i, b @ e)" if "i \<in> nat" "b \<in> list(A)" for i b
  proof (cases "i < length(b)")
    case True then show ?thesis using that e by (simp add: incr_var_lt nth_append)
  next
    case False
    then have le: "length(b) \<le> i" using that by (simp add: not_lt_iff_le length_type)
    then have "\<not> succ(i) < length(b)" using lt_trans2 [OF leI [THEN lt_trans1]] le_imp_not_lt [OF leI [THEN succ_leI]]
      by (blast dest: leI lt_trans2 elim: lt_irrefl)
    then show ?thesis using that e le False by (simp add: incr_var_le nth_append diff_succ length_type)
  qed
  have t: "b @ Cons(A,e) \<in> list(M)" "b @ e \<in> list(A)" "length(b) \<in> nat" if "b \<in> list(A)" for b
    using lM [OF that] lM [OF e] A(1) e that by (simp_all add: length_type)
  show ?thesis using p
  proof (induct set: formula)
    case (Member i j)
    show ?case
    proof
      fix b assume b: "b \<in> list(A)"
      show "sats(M, bounded(Member(i,j))`length(b), b @ Cons(A,e)) \<longleftrightarrow> sats(A, Member(i,j), b @ e)"
        using t [OF b] nth_ins [OF _ b] Member by simp
    qed
  next
    case (Equal i j)
    show ?case
    proof
      fix b assume b: "b \<in> list(A)"
      show "sats(M, bounded(Equal(i,j))`length(b), b @ Cons(A,e)) \<longleftrightarrow> sats(A, Equal(i,j), b @ e)"
        using t [OF b] nth_ins [OF _ b] Equal by simp
    qed
  next
    case (Nand p q)
    show ?case
    proof
      fix b assume b: "b \<in> list(A)"
      show "sats(M, bounded(Nand(p,q))`length(b), b @ Cons(A,e)) \<longleftrightarrow> sats(A, Nand(p,q), b @ e)"
        using t [OF b] Nand(2,4) b by simp
    qed
  next
    case (Forall p)
    show ?case
    proof
      fix b assume b: "b \<in> list(A)"
      have "\<not> length(b) < length(b)" by (blast elim: lt_irrefl)
      then have n: "nth(succ(length(b)), Cons(x, b @ Cons(A,e))) = A" for x
        using b e by (simp add: nth_append length_type)
      have IH: "sats(M, bounded(p)`succ(length(b)), Cons(x, b @ Cons(A,e))) \<longleftrightarrow> sats(A, p, Cons(x, b @ e))" if "x \<in> A" for x
        using Forall(2) [THEN bspec, of "Cons(x,b)"] that b by simp
      have "sats(M, bounded(Forall(p))`length(b), b @ Cons(A,e)) \<longleftrightarrow>
          (\<forall>x\<in>M. x \<in> A \<longrightarrow> sats(M, bounded(p)`succ(length(b)), Cons(x, b @ Cons(A,e))))"
        using t [OF b] n by simp
      also have "\<dots> \<longleftrightarrow> (\<forall>x\<in>A. sats(A, p, Cons(x, b @ e)))" using IH A(2) by blast
      finally show "sats(M, bounded(Forall(p))`length(b), b @ Cons(A,e)) \<longleftrightarrow> sats(A, Forall(p), b @ e)"
        using t [OF b] by simp
    qed
  qed
qed

section \<open>The sets \<open>V\<^sub>\<beta>\<close> as defined sets\<close>

text \<open>\<open>\<langle>x,y\<rangle> \<in> f\<close>, as a formula\<close>

definition in_rel_fm :: "[i,i,i] \<Rightarrow> i"
  where "in_rel_fm(x,y,f) \<equiv> Exists(And(pair_fm(succ(x),succ(y),0), Member(0,succ(f))))"

lemma in_rel_fm_type [TC]: "x \<in> nat \<Longrightarrow> y \<in> nat \<Longrightarrow> f \<in> nat \<Longrightarrow> in_rel_fm(x,y,f) \<in> formula"
  unfolding in_rel_fm_def by simp

lemma sats_in_rel_fm:
  assumes M: "Transset(M)" and x: "x \<in> nat" "y \<in> nat" "f \<in> nat" and e: "e \<in> list(M)" and f: "nth(f,e) \<in> M"
  shows "sats(M, in_rel_fm(x,y,f), e) \<longleftrightarrow> \<langle>nth(x,e),nth(y,e)\<rangle> \<in> nth(f,e)"
proof -
  have "sats(M, in_rel_fm(x,y,f), e) \<longleftrightarrow> (\<exists>c\<in>M. c = \<langle>nth(x,e),nth(y,e)\<rangle> \<and> c \<in> nth(f,e))"
    unfolding in_rel_fm_def using x e by (simp add: pair_in_set [OF M])
  also have "\<dots> \<longleftrightarrow> \<langle>nth(x,e),nth(y,e)\<rangle> \<in> nth(f,e)" using M f unfolding Transset_def by blast
  finally show ?thesis .
qed

text \<open>A formula that says, in a transitive set \<open>M\<close>, that the rank of \<open>t\<close> is less than \<open>\<beta>\<close>. It says that some relation \<open>f\<close> on a
  transitive set \<open>d\<close> with \<open>t \<in> d\<close> takes values in \<open>\<beta>\<close> and is increasing.\<close>

definition increasing_fm :: i
  where "increasing_fm \<equiv> Implies(And(Member(3,4), And(Member(2,3),
    And(in_rel_fm(2,1,5), in_rel_fm(3,0,5)))), Member(1,0))"

definition rank_below_fm :: i
  where "rank_below_fm \<equiv> Exists(Exists(And(Member(2,0), And(
    Forall(Forall(Implies(And(Member(1,2), Member(0,1)), Member(0,2)))), And(
    Forall(Implies(Member(0,1), Exists(And(Member(0,5), in_rel_fm(1,0,3))))),
    Forall(Forall(Forall(Forall(increasing_fm)))))))))"

lemma rank_below_fm_type [TC]: "increasing_fm \<in> formula" "rank_below_fm \<in> formula"
  unfolding rank_below_fm_def increasing_fm_def by simp_all

lemma sats_rank_below_fm:
  assumes M: "Transset(M)" and t: "t \<in> M" and \<beta>: "\<beta> \<in> M" and l: "l \<in> list(M)"
  shows "sats(M, rank_below_fm, Cons(t,Cons(\<beta>,l))) \<longleftrightarrow>
    (\<exists>f\<in>M. \<exists>d\<in>M. t \<in> d \<and> (\<forall>u\<in>M. \<forall>v\<in>M. u \<in> d \<and> v \<in> u \<longrightarrow> v \<in> d) \<and>
      (\<forall>u\<in>M. u \<in> d \<longrightarrow> (\<exists>a\<in>M. a \<in> \<beta> \<and> \<langle>u,a\<rangle> \<in> f)) \<and>
      (\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M. u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b))"
proof -
  let ?P2 = "Forall(Forall(Implies(And(Member(1,2), Member(0,1)), Member(0,2))))"
  let ?P3 = "Forall(Implies(Member(0,1), Exists(And(Member(0,5), in_rel_fm(1,0,3)))))"
  let ?P4 = "Forall(Forall(Forall(Forall(increasing_fm))))"
  let ?E = "\<lambda>f d. Cons(d,Cons(f,Cons(t,Cons(\<beta>,l))))"
  have o: "sats(M, Exists(Exists(And(Member(2,0), And(p, And(q, r))))), Cons(t,Cons(\<beta>,l))) \<longleftrightarrow>
      (\<exists>f\<in>M. \<exists>d\<in>M. t \<in> d \<and> sats(M, p, ?E(f,d)) \<and> sats(M, q, ?E(f,d)) \<and> sats(M, r, ?E(f,d)))" for p q r
    using t \<beta> l by simp
  have 2: "sats(M, ?P2, ?E(f,d)) \<longleftrightarrow> (\<forall>u\<in>M. \<forall>v\<in>M. u \<in> d \<and> v \<in> u \<longrightarrow> v \<in> d)" if "f \<in> M" "d \<in> M" for f d
    using that t \<beta> l by simp
  have 3: "sats(M, ?P3, ?E(f,d)) \<longleftrightarrow> (\<forall>u\<in>M. u \<in> d \<longrightarrow> (\<exists>a\<in>M. a \<in> \<beta> \<and> \<langle>u,a\<rangle> \<in> f))" if "f \<in> M" "d \<in> M" for f d
    using that t \<beta> l by (simp add: sats_in_rel_fm [OF M])
  have 4: "sats(M, ?P4, ?E(f,d)) \<longleftrightarrow> (\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M. u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b)"
    if fd: "f \<in> M" "d \<in> M" for f d
  proof -
    have i: "sats(M, increasing_fm, Cons(b,Cons(a,Cons(v,Cons(u,?E(f,d)))))) \<longleftrightarrow>
        (u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b)" if "u \<in> M" "v \<in> M" "a \<in> M" "b \<in> M" for u v a b
      unfolding increasing_fm_def using that fd t \<beta> l by (simp add: sats_in_rel_fm [OF M])
    have "sats(M, ?P4, ?E(f,d)) \<longleftrightarrow> (\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M.
        sats(M, increasing_fm, Cons(b,Cons(a,Cons(v,Cons(u,?E(f,d)))))))" using fd t \<beta> l by simp
    also have "\<dots> \<longleftrightarrow> (\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M. u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b)"
      by (intro ball_cong refl i)
    finally show ?thesis .
  qed
  have "sats(M, rank_below_fm, Cons(t,Cons(\<beta>,l))) \<longleftrightarrow>
      (\<exists>f\<in>M. \<exists>d\<in>M. t \<in> d \<and> sats(M, ?P2, ?E(f,d)) \<and> sats(M, ?P3, ?E(f,d)) \<and> sats(M, ?P4, ?E(f,d)))"
    unfolding rank_below_fm_def by (rule o)
  also have "\<dots> \<longleftrightarrow> (\<exists>f\<in>M. \<exists>d\<in>M. t \<in> d \<and> (\<forall>u\<in>M. \<forall>v\<in>M. u \<in> d \<and> v \<in> u \<longrightarrow> v \<in> d) \<and>
      (\<forall>u\<in>M. u \<in> d \<longrightarrow> (\<exists>a\<in>M. a \<in> \<beta> \<and> \<langle>u,a\<rangle> \<in> f)) \<and>
      (\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M. u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b))"
    by (intro bex_cong refl conj_cong iff_refl 2 3 4)
  finally show ?thesis .
qed

lemma rank_below:
  assumes f: "f \<in> M" and d: "d \<in> M" "t \<in> d" and M: "Transset(M)" and \<beta>: "Ord(\<beta>)"
    and tr: "\<forall>u\<in>M. \<forall>v\<in>M. u \<in> d \<and> v \<in> u \<longrightarrow> v \<in> d"
    and val: "\<forall>u\<in>M. u \<in> d \<longrightarrow> (\<exists>a\<in>M. a \<in> \<beta> \<and> \<langle>u,a\<rangle> \<in> f)"
    and inc: "\<forall>u\<in>M. \<forall>v\<in>M. \<forall>a\<in>M. \<forall>b\<in>M. u \<in> d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> f \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> a \<in> b"
  shows "rank(t) \<in> \<beta>"
proof -
  have mM: "x \<in> M" if "x \<in> y" "y \<in> M" for x y using M that unfolding Transset_def by blast
  have r: "u \<in> d \<longrightarrow> (\<forall>b. b \<in> \<beta> \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> rank(u) \<subseteq> b)" for u
  proof (rule eps_induct [of _ u])
    fix u assume IH: "\<forall>v\<in>u. v \<in> d \<longrightarrow> (\<forall>b. b \<in> \<beta> \<and> \<langle>v,b\<rangle> \<in> f \<longrightarrow> rank(v) \<subseteq> b)"
    show "u \<in> d \<longrightarrow> (\<forall>b. b \<in> \<beta> \<and> \<langle>u,b\<rangle> \<in> f \<longrightarrow> rank(u) \<subseteq> b)"
    proof (intro impI allI, elim conjE)
      fix b assume u: "u \<in> d" and b: "b \<in> \<beta>" and ub: "\<langle>u,b\<rangle> \<in> f"
      have uM: "u \<in> M" using mM [OF u d(1)] .
      have bM: "b \<in> M" using transitive_pair(2) [OF M mM [OF ub f]] .
      have oB: "Ord(b)" using Ord_in_Ord [OF \<beta> b] .
      have "succ(rank(v)) \<subseteq> b" if v: "v \<in> u" for v
      proof -
        have vM: "v \<in> M" using mM [OF v uM] .
        have vd: "v \<in> d" using tr uM vM u v by blast
        from val vM vd obtain a where a: "a \<in> M" "a \<in> \<beta>" "\<langle>v,a\<rangle> \<in> f" by blast
        have ab: "a \<in> b" using inc uM vM a(1) bM u v a(3) ub by blast
        have "rank(v) \<subseteq> a" using IH v vd a(2,3) by blast
        moreover have "Ord(a)" using Ord_in_Ord [OF \<beta> a(2)] .
        ultimately have "rank(v) \<le> a" by (intro subset_imp_le) simp_all
        also have "a < b" using ab oB by (rule ltI)
        finally have "succ(rank(v)) \<le> b" by (rule succ_leI)
        then show ?thesis by (rule le_imp_subset)
      qed
      then show "rank(u) \<subseteq> b" unfolding rank [of u] by blast
    qed
  qed
  have tM: "t \<in> M" using mM [OF d(2,1)] .
  from val tM d(2) obtain a where a: "a \<in> \<beta>" "\<langle>t,a\<rangle> \<in> f" by blast
  then have "rank(t) \<subseteq> a" using r [of t] d(2) by blast
  moreover have "Ord(a)" using Ord_in_Ord [OF \<beta> a(1)] .
  ultimately have "rank(t) \<le> a" by (intro subset_imp_le) simp_all
  also have "a < \<beta>" using a(1) \<beta> by (rule ltI)
  finally show ?thesis by (rule ltD)
qed

section \<open>Definable elements of a level of \<open>V\<close>\<close>

text \<open>The parameters of a definition may be extended. \<open>x\<close> is robustly definable in \<open>M\<close> from the list \<open>e\<close> if some formula
  defines \<open>x\<close> from \<open>e\<close> followed by any further parameters.\<close>

definition robustly_definable :: "[i,i,i] \<Rightarrow> o"
  where "robustly_definable(M,e,x) \<equiv> x \<in> M \<and> e \<in> list(M) \<and> (\<exists>p\<in>formula. \<forall>r\<in>list(M). \<forall>z\<in>M. sats(M, p, Cons(z, e @ r)) \<longleftrightarrow> z = x)"

lemma robust_I:
  assumes M: "0 \<in> M" "x \<in> M" and e: "e \<in> list(M)" and p: "p \<in> formula" "\<And>z. z \<in> M \<Longrightarrow> sats(M, p, Cons(z,e)) \<longleftrightarrow> z = x"
  shows "robustly_definable(M, e @ repeat(0,arity(p)), x)"
  unfolding robustly_definable_def
proof (intro conjI bexI [OF _ p(1)] ballI)
  let ?z = "repeat(0,arity(p))"
  have n: "arity(p) \<in> nat" using p(1) by simp
  have z: "?z \<in> list(M)" using M(1) n by (rule repeat_type)
  show "x \<in> M" by (rule M(2))
  show "e @ ?z \<in> list(M)" using e z by simp
  fix r z assume r: "r \<in> list(M)" and zM: "z \<in> M"
  have l: "length(Cons(z, e @ ?z)) = succ(length(e) #+ arity(p))"
    using e z n by (simp add: length_app length_repeat)
  have "arity(p) \<le> length(Cons(z, e @ ?z))" unfolding l using n length_type [OF e] by (simp add: add_le_self2 leI)
  then have "sats(M, p, Cons(z, e @ ?z) @ r) \<longleftrightarrow> sats(M, p, Cons(z, e @ ?z))"
    using p(1) r zM e z by (intro arity_sats_iff) simp_all
  also have "sats(M, p, Cons(z, e @ ?z)) \<longleftrightarrow> sats(M, p, Cons(z,e))"
    using sats_app_zeroes_iff [OF p(1) M(1) _ n, of "Cons(z,e)"] zM e by simp
  also have "\<dots> \<longleftrightarrow> z = x" using p(2) [OF zM] .
  finally show "sats(M, p, Cons(z, (e @ ?z) @ r)) \<longleftrightarrow> z = x" by simp
qed

lemma robust_append: assumes "robustly_definable(M,e,x)" "r \<in> list(M)" shows "robustly_definable(M, e @ r, x)"
proof -
  from assms(1) obtain p where x: "x \<in> M" and e: "e \<in> list(M)" and p: "p \<in> formula"
      "\<forall>r\<in>list(M). \<forall>z\<in>M. sats(M, p, Cons(z, e @ r)) \<longleftrightarrow> z = x" unfolding robustly_definable_def by blast
  have "sats(M, p, Cons(z, (e @ r) @ s)) \<longleftrightarrow> z = x" if "s \<in> list(M)" "z \<in> M" for s z
    using p(2) [THEN bspec, of "r @ s"] that assms(2) e by (simp add: app_assoc)
  then show ?thesis unfolding robustly_definable_def using x e assms(2) p(1) by (intro conjI bexI [of _ p] ballI) simp_all
qed

lemma robust_Cons: assumes "robustly_definable(M,e,x)" "a \<in> M" shows "robustly_definable(M, Cons(a,e), x)"
proof -
  from assms(1) obtain p where x: "x \<in> M" and e: "e \<in> list(M)" and p: "p \<in> formula"
      "\<forall>r\<in>list(M). \<forall>z\<in>M. sats(M, p, Cons(z, e @ r)) \<longleftrightarrow> z = x" unfolding robustly_definable_def by blast
  have "sats(M, incr_bv(p)`1, Cons(z, Cons(a,e) @ r)) \<longleftrightarrow> z = x" if "r \<in> list(M)" "z \<in> M" for r z
    using sats_incr_bv_iff [OF p(1), of "e @ r" M a "[z]"] p(2) that assms(2) e by simp
  then show ?thesis unfolding robustly_definable_def using x e assms(2) p(1)
    by (intro conjI bexI [of _ "incr_bv(p)`1"] ballI) simp_all
qed

lemma robust_prepend: assumes d: "robustly_definable(M,e,x)" and r: "r \<in> list(M)" shows "robustly_definable(M, r @ e, x)"
  using r by (induct set: list) (use d in \<open>simp_all add: robust_Cons\<close>)

section \<open>Ordinal definability in \<open>V\<close>\<close>

definition OD_in :: "[i \<Rightarrow> o, i] \<Rightarrow> o"
  where "OD_in(V,y) \<equiv> \<exists>\<theta>. Ord(\<theta>) \<and> (\<exists>p\<in>formula. \<exists>e\<in>list(\<theta>). y \<in> Seg(V,\<theta>) \<and>
    (\<forall>z\<in>Seg(V,\<theta>). sats(Seg(V,\<theta>), p, Cons(z,e)) \<longleftrightarrow> z = y))"

locale ground = inner V for V :: "i \<Rightarrow> o"
begin

lemma V_trans: "transitive_class(V)"
  using inner unfolding inner_model_def by blast

lemma Seg_V: "x \<in> Seg(V,\<theta>) \<Longrightarrow> V(x)"
  unfolding Seg_def by blast

lemma Seg_mono: "\<theta> \<le> \<theta>' \<Longrightarrow> Seg(V,\<theta>) \<subseteq> Seg(V,\<theta>')"
  unfolding Seg_def using Vfrom_mono [OF subset_refl le_imp_subset, of \<theta> \<theta>' 0] by blast

lemma ord_Seg: assumes "Ord(\<theta>)" shows "\<theta> \<subseteq> Seg(V,\<theta>)"
proof
  fix \<alpha> assume \<alpha>: "\<alpha> \<in> \<theta>"
  then have o: "Ord(\<alpha>)" using assms by (blast intro: Ord_in_Ord)
  then show "\<alpha> \<in> Seg(V,\<theta>)" unfolding Seg_iff [OF assms] using \<alpha> N_Ord [OF o] by (simp add: rank_of_Ord)
qed

lemma list_Seg: "Ord(\<theta>) \<Longrightarrow> e \<in> list(\<theta>) \<Longrightarrow> e \<in> list(Seg(V,\<theta>))"
  using list_mono [OF ord_Seg] by blast

lemma Seg_in_Seg: assumes "\<beta> < \<theta>" shows "Seg(V,\<beta>) \<in> Seg(V,\<theta>)"
proof -
  have o: "Ord(\<theta>)" "Ord(\<beta>)" using assms by (blast intro: lt_Ord lt_Ord2)+
  have "Seg(V,\<beta>) \<subseteq> Vset(\<beta>)" unfolding Seg_def by blast
  then have "rank(Seg(V,\<beta>)) \<le> rank(Vset(\<beta>))" by (rule rank_mono)
  then have "rank(Seg(V,\<beta>)) \<le> \<beta>" using o(2) by (simp add: rank_Vset)
  then have "rank(Seg(V,\<beta>)) < \<theta>" using assms by (rule lt_trans1)
  then show ?thesis unfolding Seg_iff [OF o(1)] using N_Seg [OF o(2)] by (blast intro: ltD)
qed

lemma Seg_Limit:
  assumes l: "Limit(\<theta>)" shows "Transset(Seg(V,\<theta>))" "0 \<in> Seg(V,\<theta>)"
proof -
  show "Transset(Seg(V,\<theta>))" using V_trans by (rule Seg_Transset)
  have "0 \<in> \<theta>" using Limit_has_0 [OF l] by (rule ltD)
  then show "0 \<in> Seg(V,\<theta>)" using ord_Seg [OF Limit_is_Ord [OF l]] by blast
qed

text \<open>The formula \<open>rank_below_fm\<close> defines \<open>V\<^sub>\<beta>\<close> in \<open>V\<^sub>\<theta>\<close>, for \<open>\<beta> < \<theta>\<close> and \<open>\<theta>\<close> a limit ordinal.\<close>

lemma Seg_defined:
  assumes l: "Limit(\<theta>)" and \<beta>: "\<beta> < \<theta>" and t: "t \<in> Seg(V,\<theta>)" and e: "e \<in> list(Seg(V,\<theta>))"
  shows "sats(Seg(V,\<theta>), rank_below_fm, Cons(t,Cons(\<beta>,e))) \<longleftrightarrow> t \<in> Seg(V,\<beta>)"
proof -
  let ?M = "Seg(V,\<theta>)"
  have o: "Ord(\<theta>)" "Ord(\<beta>)" using \<beta> by (blast intro: lt_Ord lt_Ord2)+
  have \<beta>M: "\<beta> \<in> ?M" using ord_Seg [OF o(1)] ltD [OF \<beta>] by blast
  note M = Seg_Limit(1) [OF l]
  note s = sats_rank_below_fm [OF M t \<beta>M e]
  show ?thesis
  proof
    assume "sats(?M, rank_below_fm, Cons(t,Cons(\<beta>,e)))"
    from s [THEN iffD1, OF this] have "rank(t) \<in> \<beta>"
      by (elim bexE conjE) (rule rank_below [OF _ _ _ M o(2)])
    then show "t \<in> Seg(V,\<beta>)" unfolding Seg_iff [OF o(2)] using Seg_V [OF t] by blast
  next
    assume t\<beta>: "t \<in> Seg(V,\<beta>)"
    let ?d = "Seg(V,\<beta>)" let ?f = "\<lambda>u\<in>?d. rank(u)"
    have rd: "rank(u) \<in> \<beta>" if "u \<in> ?d" for u using that unfolding Seg_iff [OF o(2)] by blast
    have dM: "?d \<in> ?M" using \<beta> by (rule Seg_in_Seg)
    have "?f \<in> ?d \<rightarrow> \<beta>" using rd by (rule lam_type)
    then have "?f \<subseteq> ?d \<times> \<beta>" by (rule fun_is_rel)
    then have "rank(?f) \<le> rank(?d \<times> \<beta>)" by (rule rank_mono)
    also have "?d \<times> \<beta> \<in> Vset(\<theta>)"
      using dM \<beta>M l Transset_0 unfolding Seg_def [of V \<theta>] by (intro prod_in_VLimit) blast+
    then have "rank(?d \<times> \<beta>) < \<theta>" using o(1) by (simp add: Vset_rank_iff rank_of_Ord)
    finally have "rank(?f) < \<theta>" .
    moreover have "V(?f)" by (rule N_by, intro closure FN_const [OF N_Seg [OF o(2)]])
    ultimately have fM: "?f \<in> ?M" unfolding Seg_iff [OF o(1)] by (blast intro: ltD)
    have td: "Transset(?d)" using V_trans by (rule Seg_Transset)
    have pr: "\<langle>u,a\<rangle> \<in> ?f \<longleftrightarrow> u \<in> ?d \<and> a = rank(u)" for u a unfolding lam_def by blast
    have aM: "a \<in> ?M" if "a \<in> \<beta>" for a using that \<beta>M M unfolding Transset_def by blast
    show "sats(?M, rank_below_fm, Cons(t,Cons(\<beta>,e)))"
    proof (rule s [THEN iffD2], rule bexI [OF _ fM], rule bexI [OF _ dM], intro conjI ballI impI)
      show "t \<in> ?d" by (rule t\<beta>)
      show "v \<in> ?d" if "u \<in> ?d \<and> v \<in> u" for u v using that td unfolding Transset_def by blast
      show "\<exists>a\<in>?M. a \<in> \<beta> \<and> \<langle>u,a\<rangle> \<in> ?f" if "u \<in> ?d" for u
        unfolding pr using rd [OF that] aM [OF rd [OF that]] that by blast
      show "a \<in> b" if "u \<in> ?d \<and> v \<in> u \<and> \<langle>v,a\<rangle> \<in> ?f \<and> \<langle>u,b\<rangle> \<in> ?f" for u v a b
        using that rank_lt [of v u] unfolding pr by (blast dest: ltD)
    qed
  qed
qed

text \<open>A set that is ordinal definable in \<open>V\<close> is robustly definable in \<open>V\<^sub>\<theta>\<close> for all sufficiently large limit ordinals \<open>\<theta>\<close>.\<close>

lemma OD_robust:
  assumes x: "OD_in(V,x)"
  shows "\<exists>\<theta>\<^sub>0. Ord(\<theta>\<^sub>0) \<and> (\<forall>\<theta>. Limit(\<theta>) \<and> \<theta>\<^sub>0 < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),e,x)))"
proof -
  from x obtain \<beta> p e where \<beta>: "Ord(\<beta>)" and p: "p \<in> formula" and e: "e \<in> list(\<beta>)" and x\<beta>: "x \<in> Seg(V,\<beta>)"
    and dx: "\<forall>z\<in>Seg(V,\<beta>). sats(Seg(V,\<beta>), p, Cons(z,e)) \<longleftrightarrow> z = x" unfolding OD_in_def by blast
  have "\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),e,x)" if l: "Limit(\<theta>)" and \<beta>\<theta>: "\<beta> < \<theta>" for \<theta>
  proof -
    let ?M = "Seg(V,\<theta>)" and ?A = "Seg(V,\<beta>)"
    have o: "Ord(\<theta>)" using l by (rule Limit_is_Ord)
    note M = Seg_Limit [OF l]
    have AM: "?A \<in> ?M" "?A \<subseteq> ?M" using Seg_in_Seg [OF \<beta>\<theta>] Seg_mono [OF leI [OF \<beta>\<theta>]] by blast+
    have \<beta>M: "\<beta> \<in> ?M" using ord_Seg [OF o] ltD [OF \<beta>\<theta>] by blast
    have e\<theta>: "e \<in> list(\<theta>)" using e list_mono [OF le_imp_subset [OF leI [OF \<beta>\<theta>]]] by blast
    have eM: "e \<in> list(?M)" using e\<theta> by (rule list_Seg [OF o])
    have eA: "e \<in> list(?A)" using e by (rule list_Seg [OF \<beta>])
    let ?r = "incr_bv(incr_bv(rank_below_fm)`1)`1"
    let ?q = "incr_bv(incr_bv(bounded(p)`1)`2)`2"
    let ?f = "Exists(And(Forall(Iff(Member(0,1), ?r)), Exists(And(Equal(0,2), And(Member(0,1), ?q)))))"
    have b: "bounded(p)`1 \<in> formula" using bounded_type [OF p] by (rule apply_type) simp
    have r: "sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e))))) \<longleftrightarrow> t \<in> ?A" if "t \<in> ?M" "a \<in> ?M" "z \<in> ?M" for t a z
    proof -
      have "sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e))))) \<longleftrightarrow> sats(?M, incr_bv(rank_below_fm)`1, Cons(t,Cons(z,Cons(\<beta>,e))))"
        using sats_incr_bv_iff [of "incr_bv(rank_below_fm)`1" "Cons(z,Cons(\<beta>,e))" ?M a "[t]"] that \<beta>M eM by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, rank_below_fm, Cons(t,Cons(\<beta>,e)))"
        using sats_incr_bv_iff [of "rank_below_fm" "Cons(\<beta>,e)" ?M z "[t]"] that \<beta>M eM by simp
      also have "\<dots> \<longleftrightarrow> t \<in> ?A" using l \<beta>\<theta> that(1) eM by (rule Seg_defined)
      finally show ?thesis .
    qed
    have q: "sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(\<beta>,e))))) \<longleftrightarrow> y = x" if y: "y \<in> ?A" and z: "z \<in> ?M" for y z
    proof -
      have yM: "y \<in> ?M" using y AM(2) by blast
      have "sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(\<beta>,e))))) \<longleftrightarrow> sats(?M, incr_bv(bounded(p)`1)`2, Cons(y,Cons(?A,Cons(\<beta>,e))))"
        using sats_incr_bv_iff [of "incr_bv(bounded(p)`1)`2" "Cons(\<beta>,e)" ?M z "[y,?A]"] yM AM z \<beta>M eM b by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, bounded(p)`1, Cons(y,Cons(?A,e)))"
        using sats_incr_bv_iff [of "bounded(p)`1" "e" ?M \<beta> "[y,?A]"] yM AM z \<beta>M eM b by simp
      also have "\<dots> \<longleftrightarrow> sats(?A, p, Cons(y,e))"
        using sats_bounded [OF p AM eA, THEN bspec, of "[y]"] y by simp
      also have "\<dots> \<longleftrightarrow> y = x" using dx y by blast
      finally show ?thesis .
    qed
    have f: "?f \<in> formula" using b by simp
    have xA: "x \<in> ?A" by (rule x\<beta>)
    have xM: "x \<in> ?M" using xA AM(2) by blast
    have d: "sats(?M, ?f, Cons(z,Cons(\<beta>,e))) \<longleftrightarrow> z = x" if z: "z \<in> ?M" for z
    proof -
      have "sats(?M, ?f, Cons(z,Cons(\<beta>,e))) \<longleftrightarrow> (\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e)))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(\<beta>,e)))))))"
        using z \<beta>M eM by simp
      also have "\<dots> \<longleftrightarrow> z = x"
      proof
        assume "\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e)))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(\<beta>,e))))))"
        then obtain a where aM: "a \<in> ?M" and a: "\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e)))))"
          and za: "z \<in> a" and zq: "sats(?M, ?q, Cons(z,Cons(a,Cons(z,Cons(\<beta>,e)))))" by blast
        have sub: "a \<subseteq> ?M" using aM M(1) unfolding Transset_def by blast
        have "t \<in> a \<longleftrightarrow> t \<in> ?A" if "t \<in> ?M" for t using a [THEN bspec, OF that] r [OF that aM z] by blast
        then have "a = ?A" using sub AM(2) by blast
        then show "z = x" using za zq q [OF _ z] by blast
      next
        assume zx: "z = x"
        show "\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(\<beta>,e)))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(\<beta>,e))))))"
        proof (rule bexI [OF _ AM(1)], intro conjI ballI)
          show "t \<in> ?A \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(?A,Cons(z,Cons(\<beta>,e)))))" if "t \<in> ?M" for t
            using r [OF that AM(1) z] by blast
          show "\<exists>y\<in>?M. y = z \<and> y \<in> ?A \<and> sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(\<beta>,e)))))"
            by (rule bexI [OF _ z]) (use xA zx q [OF _ z, of z] in blast)
        qed
      qed
      finally show ?thesis .
    qed
    have "robustly_definable(?M, Cons(\<beta>,e) @ repeat(0,arity(?f)), x)"
      using M(2) xM _ f d by (rule robust_I) (use \<beta>M eM in simp)
    moreover have rep: "Cons(\<beta>,e) @ repeat(0,n) \<in> list(\<theta>)" if "n \<in> nat" for n
      using ltD [OF \<beta>\<theta>] e\<theta> repeat_type [OF ltD [OF Limit_has_0 [OF l]] that] by simp
    have "Cons(\<beta>,e) @ repeat(0,arity(?f)) \<in> list(\<theta>)" using arity_type [OF f] by (rule rep)
    ultimately show ?thesis by blast
  qed
  then show ?thesis using \<beta> by blast
qed

text \<open>Conversely, a set that is definable in some \<open>V\<^sub>\<theta>\<close> from ordinals is ordinal definable in \<open>V\<close>.\<close>

lemma OD_I:
  assumes "Ord(\<theta>)" "p \<in> formula" "e \<in> list(\<theta>)" "y \<in> Seg(V,\<theta>)" "\<And>z. z \<in> Seg(V,\<theta>) \<Longrightarrow> sats(Seg(V,\<theta>), p, Cons(z,e)) \<longleftrightarrow> z = y"
  shows "OD_in(V,y)"
  unfolding OD_in_def using assms by blast

lemma OD_robust_I:
  assumes "Limit(\<theta>)" "e \<in> list(\<theta>)" "robustly_definable(Seg(V,\<theta>),e,y)" shows "OD_in(V,y)"
proof -
  from assms(3) obtain p where "p \<in> formula" "y \<in> Seg(V,\<theta>)" and
      p: "\<forall>r\<in>list(Seg(V,\<theta>)). \<forall>z\<in>Seg(V,\<theta>). sats(Seg(V,\<theta>), p, Cons(z, e @ r)) \<longleftrightarrow> z = y"
    unfolding robustly_definable_def by blast
  then show ?thesis using assms(1,2) p [THEN bspec, OF list.Nil]
    by (intro OD_I [of \<theta> p e]) (simp_all add: Limit_is_Ord app_right_Nil list_Seg)
qed

lemma OD_V: "OD_in(V,y) \<Longrightarrow> V(y)" unfolding OD_in_def by (blast dest: Seg_V)

text \<open>The sets that are ordinal definable in \<open>V\<close> are closed under every operation that is defined by a formula.\<close>

lemma larger_limit: assumes "Ord(\<alpha>)" shows "Limit(\<alpha> ++ nat)" "\<alpha> < \<alpha> ++ nat"
  using oadd_LimitI [OF assms Limit_nat] oadd_lt_self [OF assms Limit_nonzero [OF Limit_nat, THEN Ord_0_lt [OF Ord_nat]]] by blast+

lemma bex_one: assumes "a \<in> M" "\<And>b. b \<in> M \<Longrightarrow> P(b) \<longleftrightarrow> b = a" shows "(\<exists>b\<in>M. P(b) \<and> Q(b)) \<longleftrightarrow> Q(a)"
  using assms by blast

lemma OD_definable:
  assumes x: "OD_in(V,x)" and y: "OD_in(V,y)" and R: "definable_from(x,y,R)" "V(R)"
  shows "OD_in(V,R)"
proof -
  from OD_robust [OF x] obtain \<alpha> where \<alpha>: "Ord(\<alpha>)"
    "\<forall>\<theta>. Limit(\<theta>) \<and> \<alpha> < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),e,x))" by blast
  from OD_robust [OF y] obtain \<beta> where \<beta>: "Ord(\<beta>)"
    "\<forall>\<theta>. Limit(\<theta>) \<and> \<beta> < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),e,y))" by blast
  let ?\<theta> = "(\<alpha> \<union> \<beta> \<union> succ(rank(R))) ++ nat"
  let ?M = "Seg(V,?\<theta>)"
  have o: "Ord(\<alpha> \<union> \<beta> \<union> succ(rank(R)))" using \<alpha>(1) \<beta>(1) by simp
  have l: "Limit(?\<theta>)" by (rule larger_limit(1) [OF o])
  have up: "\<xi> < ?\<theta>" if "\<xi> \<subseteq> \<alpha> \<union> \<beta> \<union> succ(rank(R))" "Ord(\<xi>)" for \<xi>
    using subset_imp_le [OF that(1) o that(2)] larger_limit(2) [OF o] by (rule lt_trans1)
  have le: "\<alpha> < ?\<theta>" "\<beta> < ?\<theta>" "rank(R) < ?\<theta>" 
    using up [OF _ \<alpha>(1)] up [OF _ \<beta>(1)] up [OF _ Ord_rank [of R]] by blast+
  note M = Seg_Limit [OF l]
  from \<alpha>(2) l le(1) obtain d where d: "d \<in> list(?\<theta>)" "robustly_definable(?M,d,x)" by blast
  from \<beta>(2) l le(2) obtain e where e: "e \<in> list(?\<theta>)" "robustly_definable(?M,e,y)" by blast
  have M1: "d \<in> list(?M)" "e \<in> list(?M)" using list_Seg [OF Limit_is_Ord [OF l]] d(1) e(1) by blast+
  let ?e = "d @ e"
  have eM: "?e \<in> list(?M)" and e\<theta>: "?e \<in> list(?\<theta>)" using M1 d(1) e(1) by simp_all
  from robust_append [OF d(2) M1(2)] obtain p where xM: "x \<in> ?M" and p: "p \<in> formula"
      "\<forall>r\<in>list(?M). \<forall>z\<in>?M. sats(?M, p, Cons(z, ?e @ r)) \<longleftrightarrow> z = x" unfolding robustly_definable_def by blast
  from robust_prepend [OF e(2) M1(1)] obtain q where yM: "y \<in> ?M" and q: "q \<in> formula"
      "\<forall>r\<in>list(?M). \<forall>z\<in>?M. sats(?M, q, Cons(z, ?e @ r)) \<longleftrightarrow> z = y" unfolding robustly_definable_def by blast
  have px: "sats(?M, p, Cons(z,?e)) \<longleftrightarrow> z = x" "sats(?M, q, Cons(z,?e)) \<longleftrightarrow> z = y" if "z \<in> ?M" for z
    using p(2) [THEN bspec, OF list.Nil] q(2) [THEN bspec, OF list.Nil] that eM by (simp_all add: app_right_Nil)
  from R(1) obtain f where f: "f \<in> formula" "\<forall>Y. Transset(Y) \<and> x \<in> Y \<and> y \<in> Y \<longrightarrow>
      (\<forall>z\<in>Y. \<forall>l\<in>list(Y). sats(Y, f, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R)" unfolding definable_from_def by blast
  have fR: "sats(?M, f, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R" if "z \<in> ?M" "l \<in> list(?M)" for z l
    using f(2) M(1) xM yM that by blast
  have RM: "R \<in> ?M"
    unfolding Seg_iff [OF Limit_is_Ord [OF l]] using R(2) ltD [OF le(3)] by blast
  let ?q = "incr_bv(q)`1" and ?p = "incr_bv(incr_bv(p)`1)`1"
  let ?g = "Exists(And(?q, Exists(And(?p, Forall(Iff(Member(0,3), f))))))"
  have g: "?g \<in> formula" using p(1) q(1) f(1) by simp
  have d: "sats(?M, ?g, Cons(w,?e)) \<longleftrightarrow> w = R" if w: "w \<in> ?M" for w
  proof -
    have 1: "sats(?M, ?q, Cons(b,Cons(w,?e))) \<longleftrightarrow> b = y" if "b \<in> ?M" for b
      using sats_incr_bv_iff [OF q(1), of "?e" ?M w "[b]"] px(2) [OF that] that w eM by simp
    have 2: "sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<longleftrightarrow> a = x" if "a \<in> ?M" "b \<in> ?M" for a b
    proof -
      have "sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<longleftrightarrow> sats(?M, incr_bv(p)`1, Cons(a,Cons(w,?e)))"
        using sats_incr_bv_iff [of "incr_bv(p)`1" "Cons(w,?e)" ?M b "[a]"] p(1) that w eM by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, p, Cons(a,?e))"
        using sats_incr_bv_iff [OF p(1), of "?e" ?M w "[a]"] that w eM by simp
      also have "\<dots> \<longleftrightarrow> a = x" using that(1) by (rule px(1))
      finally show ?thesis .
    qed
    have "sats(?M, ?g, Cons(w,?e)) \<longleftrightarrow> (\<exists>b\<in>?M. sats(?M, ?q, Cons(b,Cons(w,?e))) \<and> (\<exists>a\<in>?M. sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<and>
        (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(a,Cons(b,Cons(w,?e))))))))"
      using w eM by simp
    also have "\<dots> \<longleftrightarrow> (\<exists>a\<in>?M. sats(?M, ?p, Cons(a,Cons(y,Cons(w,?e)))) \<and>
        (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(a,Cons(y,Cons(w,?e)))))))"
      by (rule bex_one [OF yM 1])
    also have "\<dots> \<longleftrightarrow> (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(x,Cons(y,Cons(w,?e))))))"
      by (rule bex_one [OF xM 2 [OF _ yM]])
    also have "\<dots> \<longleftrightarrow> (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> z \<in> R)"
      using fR w eM by (intro ball_cong refl iff_cong iff_refl) simp_all
    also have "\<dots> \<longleftrightarrow> w = R"
      using M(1) w RM unfolding Transset_def by blast
    finally show ?thesis .
  qed
  from Limit_is_Ord [OF l] g e\<theta> RM d show ?thesis by (rule OD_I)
qed

text \<open>The levels of \<open>V\<close> are ordinal definable in \<open>V\<close>.\<close>

lemma OD_Seg: assumes \<beta>: "Ord(\<beta>)" shows "OD_in(V,Seg(V,\<beta>))"
proof -
  let ?\<theta> = "\<beta> ++ nat"
  let ?M = "Seg(V,?\<theta>)"
  have l: "Limit(?\<theta>)" and \<beta>\<theta>: "\<beta> < ?\<theta>" using larger_limit [OF \<beta>] by blast+
  note M = Seg_Limit [OF l]
  have \<beta>M: "\<beta> \<in> ?M" using ord_Seg [OF Limit_is_Ord [OF l]] ltD [OF \<beta>\<theta>] by blast
  let ?g = "Forall(Iff(Member(0,1), incr_bv(rank_below_fm)`1))"
  have g: "?g \<in> formula" by simp
  have AM: "Seg(V,\<beta>) \<in> ?M" using \<beta>\<theta> by (rule Seg_in_Seg)
  have e: "[\<beta>] \<in> list(?\<theta>)" using ltD [OF \<beta>\<theta>] by simp
  have d: "sats(?M, ?g, Cons(w,[\<beta>])) \<longleftrightarrow> w = Seg(V,\<beta>)" if w: "w \<in> ?M" for w
  proof -
    have 1: "sats(?M, incr_bv(rank_below_fm)`1, Cons(t,Cons(w,[\<beta>]))) \<longleftrightarrow> t \<in> Seg(V,\<beta>)" if "t \<in> ?M" for t
      using sats_incr_bv_iff [of rank_below_fm "[\<beta>]" ?M w "[t]"] Seg_defined [OF l \<beta>\<theta> that list.Nil] that w \<beta>M by simp
    have "sats(?M, ?g, Cons(w,[\<beta>])) \<longleftrightarrow> (\<forall>t\<in>?M. t \<in> w \<longleftrightarrow> sats(?M, incr_bv(rank_below_fm)`1, Cons(t,Cons(w,[\<beta>]))))"
      using w \<beta>M by simp
    also have "\<dots> \<longleftrightarrow> (\<forall>t\<in>?M. t \<in> w \<longleftrightarrow> t \<in> Seg(V,\<beta>))" using 1 by blast
    also have "\<dots> \<longleftrightarrow> w = Seg(V,\<beta>)" using M(1) w AM unfolding Transset_def by blast
    finally show ?thesis .
  qed
  from Limit_is_Ord [OF l] g e AM d show ?thesis by (rule OD_I)
qed

theorem OD_amenable: "amenable(V, OD_in(V))"
proof
  show "inner_model(V)" by (rule inner)
  show "V(x)" if "OD_in(V,x)" for x using that by (rule OD_V)
  show "Goedel_closed(OD_in(V))" unfolding Goedel_closed_def
  proof (intro allI impI, elim conjE)
    fix x y assume xy: "OD_in(V,x)" "OD_in(V,y)"
    note g = goedel [OF OD_V [OF xy(1)] OD_V [OF xy(2)]]
    show "OD_in(V,{x,y}) \<and> OD_in(V,x \<times> y) \<and> OD_in(V,eps_on(x,y)) \<and> OD_in(V,x - y) \<and> OD_in(V,x \<inter> y) \<and>
        OD_in(V,\<Union>(x)) \<and> OD_in(V,domain(x)) \<and> OD_in(V,converse(x)) \<and> OD_in(V,swap_last(x)) \<and> OD_in(V,rotate(x))"
      by (intro conjI; rule OD_definable [OF xy]; intro goedel_formulas g)
  qed
  show "\<exists>Y. OD_in(V,Y) \<and> A \<subseteq> Y" if A: "\<And>x. x \<in> A \<Longrightarrow> V(x)" for A
  proof (intro exI conjI)
    show "OD_in(V,Seg(V,rank(A)))" by (rule OD_Seg) simp
    show "A \<subseteq> Seg(V,rank(A))"
    proof
      fix x assume x: "x \<in> A"
      show "x \<in> Seg(V,rank(A))" unfolding Seg_iff [OF Ord_rank] using A [OF x] ltD [OF rank_lt [OF x]] by blast
    qed
  qed
qed

end

section \<open>Levels of a class\<close>

context amenable
begin

lemma Seg_rank: "x \<in> Seg(M,a) \<longleftrightarrow> M(x) \<and> rank(x) \<in> rank(a)"
proof -
  have "Seg(M,a) = Seg(M,rank(a))" unfolding Seg_def by (simp add: Vfrom_rank_eq)
  then show ?thesis using Seg_iff [of "rank(a)" x M] by simp
qed

lemma SEP_class: "SEP(K,N)"
  by (rule SEP_cong [OF SEP_const [of True]]) simp

lemma FN_Seg:
  assumes m: "SEP(K,M)" and MN: "\<And>x. M(x) \<Longrightarrow> N(x)" and a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. Seg(M,A(e)))"
proof (rule FN_set [of "\<lambda>x e. M(x) \<and> rank(x) \<in> rank(A(e))"])
  show "SEP(K, \<lambda>d. M(fst(d)) \<and> rank(fst(d)) \<in> rank(A(snd(d))))" by (intro closure SEP_app1 [OF m] FN_app1 [OF a])
  show "x \<in> Seg(M,A(e)) \<longleftrightarrow> N(x) \<and> M(x) \<and> rank(x) \<in> rank(A(e))" for x e unfolding Seg_rank using MN by blast
qed

lemma FN_Seg_N [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K, \<lambda>e. Seg(N,A(e)))"
  by (rule FN_Seg [OF SEP_class])

end

section \<open>The class HOD of \<open>V\<close>\<close>

definition HOD_in :: "[i \<Rightarrow> o, i] \<Rightarrow> o"
  where "HOD_in(V,x) \<equiv> \<forall>y\<in>eclose({x}). OD_in(V,y)"

context ground
begin

interpretation O: amenable V "OD_in(V)" by (rule OD_amenable)

lemma OD_Ord: assumes \<alpha>: "Ord(\<alpha>)" shows "OD_in(V,\<alpha>)"
proof (rule OD_I [of "succ(\<alpha>)" "Equal(0,1)" "[\<alpha>]"])
  show o: "Ord(succ(\<alpha>))" using \<alpha> by simp
  show a: "\<alpha> \<in> Seg(V,succ(\<alpha>))" using ord_Seg [OF o] by blast
  show "sats(Seg(V,succ(\<alpha>)), Equal(0,1), Cons(z,[\<alpha>])) \<longleftrightarrow> z = \<alpha>" if "z \<in> Seg(V,succ(\<alpha>))" for z using that a by simp
qed simp_all

text \<open>The class of all sets that are ordinal definable in \<open>V\<close> is itself definable in \<open>V\<close>.\<close>

lemma SEP_OD_in [closure]: "SEP(OD_in(V), OD_in(V))"
proof (rule O.SEP_cong)
  show "SEP(OD_in(V), \<lambda>y. \<exists>\<theta>. V(\<theta>) \<and> (Ord(\<theta>) \<and> (\<exists>p\<in>formula. \<exists>e\<in>list(\<theta>). y \<in> Seg(V,\<theta>) \<and>
      (\<forall>z\<in>Seg(V,\<theta>). (p \<in> formula \<and> sats(Seg(V,\<theta>), p, Cons(z,e))) \<longleftrightarrow> z = y))))"
    by (intro closure)
  show "(\<exists>\<theta>. V(\<theta>) \<and> (Ord(\<theta>) \<and> (\<exists>p\<in>formula. \<exists>e\<in>list(\<theta>). y \<in> Seg(V,\<theta>) \<and>
      (\<forall>z\<in>Seg(V,\<theta>). (p \<in> formula \<and> sats(Seg(V,\<theta>), p, Cons(z,e))) \<longleftrightarrow> z = y)))) \<longleftrightarrow> OD_in(V,y)" for y
  proof -
    have "(\<exists>\<theta>. V(\<theta>) \<and> (Ord(\<theta>) \<and> A(\<theta>))) \<longleftrightarrow> (\<exists>\<theta>. Ord(\<theta>) \<and> A(\<theta>))" for A using N_Ord by blast
    then show ?thesis unfolding OD_in_def by simp
  qed
qed

lemma HOD_OD: "HOD_in(V,x) \<Longrightarrow> OD_in(V,x)"
  unfolding HOD_in_def by (rule bspec [OF _ arg_in_eclose_sing])

lemma HOD_mem: assumes x: "HOD_in(V,x)" and y: "y \<in> x" shows "HOD_in(V,y)"
  unfolding HOD_in_def
proof
  fix z assume "z \<in> eclose({y})"
  then have "z \<in> eclose({x})" using arg_into_eclose_sing [OF y] by (rule mem_eclose_sing_trans)
  then show "OD_in(V,z)" using x unfolding HOD_in_def by blast
qed

lemma HOD_I: assumes x: "OD_in(V,x)" and m: "\<And>y. y \<in> x \<Longrightarrow> HOD_in(V,y)" shows "HOD_in(V,x)"
  unfolding HOD_in_def
proof
  fix z assume "z \<in> eclose({x})"
  then have "OD_in(V,z) \<and> (\<forall>y\<in>z. HOD_in(V,y))"
  proof (rule eclose_induct_down)
    fix y assume "y \<in> {x}" then show "OD_in(V,y) \<and> (\<forall>y\<in>y. HOD_in(V,y))" using x m by simp
  next
    fix y z assume "OD_in(V,y) \<and> (\<forall>y\<in>y. HOD_in(V,y))" "z \<in> y"
    then have "HOD_in(V,z)" by blast
    then show "OD_in(V,z) \<and> (\<forall>y\<in>z. HOD_in(V,y))" using HOD_OD HOD_mem by blast
  qed
  then show "OD_in(V,z)" ..
qed

lemma HOD_V: "HOD_in(V,x) \<Longrightarrow> V(x)"
  by (rule OD_V [OF HOD_OD])

lemma SEP_HOD_in [closure]: "SEP(OD_in(V), HOD_in(V))"
  unfolding HOD_in_def by (intro closure O.SEP_app1 [OF SEP_OD_in])

text \<open>HOD of \<open>V\<close> is an inner model.\<close>

theorem HOD_inner_model: "inner_model(HOD_in(V))"
proof -
  let ?H = "HOD_in(V)"
  have dbl: "?H({x,y})" if "?H(x)" "?H(y)" for x y
    using O.goedel_K(1) [OF HOD_OD [OF that(1)] HOD_OD [OF that(2)]] that by (blast intro: HOD_I)
  have "transitive_class(?H)" unfolding transitive_class_def using HOD_mem by blast
  moreover have "almost_universal(?H)" unfolding almost_universal_def
  proof (intro allI impI)
    fix S assume S: "\<forall>x\<in>S. ?H(x)"
    let ?Y = "Seg(?H,rank(S))"
    have "OD_in(V,?Y)" by (rule O.N_by, intro O.FN_Seg SEP_HOD_in HOD_V O.FN_const [OF OD_Ord] Ord_rank)
    then have "?H(?Y)" by (rule HOD_I) (simp add: Seg_def)
    moreover have "x \<in> ?Y" if x: "x \<in> S" for x
      unfolding Seg_iff [OF Ord_rank] using S x ltD [OF rank_lt [OF x]] by blast
    then have "S \<subseteq> ?Y" by blast
    ultimately show "\<exists>Y. ?H(Y) \<and> S \<subseteq> Y" by blast
  qed
  moreover have "Goedel_closed(?H)" unfolding Goedel_closed_def
  proof (intro allI impI, elim conjE)
    fix x y assume xy: "?H(x)" "?H(y)"
    note v = goedel_values [of ?H, OF HOD_mem dbl xy]
    note o = O.goedel_K [OF HOD_OD [OF xy(1)] HOD_OD [OF xy(2)]]
    show "?H({x,y}) \<and> ?H(x \<times> y) \<and> ?H(eps_on(x,y)) \<and> ?H(x - y) \<and> ?H(x \<inter> y) \<and>
        ?H(\<Union>(x)) \<and> ?H(domain(x)) \<and> ?H(converse(x)) \<and> ?H(swap_last(x)) \<and> ?H(rotate(x))"
      by (intro conjI dbl [OF xy] HOD_I [OF o(2) v(1)] HOD_I [OF o(3) v(2)] HOD_I [OF o(4) v(3)] HOD_I [OF o(5) v(4)]
        HOD_I [OF o(6) v(5)] HOD_I [OF o(7) v(6)] HOD_I [OF o(8) v(7)] HOD_I [OF o(9) v(8)] HOD_I [OF o(10) v(9)])
  qed
  ultimately show ?thesis unfolding inner_model_def by blast
qed

text \<open>A property that is definable in \<open>V\<close> from ordinals separates sets of HOD of \<open>V\<close> into sets of HOD of \<open>V\<close>.\<close>

lemma SEP_HOD: assumes p: "SEP(OD_in(V),P)" shows "SEP(HOD_in(V),P)"
  unfolding SEP_def
proof (intro allI impI)
  fix A assume A: "HOD_in(V,A)"
  show "HOD_in(V,{x\<in>A. P(x)})"
  proof (rule HOD_I)
    show "OD_in(V,{x\<in>A. P(x)})" using p HOD_OD [OF A] by (rule O.SEP_D)
    show "HOD_in(V,y)" if "y \<in> {x\<in>A. P(x)}" for y using that HOD_mem [OF A] by blast
  qed
qed

lemma FN_HOD: assumes f: "FNK(V,OD_in(V),F)" and h: "\<And>e. HOD_in(V,e) \<Longrightarrow> HOD_in(V,F(e))" shows "FN(HOD_in(V),F)"
proof -
  interpret H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)
  show ?thesis using h SEP_HOD [OF O.FN_SEP [OF f]] by (rule H.FN_I)
qed

end

end
