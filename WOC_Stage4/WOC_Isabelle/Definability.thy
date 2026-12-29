theory Definability
  imports "ZF-Constructible.Formula" "ZF-Constructible.Reflection" "ZF-Constructible.MetaExists"
begin

text \<open>
  A calculus for proving that relations and functions on V are definable without parameters.

  A formula of set theory is an element of the set \<open>formula\<close> of Isabelle's library, and
  \<open>sats(A,\<phi>,e)\<close> says that \<open>\<phi>\<close> holds in the structure \<open>(A,\<in>)\<close> when its free variables are
  interpreted by the finite list \<open>e\<close>. A class \<open>P\<close> of finite lists is called definable, written
  \<open>DEF[P]\<close>, if some formula \<open>\<phi>\<close> defines it in \<open>V_a\<close> for all \<open>a\<close> in some closed unbounded class of
  ordinals. This is what the reflection theorem gives for every class defined by a formula in V.
  A function \<open>F\<close> of lists is called definable, written \<open>FUN[F]\<close>, if the relation \<open>y = F(e)\<close> is.

  The rules below are applied automatically. Each takes apart one logical symbol or one operation on
  sets. The variables of a formula are the entries \<open>hd(e)\<close>, \<open>hd(tl(e))\<close>, \<open>hd(tl(tl(e)))\<close>, \<dots> of the list.
\<close>

section \<open>The reflection theorem for the levels of the cumulative hierarchy\<close>

interpretation V: reflection Vset "\<lambda>x. \<exists>a. Ord(a) \<and> x \<in> Vset(a)"
    "\<lambda>Cl P Q. Closed_Unbounded(Cl) \<and> (\<forall>a. Cl(a) \<longrightarrow> (\<forall>x\<in>Vset(a). P(x) \<longleftrightarrow> Q(a,x)))"
    "\<lambda>P y. \<mu> b. (\<exists>z. (\<exists>a. Ord(a) \<and> z \<in> Vset(a)) \<and> P(\<langle>y,z\<rangle>)) \<longrightarrow> (\<exists>z\<in>Vset(b). P(\<langle>y,z\<rangle>))"
    "\<lambda>P a. \<Union>y\<in>Vset(a). \<mu> b. (\<exists>z. (\<exists>a. Ord(a) \<and> z \<in> Vset(a)) \<and> P(\<langle>y,z\<rangle>)) \<longrightarrow> (\<exists>z\<in>Vset(b). P(\<langle>y,z\<rangle>))"
    "\<lambda>P a. Limit(a) \<and> normalize(\<lambda>a. \<Union>y\<in>Vset(a). \<mu> b. (\<exists>z. (\<exists>a. Ord(a) \<and> z \<in> Vset(a)) \<and> P(\<langle>y,z\<rangle>)) \<longrightarrow> (\<exists>z\<in>Vset(b). P(\<langle>y,z\<rangle>)), a) = a"
proof unfold_locales
  show "mono_le_subset(Vset)" unfolding mono_le_subset_def
    by (blast intro: Vfrom_mono [OF subset_refl, THEN subsetD] dest: le_imp_subset)
  show "cont_Ord(Vset)" unfolding cont_Ord_def
  proof (intro allI impI)
    fix l assume l: "Limit(l)"
    have o: "Ord(l)" using l by (rule Limit_is_Ord)
    show "Vset(l) = (\<Union>i<l. Vset(i))" unfolding Limit_Vfrom_eq [OF l] OUnion_def using o by auto
  qed
  show "\<langle>x,y\<rangle> \<in> Vset(a)" if "x \<in> Vset(a)" "y \<in> Vset(a)" "Limit(a)" for x y a using that by (rule Pair_in_VLimit)
qed

lemma in_some_Vset: "\<exists>a. Ord(a) \<and> x \<in> Vset(a)"
  by (rule exI [of _ "succ(rank(x))"]) (simp add: VsetI)

text \<open>For each class \<open>P\<close> there is a closed unbounded class of limit ordinals \<open>a\<close> such that \<open>V_a\<close> contains a
  witness whenever there is one.\<close>

lemma ex_club:
  "\<Or>Cl. (Closed_Unbounded(Cl) \<and> (\<forall>a. Cl(a) \<longrightarrow> Limit(a) \<and>
      (\<forall>x\<in>Vset(a). (\<exists>z. P(x,z)) \<longleftrightarrow> (\<exists>z\<in>Vset(a). P(x,z)))))"
  apply (rule meta_exI)
  apply (rule conjI)
   apply (rule V.Closed_Unbounded_ClEx [of Ord "\<lambda>p. P(fst(p),snd(p))" "\<lambda>a p. P(fst(p),snd(p))"])
   apply simp
  apply (intro allI impI conjI ballI)
   apply (erule conjunct1)
  subgoal for a x
    using V.ClEx_iff [of x a Ord "\<lambda>p. P(fst(p),snd(p))" "\<lambda>a p. P(fst(p),snd(p))"] in_some_Vset
    by (simp add: Limit_is_Ord)
  done

lemma list_in_VLimit:
  assumes e: "e \<in> list(Vset(a))" and l: "Limit(a)" shows "e \<in> Vset(a)"
  using e
proof (induct set: list)
  case Nil show ?case unfolding list.con_defs by (rule Inl_in_VLimit [OF zero_in_VLimit [OF l] l])
next
  case (Cons x e) then show ?case unfolding list.con_defs by (intro Inr_in_VLimit Pair_in_VLimit l)
qed

section \<open>Definable classes and definable functions\<close>

text \<open>A class \<open>P\<close> of lists is definable if some formula defines it in \<open>V_a\<close> for a closed unbounded class of \<open>a\<close>.\<close>

definition Definable :: "(i \<Rightarrow> o) \<Rightarrow> prop"  (\<open>(DEF[_])\<close>)
  where "DEF[P] \<equiv> (\<Or>Cl. \<Or>\<phi>. (\<phi> \<in> formula \<and> Closed_Unbounded(Cl) \<and>
      (\<forall>a. Cl(a) \<longrightarrow> (\<forall>e\<in>list(Vset(a)). P(e) \<longleftrightarrow> sats(Vset(a), \<phi>, e)))))"

lemma DEF_I:
  assumes "\<phi> \<in> formula" "Closed_Unbounded(Cl)"
    and "\<And>a e. Cl(a) \<Longrightarrow> e \<in> list(Vset(a)) \<Longrightarrow> P(e) \<longleftrightarrow> sats(Vset(a), \<phi>, e)"
  shows "DEF[P]"
  unfolding Definable_def
  apply (rule meta_exI [of _ Cl])
  apply (rule meta_exI [of _ \<phi>])
  using assms by blast

lemma DEF_E:
  assumes d: "DEF[P]"
    and r: "\<And>\<phi> Cl. \<lbrakk>\<phi> \<in> formula; Closed_Unbounded(Cl);
        \<And>a e. Cl(a) \<Longrightarrow> e \<in> list(Vset(a)) \<Longrightarrow> P(e) \<longleftrightarrow> sats(Vset(a), \<phi>, e)\<rbrakk> \<Longrightarrow> PROP R"
  shows "PROP R"
  using d unfolding Definable_def
  apply (rule meta_exE)
  apply (erule meta_exE)
  apply (rule r)
    apply (erule conjunct1)
   apply (erule conjunct2 [THEN conjunct1])
  apply (erule conjunct2 [THEN conjunct2, THEN spec, THEN mp, THEN bspec])
   apply assumption+
  done

lemma DEF_cong: "DEF[P] \<Longrightarrow> (\<And>e. P(e) \<longleftrightarrow> Q(e)) \<Longrightarrow> DEF[Q]"
  apply (erule DEF_E)
  subgoal premises h for \<phi> Cl using h(2,3) by (rule DEF_I) (use h(1,4) in blast)
  done

lemma DEF_not: "DEF[P] \<Longrightarrow> DEF[\<lambda>e. \<not>P(e)]"
  apply (erule DEF_E)
  subgoal premises h for \<phi> Cl using Neg_type [OF h(1)] h(2) by (rule DEF_I) (use h in simp)
  done

lemma DEF_conj: "DEF[P] \<Longrightarrow> DEF[Q] \<Longrightarrow> DEF[\<lambda>e. P(e) \<and> Q(e)]"
  apply (erule DEF_E, erule DEF_E)
  subgoal premises h for \<phi> Cl \<psi> Cl'
    using And_type [OF h(1,4)] Closed_Unbounded_Int [OF h(2,5)]
    by (rule DEF_I) (elim conjE, drule h(3), assumption, drule h(6), assumption, simp)
  done

lemma DEF_disj: "DEF[P] \<Longrightarrow> DEF[Q] \<Longrightarrow> DEF[\<lambda>e. P(e) \<or> Q(e)]"
  apply (erule DEF_E, erule DEF_E)
  subgoal premises h for \<phi> Cl \<psi> Cl'
    using Or_type [OF h(1,4)] Closed_Unbounded_Int [OF h(2,5)]
    by (rule DEF_I) (elim conjE, drule h(3), assumption, drule h(6), assumption, simp)
  done

lemma DEF_imp: "DEF[P] \<Longrightarrow> DEF[Q] \<Longrightarrow> DEF[\<lambda>e. P(e) \<longrightarrow> Q(e)]"
  by (rule DEF_cong [OF DEF_disj [OF DEF_not]]) blast+

lemma DEF_iff: "DEF[P] \<Longrightarrow> DEF[Q] \<Longrightarrow> DEF[\<lambda>e. P(e) \<longleftrightarrow> Q(e)]"
  by (rule DEF_cong [OF DEF_conj [OF DEF_imp DEF_imp]]) blast+

text \<open>The quantifier step uses the reflection theorem. The list \<open>e\<close> is an element of \<open>V_a\<close>.\<close>

lemma DEF_ex: "DEF[\<lambda>e. P(hd(e), tl(e))] \<Longrightarrow> DEF[\<lambda>e. \<exists>x. P(x,e)]"
  apply (erule DEF_E)
  apply (rule meta_exE [OF ex_club [of "\<lambda>e x. P(x,e)"]])
  subgoal premises h for \<phi> Cl Cl'
  proof (rule DEF_I)
    show "Exists(\<phi>) \<in> formula" using h(1) by simp
    show "Closed_Unbounded(\<lambda>a. Cl(a) \<and> Cl'(a))" using h(2,4) by (blast intro: Closed_Unbounded_Int)
    fix a e assume a: "Cl(a) \<and> Cl'(a)" and e: "e \<in> list(Vset(a))"
    from a h(4) have l: "Limit(a)" and r: "\<forall>e\<in>Vset(a). (\<exists>x. P(x,e)) \<longleftrightarrow> (\<exists>x\<in>Vset(a). P(x,e))" by blast+
    have 1: "(\<exists>x. P(x,e)) \<longleftrightarrow> (\<exists>x\<in>Vset(a). P(x,e))" using r list_in_VLimit [OF e l] by blast
    have 2: "(\<exists>x\<in>Vset(a). P(x,e)) \<longleftrightarrow> (\<exists>x\<in>Vset(a). sats(Vset(a), \<phi>, Cons(x,e)))"
    proof (rule bex_cong [OF refl])
      fix x assume "x \<in> Vset(a)"
      then have "Cons(x,e) \<in> list(Vset(a))" using e by simp
      from h(3) [OF conjunct1 [OF a] this] show "P(x,e) \<longleftrightarrow> sats(Vset(a), \<phi>, Cons(x,e))" by simp
    qed
    show "(\<exists>x. P(x,e)) \<longleftrightarrow> sats(Vset(a), Exists(\<phi>), e)" using iff_trans [OF 1 2] e by simp
  qed
  done

lemma DEF_all: assumes "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "DEF[\<lambda>e. \<forall>x. P(x,e)]"
  using DEF_not [OF DEF_ex [of "\<lambda>x e. \<not>P(x,e)", OF DEF_not [OF assms]]] by (rule DEF_cong) blast

text \<open>Adding an unused variable.\<close>

lemma sats_incr_bv_short:
  assumes "p \<in> formula"
  shows "\<forall>bvs\<in>list(A). \<forall>k\<in>nat. length(bvs) \<le> k \<longrightarrow> (sats(A, incr_bv(p)`k, bvs) \<longleftrightarrow> sats(A, p, bvs))"
  using assms
proof (induct set: formula)
  have n: "nth(incr_var(x,k), bvs) = nth(x, bvs)"
    if "x \<in> nat" "bvs \<in> list(A)" "k \<in> nat" "length(bvs) \<le> k" for x bvs k
  proof (cases "x < k")
    case True then show ?thesis by (simp add: incr_var_lt)
  next
    case False
    then have "k \<le> x" using that by (simp add: not_lt_iff_le nat_into_Ord)
    then have "length(bvs) \<le> x" and "length(bvs) \<le> succ(x)" using that by (blast intro: le_trans leI)+
    with \<open>k \<le> x\<close> that show ?thesis by (simp add: incr_var_le nth_eq_0)
  qed
  { case (Member x y) then show ?case by (simp add: n) next
    case (Equal x y) then show ?case by (simp add: n) next
    case (Nand p q) then show ?case by simp next
    case (Forall p) then show ?case by simp }
qed

text \<open>Lists with too few entries need separate treatment, because \<open>hd(Nil) = 0\<close> and \<open>tl(Nil) = Nil\<close>.\<close>

lemma list_0: "e \<in> list(A) \<Longrightarrow> e = Nil \<or> (\<exists>x\<in>A. \<exists>r\<in>list(A). e = Cons(x,r))"
  by (erule list.cases) blast+

lemma DEF_weaken: "DEF[P] \<Longrightarrow> DEF[\<lambda>e. P(tl(e))]"
  apply (erule DEF_E)
  subgoal premises h for \<phi> Cl
  proof (rule DEF_I)
    show "incr_bv(\<phi>)`0 \<in> formula" using h(1) by simp
    show "Closed_Unbounded(Cl)" by (rule h(2))
    fix a e assume a: "Cl(a)" and e: "e \<in> list(Vset(a))"
    from list_0 [OF e] consider "e = Nil" | x r where "x \<in> Vset(a)" "r \<in> list(Vset(a))" "e = Cons(x,r)" by blast
    then show "P(tl(e)) \<longleftrightarrow> sats(Vset(a), incr_bv(\<phi>)`0, e)"
    proof cases
      case 1 then show ?thesis using h(3) [OF a, of Nil] sats_incr_bv_short [OF h(1), of "Vset(a)"] by simp
    next
      case 2 then show ?thesis using h(3) [OF a, of r] sats_incr_bv_iff [OF h(1), of r "Vset(a)" x Nil] by simp
    qed
  qed
  done

lemma DEF_unweaken: "DEF[\<lambda>e. P(tl(e))] \<Longrightarrow> DEF[P]"
  by (drule DEF_ex [of "\<lambda>x e. P(e)"], erule DEF_cong) blast

lemma list_5:
  assumes e: "e \<in> list(A)"
  shows "e = [] \<or> (\<exists>a\<in>A. e = [a]) \<or> (\<exists>a\<in>A. \<exists>b\<in>A. e = [a,b]) \<or> (\<exists>a\<in>A. \<exists>b\<in>A. \<exists>c\<in>A. e = [a,b,c]) \<or>
    (\<exists>a\<in>A. \<exists>b\<in>A. \<exists>c\<in>A. \<exists>d\<in>A. e = [a,b,c,d]) \<or>
    (\<exists>a\<in>A. \<exists>b\<in>A. \<exists>c\<in>A. \<exists>d\<in>A. \<exists>x\<in>A. \<exists>r\<in>list(A). e = Cons(a,Cons(b,Cons(c,Cons(d,Cons(x,r))))))"
proof -
  from list_0 [OF e] show ?thesis
  proof (elim disjE bexE)
    assume "e = []" then show ?thesis by blast
  next
    fix a r1 assume a: "a \<in> A" "r1 \<in> list(A)" "e = Cons(a,r1)"
    from list_0 [OF a(2)] show ?thesis
    proof (elim disjE bexE)
      assume "r1 = []" with a show ?thesis by blast
    next
      fix b r2 assume b: "b \<in> A" "r2 \<in> list(A)" "r1 = Cons(b,r2)"
      from list_0 [OF b(2)] show ?thesis
      proof (elim disjE bexE)
        assume "r2 = []" with a b show ?thesis by blast
      next
        fix c r3 assume c: "c \<in> A" "r3 \<in> list(A)" "r2 = Cons(c,r3)"
        from list_0 [OF c(2)] show ?thesis
        proof (elim disjE bexE)
          assume "r3 = []" with a b c show ?thesis by blast
        next
          fix d r4 assume d: "d \<in> A" "r4 \<in> list(A)" "r3 = Cons(d,r4)"
          from list_0 [OF d(2)] show ?thesis
          proof (elim disjE bexE)
            assume "r4 = []" with a b c d show ?thesis by blast
          next
            fix x r assume x: "x \<in> A" "r \<in> list(A)" "r4 = Cons(x,r)"
            have "e = Cons(a,Cons(b,Cons(c,Cons(d,Cons(x,r)))))" using a(3) b(3) c(3) d(3) x(3) by simp
            then show ?thesis using a(1) b(1) c(1) d(1) x(1,2) by blast
          qed
        qed
      qed
    qed
  qed
qed

abbreviation (input) four :: i where "four \<equiv> succ(succ(succ(succ(0))))"

lemma DEF_weaken4:
  "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))] \<Longrightarrow>
   DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(tl(e))))))]"
  apply (erule DEF_E)
  subgoal premises h for \<phi> Cl
  proof (rule DEF_I)
    show "incr_bv(\<phi>)`four \<in> formula" using h(1) by simp
    show "Closed_Unbounded(Cl)" by (rule h(2))
    fix a e assume a: "Cl(a)" and e: "e \<in> list(Vset(a))"
    let ?A = "Vset(a)"
    note s = sats_incr_bv_short [OF h(1), of ?A, THEN bspec, THEN bspec, THEN mp]
    from list_5 [OF e]
    show "P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(tl(e)))))) \<longleftrightarrow>
        sats(?A, incr_bv(\<phi>)`four, e)"
    proof (elim disjE bexE)
      assume "e = []" then show ?thesis using h(3) [OF a, of "[]"] s [of "[]" four] by simp
    next
      fix x assume "x \<in> ?A" "e = [x]"
      then show ?thesis using h(3) [OF a, of "[x]"] s [of "[x]" four] by simp
    next
      fix x y assume "x \<in> ?A" "y \<in> ?A" "e = [x,y]"
      then show ?thesis using h(3) [OF a, of "[x,y]"] s [of "[x,y]" four] by simp
    next
      fix x y z assume "x \<in> ?A" "y \<in> ?A" "z \<in> ?A" "e = [x,y,z]"
      then show ?thesis using h(3) [OF a, of "[x,y,z]"] s [of "[x,y,z]" four] by simp
    next
      fix x y z w assume "x \<in> ?A" "y \<in> ?A" "z \<in> ?A" "w \<in> ?A" "e = [x,y,z,w]"
      then show ?thesis using h(3) [OF a, of "[x,y,z,w]"] s [of "[x,y,z,w]" four] by simp
    next
      fix x y z w v r
      assume "x \<in> ?A" "y \<in> ?A" "z \<in> ?A" "w \<in> ?A" "v \<in> ?A" "r \<in> list(?A)"
        "e = Cons(x,Cons(y,Cons(z,Cons(w,Cons(v,r)))))"
      then show ?thesis
        using h(3) [OF a, of "Cons(x,Cons(y,Cons(z,Cons(w,r))))"]
          sats_incr_bv_iff [OF h(1), of r ?A v "[x,y,z,w]"] by simp
    qed
  qed
  done

text \<open>\<open>S\<close> is a shift if replacing the rest of the list, after up to four entries, by its image under
  \<open>S\<close> preserves definability. The shifts that occur are \<open>tl(tl(\<dots>))\<close>.\<close>

definition Shift :: "(i \<Rightarrow> i) \<Rightarrow> prop"  (\<open>(SHIFT[_])\<close>)
  where "SHIFT[S] \<equiv> (\<And>Q.
    DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))] \<Longrightarrow>
    DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), S(tl(tl(tl(tl(e))))))])"

lemma DEF_shift4:
  "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))] \<Longrightarrow> SHIFT[S] \<Longrightarrow>
   DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), S(tl(tl(tl(tl(e))))))]"
  unfolding Shift_def by (drule meta_spec [of _ P], drule meta_mp)

lemma SHIFT_id: "SHIFT[\<lambda>e. e]"
  unfolding Shift_def .

lemma SHIFT_tl: assumes s: "SHIFT[S]" shows "SHIFT[\<lambda>e. tl(S(e))]"
  unfolding Shift_def
proof -
  fix Q assume "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))]"
  then have "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(tl(e))))))]"
    by (rule DEF_weaken4)
  then show "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(S(tl(tl(tl(tl(e)))))))]"
    by (rule DEF_shift4 [of "\<lambda>x y z w e. Q(x,y,z,w,tl(e))", OF _ s])
qed

lemma SHIFT_comp: assumes s: "SHIFT[S]" shows "SHIFT[\<lambda>e. S(tl(e))]"
  unfolding Shift_def
proof -
  fix Q assume "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))]"
  then have "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), S(tl(tl(tl(tl(e))))))]"
    by (rule DEF_shift4 [OF _ s])
  then show "DEF[\<lambda>e. Q(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), S(tl(tl(tl(tl(tl(e)))))))]"
    by (rule DEF_weaken4 [of "\<lambda>x y z w e. Q(x,y,z,w,S(e))"])
qed

lemma DEF_shift3:
  assumes p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), tl(tl(tl(e))))]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), S(tl(tl(tl(e)))))]"
  by (rule DEF_unweaken [OF DEF_shift4 [of "\<lambda>w x y z e. P(x,y,z,e)", OF DEF_weaken [OF p] s]])

lemma DEF_shift2:
  assumes p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), tl(tl(e)))]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(hd(e), hd(tl(e)), S(tl(tl(e))))]"
  by (rule DEF_unweaken [OF DEF_shift3 [of "\<lambda>x y z e. P(y,z,e)", OF DEF_weaken [OF p] s]])

lemma DEF_shift1:
  assumes p: "DEF[\<lambda>e. P(hd(e), tl(e))]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(hd(e), S(tl(e)))]"
  by (rule DEF_unweaken [OF DEF_shift2 [of "\<lambda>y z e. P(z,e)", OF DEF_weaken [OF p] s]])

lemma DEF_app0:
  assumes p: "DEF[\<lambda>e. P(e)]" and s: "SHIFT[S]" shows "DEF[\<lambda>e. P(S(e))]"
  by (rule DEF_unweaken [OF DEF_shift1 [of "\<lambda>z e. P(e)", OF DEF_weaken [OF p] s]])

section \<open>Definable functions\<close>

text \<open>A function \<open>F\<close> of lists is definable if the relation \<open>y = F(e)\<close> is.\<close>

definition Definable_fn :: "(i \<Rightarrow> i) \<Rightarrow> prop"  (\<open>(FUN[_])\<close>)
  where "FUN[F] \<equiv> DEF[\<lambda>e. hd(e) = F(tl(e))]"

lemma FUN_I: "DEF[\<lambda>e. hd(e) = F(tl(e))] \<Longrightarrow> FUN[F]"
  unfolding Definable_fn_def .

lemma FUN_D: "FUN[F] \<Longrightarrow> DEF[\<lambda>e. hd(e) = F(tl(e))]"
  unfolding Definable_fn_def .

lemma nth_01: "e \<in> list(A) \<Longrightarrow> nth(0,e) = hd(e) \<and> nth(1,e) = hd(tl(e))"
  by (erule list.cases, simp, erule list.cases, simp_all)

lemma FUN_hd: "FUN[\<lambda>e. hd(e)]"
  by (rule FUN_I, rule DEF_I [of "Equal(0,1)" Ord]) (simp_all add: nth_01 del: nth_0)

lemma DEF_mem_10: "DEF[\<lambda>e. hd(tl(e)) \<in> hd(e)]"
  by (rule DEF_I [of "Member(1,0)" Ord]) (simp_all add: nth_01 del: nth_0)

lemma FUN_app0: assumes a: "FUN[\<lambda>e. A(e)]" and s: "SHIFT[S]" shows "FUN[\<lambda>e. A(S(e))]"
  by (rule FUN_I, rule DEF_shift1 [of "\<lambda>y e. y = A(e)", OF FUN_D [OF a] s])

lemmas FUN_weaken = FUN_app0 [OF _ SHIFT_tl [OF SHIFT_id]]

lemma DEF_subst: assumes "DEF[\<lambda>e. P(hd(e), tl(e))]" "FUN[F]" shows "DEF[\<lambda>e. P(F(e), e)]"
  using DEF_ex [of "\<lambda>x e. x = F(e) \<and> P(x,e)", OF DEF_conj [OF FUN_D [OF assms(2)] assms(1)]]
  by (rule DEF_cong) blast

text \<open>Substituting definable functions for up to four variables, and shifting the rest\<close>

lemma DEF_app1:
  assumes p: "DEF[\<lambda>e. P(hd(e), tl(e))]" and x: "FUN[Xa]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(Xa(e), S(e))]"
  by (rule DEF_subst [of "\<lambda>x e. P(x, S(e))", OF DEF_shift1 [OF p s] x])

lemma DEF_app2:
  assumes p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), tl(tl(e)))]" and x: "FUN[Xa]" "FUN[Xb]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(Xa(e), Xb(e), S(e))]"
  by (rule DEF_subst [of "\<lambda>y e. P(Xa(e), y, S(e))",
      OF DEF_subst [of "\<lambda>x e. P(x, hd(e), S(tl(e)))", OF DEF_shift2 [OF p s] FUN_weaken [OF x(1)]] x(2)])

lemma DEF_app3:
  assumes p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), tl(tl(tl(e))))]"
    and x: "FUN[Xa]" "FUN[Xb]" "FUN[Xc]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(Xa(e), Xb(e), Xc(e), S(e))]"
proof -
  have "DEF[\<lambda>e. P(Xa(tl(tl(e))), hd(e), hd(tl(e)), S(tl(tl(e))))]"
    by (rule DEF_subst [of "\<lambda>x e. P(x, hd(e), hd(tl(e)), S(tl(tl(e))))", OF DEF_shift3 [OF p s] FUN_weaken [OF FUN_weaken [OF x(1)]]])
  then have "DEF[\<lambda>e. P(Xa(tl(e)), Xb(tl(e)), hd(e), S(tl(e)))]"
    by (rule DEF_subst [of "\<lambda>y e. P(Xa(tl(e)), y, hd(e), S(tl(e)))", OF _ FUN_weaken [OF x(2)]])
  then show "DEF[\<lambda>e. P(Xa(e), Xb(e), Xc(e), S(e))]"
    by (rule DEF_subst [of "\<lambda>z e. P(Xa(e), Xb(e), z, S(e))", OF _ x(3)])
qed

lemma DEF_app4:
  assumes p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))), tl(tl(tl(tl(e)))))]"
    and x: "FUN[Xa]" "FUN[Xb]" "FUN[Xc]" "FUN[Xd]" and s: "SHIFT[S]"
  shows "DEF[\<lambda>e. P(Xa(e), Xb(e), Xc(e), Xd(e), S(e))]"
proof -
  have "DEF[\<lambda>e. P(Xa(tl(tl(tl(e)))), hd(e), hd(tl(e)), hd(tl(tl(e))), S(tl(tl(tl(e)))))]"
    by (rule DEF_subst [of "\<lambda>x e. P(x, hd(e), hd(tl(e)), hd(tl(tl(e))), S(tl(tl(tl(e)))))",
        OF DEF_shift4 [OF p s] FUN_weaken [OF FUN_weaken [OF FUN_weaken [OF x(1)]]]])
  then have "DEF[\<lambda>e. P(Xa(tl(tl(e))), Xb(tl(tl(e))), hd(e), hd(tl(e)), S(tl(tl(e))))]"
    by (rule DEF_subst [of "\<lambda>y e. P(Xa(tl(tl(e))), y, hd(e), hd(tl(e)), S(tl(tl(e))))",
        OF _ FUN_weaken [OF FUN_weaken [OF x(2)]]])
  then have "DEF[\<lambda>e. P(Xa(tl(e)), Xb(tl(e)), Xc(tl(e)), hd(e), S(tl(e)))]"
    by (rule DEF_subst [of "\<lambda>z e. P(Xa(tl(e)), Xb(tl(e)), z, hd(e), S(tl(e)))", OF _ FUN_weaken [OF x(3)]])
  then show "DEF[\<lambda>e. P(Xa(e), Xb(e), Xc(e), Xd(e), S(e))]"
    by (rule DEF_subst [of "\<lambda>w e. P(Xa(e), Xb(e), Xc(e), w, S(e))", OF _ x(4)])
qed

lemma FUN_app1:
  assumes b: "FUN[\<lambda>e. B(hd(e), tl(e))]" and x: "FUN[Xa]" and s: "SHIFT[S]"
  shows "FUN[\<lambda>e. B(Xa(e), S(e))]"
  by (rule FUN_I, rule DEF_app2 [of "\<lambda>y x e. y = B(x,e)", OF FUN_D [OF b] FUN_hd FUN_weaken [OF x] SHIFT_comp [OF s]])

lemma FUN_app2:
  assumes b: "FUN[\<lambda>e. B(hd(e), hd(tl(e)), tl(tl(e)))]" and x: "FUN[Xa]" "FUN[Xb]" and s: "SHIFT[S]"
  shows "FUN[\<lambda>e. B(Xa(e), Xb(e), S(e))]"
  by (rule FUN_I, rule DEF_app3 [of "\<lambda>y x1 x2 e. y = B(x1,x2,e)",
      OF FUN_D [OF b] FUN_hd FUN_weaken [OF x(1)] FUN_weaken [OF x(2)] SHIFT_comp [OF s]])

lemma FUN_app3:
  assumes b: "FUN[\<lambda>e. B(hd(e), hd(tl(e)), hd(tl(tl(e))), tl(tl(tl(e))))]"
    and x: "FUN[Xa]" "FUN[Xb]" "FUN[Xc]" and s: "SHIFT[S]"
  shows "FUN[\<lambda>e. B(Xa(e), Xb(e), Xc(e), S(e))]"
  by (rule FUN_I, rule DEF_app4 [of "\<lambda>y x1 x2 x3 e. y = B(x1,x2,x3,e)",
      OF FUN_D [OF b] FUN_hd FUN_weaken [OF x(1)] FUN_weaken [OF x(2)] FUN_weaken [OF x(3)] SHIFT_comp [OF s]])

text \<open>It is enough to treat an operation when its arguments are variables.\<close>

lemmas DEF_comp1 = DEF_app1 [of "\<lambda>x e. c(x)" for c, OF _ _ SHIFT_id]
lemmas DEF_comp2 = DEF_app2 [of "\<lambda>x y e. c(x,y)" for c, OF _ _ _ SHIFT_id]
lemmas DEF_comp3 = DEF_app3 [of "\<lambda>x y z e. c(x,y,z)" for c, OF _ _ _ _ SHIFT_id]
lemmas DEF_comp4 = DEF_app4 [of "\<lambda>x y z w e. c(x,y,z,w)" for c, OF _ _ _ _ _ SHIFT_id]
lemmas FUN_comp1 = FUN_app1 [of "\<lambda>x e. c(x)" for c, OF _ _ SHIFT_id]
lemmas FUN_comp2 = FUN_app2 [of "\<lambda>x y e. c(x,y)" for c, OF _ _ _ SHIFT_id]
lemmas FUN_comp3 = FUN_app3 [of "\<lambda>x y z e. c(x,y,z)" for c, OF _ _ _ _ SHIFT_id]

lemma FUN_comp4:
  assumes c: "FUN[\<lambda>e. c(hd(e), hd(tl(e)), hd(tl(tl(e))), hd(tl(tl(tl(e)))))]"
    and x: "FUN[Xa]" "FUN[Xb]" "FUN[Xc]" "FUN[Xd]"
  shows "FUN[\<lambda>e. c(Xa(e), Xb(e), Xc(e), Xd(e))]"
proof -
  have "FUN[\<lambda>e. c(Xa(tl(e)), Xb(tl(e)), Xc(tl(e)), hd(e))]"
    by (rule FUN_app3 [of "\<lambda>x y z e. c(x,y,z,hd(e))", OF c FUN_weaken [OF x(1)] FUN_weaken [OF x(2)] FUN_weaken [OF x(3)] SHIFT_id])
  then show "FUN[\<lambda>e. c(Xa(e), Xb(e), Xc(e), Xd(e))]"
    by (rule FUN_app1 [of "\<lambda>w e. c(Xa(e), Xb(e), Xc(e), w)", OF _ x(4) SHIFT_id])
qed

end
