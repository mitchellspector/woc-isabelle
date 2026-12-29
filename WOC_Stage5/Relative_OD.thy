theory Relative_OD
  imports Stage5_Start
begin

section \<open>Ordinal definability with a designated parameter inside an inner model\<close>

text \<open>This is a parameterized adaptation of Opus's HOD_in_V.  The set
  parameter comes before the variable list of ordinal parameters.  Two
  designated sets can be supplied as one ordered pair.  The structures
  interpreting the formulas are rank segments of the inner model.\<close>

definition ROD :: "[i \<Rightarrow> o, i, i] \<Rightarrow> o"
  where "ROD(V,w,y) \<equiv> \<exists>\<theta>. Ord(\<theta>) \<and> (\<exists>p\<in>formula. \<exists>e\<in>list(\<theta>).
    w \<in> Seg(V,\<theta>) \<and> y \<in> Seg(V,\<theta>) \<and>
    (\<forall>z\<in>Seg(V,\<theta>). sats(Seg(V,\<theta>), p, Cons(z,Cons(w,e))) \<longleftrightarrow> z = y))"

text \<open>Insert further parameters immediately after the designated set.
  This allows two definitions with the same set parameter to use a common
  list of ordinals, with the set parameter occurring only once.\<close>

lemma robust_after_param:
  assumes h: "robustly_definable(M,Cons(w,e),x)" and a: "a \<in> M"
  shows "robustly_definable(M,Cons(w,Cons(a,e)),x)"
proof -
  from h obtain p where x: "x \<in> M" and l: "Cons(w,e) \<in> list(M)" and p: "p \<in> formula"
      "\<forall>r\<in>list(M). \<forall>z\<in>M. sats(M, p, Cons(z, Cons(w,e) @ r)) \<longleftrightarrow> z = x"
    unfolding robustly_definable_def by blast
  have w: "w \<in> M" and e: "e \<in> list(M)" using l by auto
  have "sats(M, incr_bv(p)`2, Cons(z, Cons(w,Cons(a,e)) @ r)) \<longleftrightarrow> z = x"
      if "r \<in> list(M)" "z \<in> M" for r z
    using sats_incr_bv_iff [OF p(1), of "e @ r" M a "[z,w]"] p(2) that a e w by simp
  then show ?thesis unfolding robustly_definable_def using x e a w p(1)
    by (intro conjI bexI [of _ "incr_bv(p)`2"] ballI) simp_all
qed

lemma robust_insert_param:
  assumes d: "robustly_definable(M,Cons(w,e),x)" and r: "r \<in> list(M)"
  shows "robustly_definable(M,Cons(w,r @ e),x)"
  using r by (induct set: list) (use d in \<open>simp_all add: robust_after_param\<close>)

context ground
begin

lemma ROD_I:
  assumes "Ord(\<theta>)" "p \<in> formula" "e \<in> list(\<theta>)"
    "w \<in> Seg(V,\<theta>)" "y \<in> Seg(V,\<theta>)"
    "\<And>z. z \<in> Seg(V,\<theta>) \<Longrightarrow> sats(Seg(V,\<theta>), p, Cons(z,Cons(w,e))) \<longleftrightarrow> z = y"
  shows "ROD(V,w,y)"
  unfolding ROD_def using assms by blast

lemma ROD_V: "ROD(V,w,y) \<Longrightarrow> V(y)" unfolding ROD_def by (blast dest: Seg_V)

lemma ROD_param: assumes w: "V(w)" shows "ROD(V,w,w)"
proof -
  let ?t = "succ(rank(w))"
  have t: "Ord(?t)" by simp
  have m: "w \<in> Seg(V,?t)" unfolding Seg_iff [OF t] using w by simp
  show ?thesis by (rule ROD_I [OF t _ list.Nil m m, of "Equal(0,1)"]) (simp_all add: m)
qed

text \<open>Ordinary ordinal definitions can ignore the extra parameter
  after moving to a sufficiently high level.\<close>

lemma OD_into_ROD:
  assumes w: "V(w)" and y: "OD_in(V,y)"
  shows "ROD(V,w,y)"
proof -
  from OD_robust [OF y] obtain \<alpha> where a: "Ord(\<alpha>)"
    "\<forall>\<theta>. Limit(\<theta>) \<and> \<alpha> < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),e,y))" by blast
  let ?t = "(\<alpha> \<union> rank(w)) ++ nat"
  have o: "Ord(\<alpha> \<union> rank(w))" using a(1) by simp
  have l: "Limit(?t)" using larger_limit [OF o] by blast
  have t: "Ord(?t)" using l by (rule Limit_is_Ord)
  have up: "\<xi> < ?t" if "\<xi> \<subseteq> \<alpha> \<union> rank(w)" "Ord(\<xi>)" for \<xi>
    using subset_imp_le [OF that(1) o that(2)] larger_limit(2) [OF o] by (rule lt_trans1)
  have aw: "\<alpha> < ?t" "rank(w) < ?t" using up [OF _ a(1)] up [OF _ Ord_rank [of w]] by blast+
  have m: "w \<in> Seg(V,?t)" unfolding Seg_iff [OF t] using w ltD [OF aw(2)] by blast
  from a(2) l aw(1) obtain e where e: "e \<in> list(?t)" "robustly_definable(Seg(V,?t),e,y)" by blast
  from robust_Cons [OF e(2) m] obtain p where p: "p \<in> formula" "y \<in> Seg(V,?t)"
      "\<forall>r\<in>list(Seg(V,?t)). \<forall>z\<in>Seg(V,?t). sats(Seg(V,?t), p, Cons(z, Cons(w,e) @ r)) \<longleftrightarrow> z = y"
    unfolding robustly_definable_def by blast
  show ?thesis using p(3) [THEN bspec, OF list.Nil] list_Seg [OF t e(1)]
    by (intro ROD_I [OF t p(1) e(1) m p(2)]) simp
qed

lemma ROD_Ord: assumes w: "V(w)" and a: "Ord(a)" shows "ROD(V,w,a)"
  by (rule OD_into_ROD [OF w OD_Ord [OF a]])

text \<open>Move a definition to a larger limit level.  With the candidate
  first, the new environment begins with the candidate, the parameter
  and the ordinal naming the old level.  Insert the old level ordinal
  after the parameter in the bounded formula.\<close>

lemma ROD_robust:
  assumes x: "ROD(V,w,x)"
  shows "\<exists>\<theta>\<^sub>0. Ord(\<theta>\<^sub>0) \<and> (\<forall>\<theta>. Limit(\<theta>) \<and> \<theta>\<^sub>0 < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),Cons(w,e),x)))"
proof -
  from x obtain \<beta> p e where \<beta>: "Ord(\<beta>)" and p: "p \<in> formula" and e: "e \<in> list(\<beta>)" and x\<beta>: "x \<in> Seg(V,\<beta>)"
    and wA: "w \<in> Seg(V,\<beta>)" and dx: "\<forall>z\<in>Seg(V,\<beta>). sats(Seg(V,\<beta>), p, Cons(z,Cons(w,e))) \<longleftrightarrow> z = x" unfolding ROD_def by blast
  have "\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),Cons(w,e),x)" if l: "Limit(\<theta>)" and \<beta>\<theta>: "\<beta> < \<theta>" for \<theta>
  proof -
    let ?M = "Seg(V,\<theta>)" and ?A = "Seg(V,\<beta>)"
    have o: "Ord(\<theta>)" using l by (rule Limit_is_Ord)
    note M = Seg_Limit [OF l]
    have AM: "?A \<in> ?M" "?A \<subseteq> ?M" using Seg_in_Seg [OF \<beta>\<theta>] Seg_mono [OF leI [OF \<beta>\<theta>]] by blast+
    have \<beta>M: "\<beta> \<in> ?M" using ord_Seg [OF o] ltD [OF \<beta>\<theta>] by blast
    have e\<theta>: "e \<in> list(\<theta>)" using e list_mono [OF le_imp_subset [OF leI [OF \<beta>\<theta>]]] by blast
    have eM: "e \<in> list(?M)" using e\<theta> by (rule list_Seg [OF o])
    have eA: "e \<in> list(?A)" using e by (rule list_Seg [OF \<beta>])
    have wM: "w \<in> ?M" using wA AM(2) by blast
    have weA: "Cons(w,e) \<in> list(?A)" using wA eA by simp
    let ?r = "incr_bv(incr_bv(incr_bv(rank_below_fm)`1)`1)`1"
    let ?q = "incr_bv(incr_bv(bounded(p)`1)`succ(2))`2"
    let ?f = "Exists(And(Forall(Iff(Member(0,1), ?r)), Exists(And(Equal(0,2), And(Member(0,1), ?q)))))"
    have b: "bounded(p)`1 \<in> formula" using bounded_type [OF p] by (rule apply_type) simp
    have r: "sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e)))))) \<longleftrightarrow> t \<in> ?A" if "t \<in> ?M" "a \<in> ?M" "z \<in> ?M" for t a z
    proof -
      have "sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e)))))) \<longleftrightarrow> sats(?M, incr_bv(incr_bv(rank_below_fm)`1)`1, Cons(t,Cons(z,Cons(w,Cons(\<beta>,e)))))"
        using sats_incr_bv_iff [of "incr_bv(incr_bv(rank_below_fm)`1)`1" "Cons(z,Cons(w,Cons(\<beta>,e)))" ?M a "[t]"] that \<beta>M eM wM by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, incr_bv(rank_below_fm)`1, Cons(t,Cons(w,Cons(\<beta>,e))))"
        using sats_incr_bv_iff [of "incr_bv(rank_below_fm)`1" "Cons(w,Cons(\<beta>,e))" ?M z "[t]"] that \<beta>M eM wM by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, rank_below_fm, Cons(t,Cons(\<beta>,e)))"
        using sats_incr_bv_iff [of "rank_below_fm" "Cons(\<beta>,e)" ?M w "[t]"] that \<beta>M eM wM by simp
      also have "\<dots> \<longleftrightarrow> t \<in> ?A" using l \<beta>\<theta> that(1) eM by (rule Seg_defined)
      finally show ?thesis .
    qed
    have q: "sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(w,Cons(\<beta>,e)))))) \<longleftrightarrow> y = x" if y: "y \<in> ?A" and z: "z \<in> ?M" for y z
    proof -
      have yM: "y \<in> ?M" using y AM(2) by blast
      have "sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(w,Cons(\<beta>,e)))))) \<longleftrightarrow> sats(?M, incr_bv(bounded(p)`1)`succ(2), Cons(y,Cons(?A,Cons(w,Cons(\<beta>,e)))))"
        using sats_incr_bv_iff [of "incr_bv(bounded(p)`1)`succ(2)" "Cons(w,Cons(\<beta>,e))" ?M z "[y,?A]"] yM AM z \<beta>M eM b wM by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, bounded(p)`1, Cons(y,Cons(?A,Cons(w,e))))"
        using sats_incr_bv_iff [of "bounded(p)`1" "e" ?M \<beta> "[y,?A,w]"] yM AM z \<beta>M eM b wM by simp
      also have "\<dots> \<longleftrightarrow> sats(?A, p, Cons(y,Cons(w,e)))"
        using sats_bounded [OF p AM weA, THEN bspec, of "[y]"] y by simp
      also have "\<dots> \<longleftrightarrow> y = x" using dx y by blast
      finally show ?thesis .
    qed
    have f: "?f \<in> formula" using b by simp
    have xA: "x \<in> ?A" by (rule x\<beta>)
    have xM: "x \<in> ?M" using xA AM(2) by blast
    have d: "sats(?M, ?f, Cons(z,Cons(w,Cons(\<beta>,e)))) \<longleftrightarrow> z = x" if z: "z \<in> ?M" for z
    proof -
      have "sats(?M, ?f, Cons(z,Cons(w,Cons(\<beta>,e)))) \<longleftrightarrow> (\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))))"
        using z \<beta>M eM wM by simp
      also have "\<dots> \<longleftrightarrow> z = x"
      proof
        assume "\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e)))))))"
        then obtain a where aM: "a \<in> ?M" and a: "\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))"
          and za: "z \<in> a" and zq: "sats(?M, ?q, Cons(z,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))" by blast
        have sub: "a \<subseteq> ?M" using aM M(1) unfolding Transset_def by blast
        have "t \<in> a \<longleftrightarrow> t \<in> ?A" if "t \<in> ?M" for t using a [THEN bspec, OF that] r [OF that aM z] by blast
        then have "a = ?A" using sub AM(2) by blast
        then show "z = x" using za zq q [OF _ z] by blast
      next
        assume zx: "z = x"
        show "\<exists>a\<in>?M. (\<forall>t\<in>?M. t \<in> a \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e))))))) \<and>
          (\<exists>y\<in>?M. y = z \<and> y \<in> a \<and> sats(?M, ?q, Cons(y,Cons(a,Cons(z,Cons(w,Cons(\<beta>,e)))))))"
        proof (rule bexI [OF _ AM(1)], intro conjI ballI)
          show "t \<in> ?A \<longleftrightarrow> sats(?M, ?r, Cons(t,Cons(?A,Cons(z,Cons(w,Cons(\<beta>,e))))))" if "t \<in> ?M" for t
            using r [OF that AM(1) z] by blast
          show "\<exists>y\<in>?M. y = z \<and> y \<in> ?A \<and> sats(?M, ?q, Cons(y,Cons(?A,Cons(z,Cons(w,Cons(\<beta>,e))))))"
            by (rule bexI [OF _ z]) (use xA zx q [OF _ z, of z] in blast)
        qed
      qed
      finally show ?thesis .
    qed
    have "robustly_definable(?M, Cons(w,Cons(\<beta>,e)) @ repeat(0,arity(?f)), x)"
      using M(2) xM _ f d by (rule robust_I) (use \<beta>M eM wM in simp)
    moreover have rep: "Cons(\<beta>,e) @ repeat(0,n) \<in> list(\<theta>)" if "n \<in> nat" for n
      using ltD [OF \<beta>\<theta>] e\<theta> repeat_type [OF ltD [OF Limit_has_0 [OF l]] that] by simp
    have "Cons(\<beta>,e) @ repeat(0,arity(?f)) \<in> list(\<theta>)" using arity_type [OF f] by (rule rep)
    ultimately show ?thesis by (intro bexI [of _ "Cons(\<beta>,e) @ repeat(0,arity(?f))"]) simp_all
  qed
  then show ?thesis using \<beta> by blast
qed

text \<open>Combine two definitions by aligning their parameter lists.
  As in the unparameterized case, definable_from supplies a formula
  for membership that works in all relevant transitive sets.\<close>

lemma ROD_definable:
  assumes x: "ROD(V,k,x)" and y: "ROD(V,k,y)" and R: "definable_from(x,y,R)" "V(R)"
  shows "ROD(V,k,R)"
proof -
  from ROD_robust [OF x] obtain \<alpha> where \<alpha>: "Ord(\<alpha>)"
    "\<forall>\<theta>. Limit(\<theta>) \<and> \<alpha> < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),Cons(k,e),x))" by blast
  from ROD_robust [OF y] obtain \<beta> where \<beta>: "Ord(\<beta>)"
    "\<forall>\<theta>. Limit(\<theta>) \<and> \<beta> < \<theta> \<longrightarrow> (\<exists>e\<in>list(\<theta>). robustly_definable(Seg(V,\<theta>),Cons(k,e),y))" by blast
  let ?\<theta> = "(\<alpha> \<union> \<beta> \<union> succ(rank(R))) ++ nat"
  let ?M = "Seg(V,?\<theta>)"
  have o: "Ord(\<alpha> \<union> \<beta> \<union> succ(rank(R)))" using \<alpha>(1) \<beta>(1) by simp
  have l: "Limit(?\<theta>)" by (rule larger_limit(1) [OF o])
  have up: "\<xi> < ?\<theta>" if "\<xi> \<subseteq> \<alpha> \<union> \<beta> \<union> succ(rank(R))" "Ord(\<xi>)" for \<xi>
    using subset_imp_le [OF that(1) o that(2)] larger_limit(2) [OF o] by (rule lt_trans1)
  have le: "\<alpha> < ?\<theta>" "\<beta> < ?\<theta>" "rank(R) < ?\<theta>"
    using up [OF _ \<alpha>(1)] up [OF _ \<beta>(1)] up [OF _ Ord_rank [of R]] by blast+
  note M = Seg_Limit [OF l]
  from \<alpha>(2) l le(1) obtain d where d: "d \<in> list(?\<theta>)" "robustly_definable(?M,Cons(k,d),x)" by blast
  from \<beta>(2) l le(2) obtain e where e: "e \<in> list(?\<theta>)" "robustly_definable(?M,Cons(k,e),y)" by blast
  have M1: "d \<in> list(?M)" "e \<in> list(?M)" using list_Seg [OF Limit_is_Ord [OF l]] d(1) e(1) by blast+
  have kM: "k \<in> ?M" using d(2) unfolding robustly_definable_def by auto
  let ?e = "Cons(k,d @ e)"
  have eM: "?e \<in> list(?M)" and e\<theta>: "d @ e \<in> list(?\<theta>)" using M1 d(1) e(1) kM by simp_all
  have dx: "robustly_definable(?M,?e,x)" using robust_append [OF d(2) M1(2)] by simp
  from dx obtain p where xM: "x \<in> ?M" and p: "p \<in> formula"
      "\<forall>r\<in>list(?M). \<forall>z\<in>?M. sats(?M, p, Cons(z, ?e @ r)) \<longleftrightarrow> z = x" unfolding robustly_definable_def by blast
  from robust_insert_param [OF e(2) M1(1)] obtain q where yM: "y \<in> ?M" and q: "q \<in> formula"
      "\<forall>r\<in>list(?M). \<forall>z\<in>?M. sats(?M, q, Cons(z, ?e @ r)) \<longleftrightarrow> z = y" unfolding robustly_definable_def by blast
  have px: "sats(?M, p, Cons(z,?e)) \<longleftrightarrow> z = x" "sats(?M, q, Cons(z,?e)) \<longleftrightarrow> z = y" if "z \<in> ?M" for z
    using p(2) [THEN bspec, OF list.Nil] q(2) [THEN bspec, OF list.Nil] that eM M1 kM by simp_all
  from R(1) obtain f where f: "f \<in> formula" "\<forall>Y. Transset(Y) \<and> x \<in> Y \<and> y \<in> Y \<longrightarrow>
      (\<forall>z\<in>Y. \<forall>l\<in>list(Y). sats(Y, f, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R)" unfolding definable_from_def by blast
  have fR: "sats(?M, f, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R" if "z \<in> ?M" "l \<in> list(?M)" for z l
    using f(2) M(1) xM yM that by blast
  have RM: "R \<in> ?M"
    unfolding Seg_iff [OF Limit_is_Ord [OF l]] using R(2) ltD [OF le(3)] by blast
  let ?q = "incr_bv(q)`1" and ?p = "incr_bv(incr_bv(p)`1)`1"
  let ?g = "Exists(And(?q, Exists(And(?p, Forall(Iff(Member(0,succ(2)), f))))))"
  have g: "?g \<in> formula" using p(1) q(1) f(1) by simp
  have d: "sats(?M, ?g, Cons(w,?e)) \<longleftrightarrow> w = R" if w: "w \<in> ?M" for w
  proof -
    have 1: "sats(?M, ?q, Cons(b,Cons(w,?e))) \<longleftrightarrow> b = y" if "b \<in> ?M" for b
      using sats_incr_bv_iff [OF q(1), of "?e" ?M w "[b]"] px(2) [OF that] that w eM kM M1 by simp
    have 2: "sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<longleftrightarrow> a = x" if "a \<in> ?M" "b \<in> ?M" for a b
    proof -
      have "sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<longleftrightarrow> sats(?M, incr_bv(p)`1, Cons(a,Cons(w,?e)))"
        using sats_incr_bv_iff [of "incr_bv(p)`1" "Cons(w,?e)" ?M b "[a]"] p(1) that w eM kM M1 by simp
      also have "\<dots> \<longleftrightarrow> sats(?M, p, Cons(a,?e))"
        using sats_incr_bv_iff [OF p(1), of "?e" ?M w "[a]"] that w eM kM M1 by simp
      also have "\<dots> \<longleftrightarrow> a = x" using that(1) by (rule px(1))
      finally show ?thesis .
    qed
    have "sats(?M, ?g, Cons(w,?e)) \<longleftrightarrow> (\<exists>b\<in>?M. sats(?M, ?q, Cons(b,Cons(w,?e))) \<and> (\<exists>a\<in>?M. sats(?M, ?p, Cons(a,Cons(b,Cons(w,?e)))) \<and>
        (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(a,Cons(b,Cons(w,?e))))))))"
      using w eM kM M1 by simp
    also have "\<dots> \<longleftrightarrow> (\<exists>a\<in>?M. sats(?M, ?p, Cons(a,Cons(y,Cons(w,?e)))) \<and>
        (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(a,Cons(y,Cons(w,?e)))))))"
      by (rule bex_one [OF yM 1])
    also have "\<dots> \<longleftrightarrow> (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> sats(?M, f, Cons(z,Cons(x,Cons(y,Cons(w,?e))))))"
      by (rule bex_one [OF xM 2 [OF _ yM]])
    also have "\<dots> \<longleftrightarrow> (\<forall>z\<in>?M. z \<in> w \<longleftrightarrow> z \<in> R)"
      using fR w eM kM M1 by (intro ball_cong refl iff_cong iff_refl) simp_all
    also have "\<dots> \<longleftrightarrow> w = R"
      using M(1) w RM unfolding Transset_def by blast
    finally show ?thesis .
  qed
  from Limit_is_Ord [OF l] g e\<theta> kM RM d show ?thesis by (rule ROD_I)
qed

theorem ROD_amenable: assumes w: "V(w)" shows "amenable(V, ROD(V,w))"
proof
  show "inner_model(V)" by (rule inner)
  show "V(x)" if "ROD(V,w,x)" for x using that by (rule ROD_V)
  show "Goedel_closed(ROD(V,w))" unfolding Goedel_closed_def
  proof (intro allI impI, elim conjE)
    fix x y assume xy: "ROD(V,w,x)" "ROD(V,w,y)"
    note g = goedel [OF ROD_V [OF xy(1)] ROD_V [OF xy(2)]]
    show "ROD(V,w,{x,y}) \<and> ROD(V,w,x \<times> y) \<and> ROD(V,w,eps_on(x,y)) \<and> ROD(V,w,x - y) \<and> ROD(V,w,x \<inter> y) \<and>
        ROD(V,w,\<Union>(x)) \<and> ROD(V,w,domain(x)) \<and> ROD(V,w,converse(x)) \<and> ROD(V,w,swap_last(x)) \<and> ROD(V,w,rotate(x))"
      by (intro conjI; rule ROD_definable [OF xy]; intro goedel_formulas g)
  qed
  show "\<exists>Y. ROD(V,w,Y) \<and> A \<subseteq> Y" if A: "\<And>x. x \<in> A \<Longrightarrow> V(x)" for A
  proof (intro exI conjI)
    show "ROD(V,w,Seg(V,rank(A)))" by (rule OD_into_ROD [OF w], rule OD_Seg) simp
    show "A \<subseteq> Seg(V,rank(A))"
    proof
      fix x assume x: "x \<in> A"
      show "x \<in> Seg(V,rank(A))" unfolding Seg_iff [OF Ord_rank] using A [OF x] ltD [OF rank_lt [OF x]] by blast
    qed
  qed
qed

end

end
