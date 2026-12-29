theory Inner_Model_Recursion
  imports Inner_Model_Operations
begin

text \<open>
  Definitions by recursion give the same result in every inner model as in V, provided that the step function
  does. The function defined by the recursion is put together, inside \<open>N\<close>, from approximations.
\<close>

context amenable
begin

section \<open>The recursion theorem\<close>

text \<open>\<open>pr(x,e)\<close> is the set of predecessors of \<open>x\<close> in the recursion with parameter \<open>e\<close>, and \<open>ind\<close> is the
  corresponding induction principle.\<close>

lemma recursion:
  fixes G :: "[i,i] \<Rightarrow> i" and H :: "[i,i,i] \<Rightarrow> i" and pr :: "[i,i] \<Rightarrow> i"
  assumes H: "FNK(N,K, \<lambda>d. H(fst(d), fst(snd(d)), snd(snd(d))))"
    and pr: "FNK(N,K, \<lambda>d. pr(fst(d), snd(d)))"
    and ind: "\<And>e P a. N(e) \<Longrightarrow> (\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> pr(x,e) \<Longrightarrow> P(y)) \<Longrightarrow> P(x)) \<Longrightarrow> N(a) \<Longrightarrow> P(a)"
    and eq: "\<And>x e. N(e) \<Longrightarrow> N(x) \<Longrightarrow> G(x,e) = H(x, \<lambda>y\<in>pr(x,e). G(y,e), e)"
  shows "FNK(N,K, \<lambda>d. G(fst(d), snd(d)))"
proof -
  interpret M: amenable N N by (rule amenable_N)
  let ?A = "\<lambda>f e. f = (\<lambda>x\<in>domain(f). H(x, \<lambda>y\<in>pr(x,e). f`y, e)) \<and> (\<forall>x\<in>domain(f). pr(x,e) \<subseteq> domain(f))"
  have sepA: "SEP(K, \<lambda>d. ?A(fst(d), snd(d)))" by (intro closure FN_app3 [OF H] FN_app2 [OF pr])
  have Npr: "N(pr(x,e))" if "N(x)" "N(e)" for x e using FN_N [OF pr N_pair [OF that]] by simp
  have NH: "N(H(x,f,e))" if "N(x)" "N(f)" "N(e)" for x f e
    using FN_N [OF H N_pair [OF that(1) N_pair [OF that(2,3)]]] by simp
  txt \<open>An approximation agrees with \<open>G\<close>.\<close>
  have step: "f`x = H(x, \<lambda>y\<in>pr(x,e). f`y, e)" if f: "?A(f,e)" and x: "x \<in> domain(f)" for f x e
  proof -
    have "f`x = (\<lambda>x\<in>domain(f). H(x, \<lambda>y\<in>pr(x,e). f`y, e))`x"
      using conjunct1 [OF f] by (rule subst_context [where t = "\<lambda>g. g`x"])
    then show ?thesis using x by simp
  qed
  have agree: "f`x = G(x,e)" if e: "N(e)" and f: "?A(f,e)" and x: "N(x)" "x \<in> domain(f)" for f x e
  proof -
    have "x \<in> domain(f) \<longrightarrow> f`x = G(x,e)"
    proof (rule ind [OF e _ x(1), of "\<lambda>x. x \<in> domain(f) \<longrightarrow> f`x = G(x,e)"], rule impI)
      fix x assume x: "N(x)" and IH: "\<And>y. y \<in> pr(x,e) \<Longrightarrow> y \<in> domain(f) \<longrightarrow> f`y = G(y,e)" and xf: "x \<in> domain(f)"
      have "(\<lambda>y\<in>pr(x,e). f`y) = (\<lambda>y\<in>pr(x,e). G(y,e))"
        by (rule lam_cong [OF refl]) (use IH bspec [OF conjunct2 [OF f] xf] in blast)
      then show "f`x = G(x,e)" using step [OF f xf] eq [OF e x] by simp
    qed
    then show ?thesis using x(2) ..
  qed
  have as_lam: "f = (\<lambda>x\<in>domain(f). G(x,e))" if e: "N(e)" and Nf: "N(f)" and f: "?A(f,e)" for f e
  proof -
    have Nd: "N(domain(f))" by (rule M.N_by, intro closure M.FN_const [OF Nf])
    have "(\<lambda>x\<in>domain(f). H(x, \<lambda>y\<in>pr(x,e). f`y, e)) = (\<lambda>x\<in>domain(f). G(x,e))"
      by (rule lam_cong [OF refl]) (simp only: step [OF f, symmetric] agree [OF e f mem_N [OF _ Nd]])
    with conjunct1 [OF f] show ?thesis by (rule trans)
  qed
  txt \<open>Every element of \<open>N\<close> is in the domain of an approximation in \<open>N\<close>.\<close>
  have ex: "\<exists>f. N(f) \<and> ?A(f,e) \<and> x \<in> domain(f)" if e: "N(e)" and x: "N(x)" for x e
  proof (rule ind [OF e _ x, of "\<lambda>x. \<exists>f. N(f) \<and> ?A(f,e) \<and> x \<in> domain(f)"])
    fix x assume x: "N(x)" and IH: "\<And>y. y \<in> pr(x,e) \<Longrightarrow> \<exists>f. N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)"
    from collection [of "pr(x,e)" "\<lambda>y f. N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)", OF IH]
    obtain S where S: "\<forall>y\<in>pr(x,e). \<exists>f\<in>S. N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)" "\<forall>f\<in>S. \<exists>y\<in>pr(x,e). N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)"
      by blast
    have "N(f)" if "f \<in> S" for f using S(2) that by blast
    from cover_N [OF this] obtain Y where Y: "N(Y)" "S \<subseteq> Y" by blast
    let ?Y = "{f\<in>Y. ?A(f,e)}" let ?D = "\<Union>f\<in>?Y. domain(f)" let ?F = "\<lambda>z\<in>?D. G(z,e)"
    have NY: "N(?Y)" using sepA Y(1) e by (rule SEP_slice)
    have ND: "N(?D)" by (rule M.N_by, intro closure M.FN_const [OF NY])
    have lam: "f = (\<lambda>x\<in>domain(f). G(x,e))" if "f \<in> ?Y" for f using that mem_N [OF _ Y(1)] by (intro as_lam [OF e]) blast+
    have FU: "?F = \<Union>(?Y)"
    proof (rule equalityI; rule subsetI)
      fix p assume "p \<in> ?F"
      then obtain z where z: "z \<in> ?D" "p = \<langle>z,G(z,e)\<rangle>" by (rule lamE)
      from z(1) obtain f where f: "f \<in> ?Y" "z \<in> domain(f)" by (rule UN_E)
      have "p \<in> (\<lambda>x\<in>domain(f). G(x,e))" unfolding z(2) using f(2) by (rule lamI)
      then have "p \<in> f" by (subst lam [OF f(1)])
      then show "p \<in> \<Union>(?Y)" using f(1) by (rule UnionI [rotated])
    next
      fix p assume "p \<in> \<Union>(?Y)"
      then obtain f where p: "p \<in> f" and f: "f \<in> ?Y" by (rule UnionE)
      from p have "p \<in> (\<lambda>x\<in>domain(f). G(x,e))" by (subst (asm) lam [OF f])
      then obtain z where z: "z \<in> domain(f)" "p = \<langle>z,G(z,e)\<rangle>" by (rule lamE)
      have "z \<in> ?D" using f z(1) by (rule UN_I)
      then show "p \<in> ?F" unfolding z(2) by (rule lamI)
    qed
    have NF: "N(?F)" unfolding FU by (rule M.N_by, intro closure M.FN_const [OF NY])
    obtain D where D: "D = ?D" by (rule that [OF refl])
    have Dpr: "pr(z,e) \<subseteq> D" if "z \<in> D" for z using that unfolding D by blast
    have xD: "pr(x,e) \<subseteq> D" unfolding D
    proof
      fix y assume "y \<in> pr(x,e)"
      with S(1) have "\<exists>f\<in>S. N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)" by (rule bspec)
      then obtain f where f: "f \<in> S" "N(f) \<and> ?A(f,e) \<and> y \<in> domain(f)" by (rule bexE)
      have "f \<in> ?Y" using subsetD [OF Y(2) f(1)] f(2) [THEN conjunct2, THEN conjunct1] by (rule CollectI)
      then show "y \<in> ?D" using f(2) [THEN conjunct2, THEN conjunct2] by (rule UN_I)
    qed
    let ?F = "\<lambda>z\<in>D. G(z,e)" and ?E = "cons(x,D)" let ?G = "\<lambda>z\<in>?E. G(z,e)"
    have NF: "N(?F)" using NF unfolding D .
    have NE: "N(?E)" using x ND unfolding D by (rule N_cons)
    have Gx: "G(x,e) = H(x, \<lambda>y\<in>pr(x,e). ?F`y, e)"
    proof -
      have "(\<lambda>y\<in>pr(x,e). ?F`y) = (\<lambda>y\<in>pr(x,e). G(y,e))"
        by (rule lam_cong [OF refl], rule beta, erule subsetD [OF xD])
      then show ?thesis using eq [OF e x] by simp
    qed
    have "N(\<lambda>y\<in>pr(x,e). ?F`y)" by (rule M.N_by, intro closure M.FN_const [OF Npr [OF x e]] M.FN_const [OF NF])
    then have NGx: "N(G(x,e))" unfolding Gx using x e by (intro NH)
    have "?G = cons(\<langle>x,G(x,e)\<rangle>, ?F)" by (auto simp: lam_def)
    then have NG: "N(?G)" using N_cons [OF N_pair [OF x NGx] NF] by simp
    have Epr: "pr(z,e) \<subseteq> ?E" if "z \<in> ?E" for z using that Dpr xD by blast
    have GE: "?G = (\<lambda>z\<in>?E. H(z, \<lambda>y\<in>pr(z,e). ?G`y, e))"
    proof (rule lam_cong [OF refl])
      fix z assume z: "z \<in> ?E"
      have "(\<lambda>y\<in>pr(z,e). ?G`y) = (\<lambda>y\<in>pr(z,e). G(y,e))"
        by (rule lam_cong [OF refl], rule beta, erule subsetD [OF Epr [OF z]])
      then show "G(z,e) = H(z, \<lambda>y\<in>pr(z,e). ?G`y, e)" using eq [OF e mem_N [OF z NE]] by simp
    qed
    have dG: "domain(?G) = ?E" by (rule domain_lam)
    have A: "?A(?G,e)" unfolding dG using GE Epr by (intro conjI ballI)
    have X: "x \<in> domain(?G)" unfolding dG by (rule consI1)
    from conjI [OF NG conjI [OF A X]] show "\<exists>f. N(f) \<and> ?A(f,e) \<and> x \<in> domain(f)" by (rule exI [of _ ?G])
  qed
  show ?thesis
  proof (rule FN_I)
    fix d assume "N(d)"
    then have d: "N(fst(d))" "N(snd(d))" by (rule N_fst)+
    from ex [OF d(2,1)] obtain f where f: "N(f)" "?A(f,snd(d))" "fst(d) \<in> domain(f)" by blast
    have "N(f`fst(d))" by (rule M.N_by, intro closure M.FN_const [OF f(1)] M.FN_const [OF d(1)])
    then show "N(G(fst(d),snd(d)))" using agree [OF d(2) f(2) d(1) f(3)] by simp
  next
    show "SEP(K, \<lambda>d. fst(d) = G(fst(snd(d)), snd(snd(d))))"
    proof (rule SEP_cong)
      show "SEP(K, \<lambda>d. \<exists>f. N(f) \<and> (?A(f, snd(snd(d))) \<and> fst(snd(d)) \<in> domain(f) \<and> fst(d) = f`fst(snd(d))))"
        by (intro closure SEP_app2 [OF sepA])
      fix d assume "N(d)"
      then have d: "N(fst(snd(d)))" "N(snd(snd(d)))" by (blast intro: N_fst)+
      show "(\<exists>f. N(f) \<and> (?A(f, snd(snd(d))) \<and> fst(snd(d)) \<in> domain(f) \<and> fst(d) = f`fst(snd(d)))) \<longleftrightarrow>
          fst(d) = G(fst(snd(d)), snd(snd(d)))"
      proof
        assume "\<exists>f. N(f) \<and> (?A(f, snd(snd(d))) \<and> fst(snd(d)) \<in> domain(f) \<and> fst(d) = f`fst(snd(d)))"
        then obtain f where f: "N(f)" "?A(f, snd(snd(d)))" "fst(snd(d)) \<in> domain(f)" "fst(d) = f`fst(snd(d))" by blast
        show "fst(d) = G(fst(snd(d)), snd(snd(d)))" using f(4) agree [OF d(2) f(2) d(1) f(3)] by (rule trans)
      next
        assume e: "fst(d) = G(fst(snd(d)), snd(snd(d)))"
        from ex [OF d(2,1)] obtain f where f: "N(f)" "?A(f, snd(snd(d)))" "fst(snd(d)) \<in> domain(f)" by blast
        have "fst(d) = f`fst(snd(d))" using e agree [OF d(2) f(2) d(1) f(3), symmetric] by (rule trans)
        with f show "\<exists>f. N(f) \<and> (?A(f, snd(snd(d))) \<and> fst(snd(d)) \<in> domain(f) \<and> fst(d) = f`fst(snd(d)))" by blast
      qed
    qed
  qed
qed

text \<open>Recursion on the elements\<close>

lemma eps_recursion:
  assumes H: "FNK(N,K, \<lambda>d. H(fst(d), fst(snd(d)), snd(snd(d))))"
    and eq: "\<And>x e. N(e) \<Longrightarrow> N(x) \<Longrightarrow> G(x,e) = H(x, \<lambda>y\<in>x. G(y,e), e)"
  shows "FNK(N,K, \<lambda>d. G(fst(d), snd(d)))"
proof (rule recursion [of H "\<lambda>x e. x" G, OF H _ _ eq])
  show "FNK(N,K, \<lambda>d. fst(d))" by (intro closure)
  fix P and a e :: i assume step: "\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> x \<Longrightarrow> P(y)) \<Longrightarrow> P(x)" and a: "N(a)"
  have "N(a) \<longrightarrow> P(a)"
  proof (rule eps_induct [of _ a])
    fix x assume IH: "\<forall>y\<in>x. N(y) \<longrightarrow> P(y)"
    show "N(x) \<longrightarrow> P(x)"
    proof
      assume x: "N(x)" then show "P(x)" by (rule step) (use IH mem_N [OF _ x] in blast)
    qed
  qed
  then show "P(a)" using a ..
qed

text \<open>Recursion on a well-founded relation\<close>

lemma wf_recursion:
  assumes r: "FNK(N,K,R)" and wf: "\<And>e. N(e) \<Longrightarrow> wf(R(e))"
    and H: "FNK(N,K, \<lambda>d. H(fst(d), fst(snd(d)), snd(snd(d))))"
    and eq: "\<And>x e. N(e) \<Longrightarrow> N(x) \<Longrightarrow> G(x,e) = H(x, \<lambda>y\<in>R(e)-``{x}. G(y,e), e)"
  shows "FNK(N,K, \<lambda>d. G(fst(d), snd(d)))"
proof (rule recursion [of H "\<lambda>x e. R(e)-``{x}" G, OF H _ _ eq])
  show "FNK(N,K, \<lambda>d. R(snd(d))-``{fst(d)})" by (intro closure FN_app1 [OF r])
  fix P and a e :: i assume e: "N(e)" and step: "\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> R(e)-``{x} \<Longrightarrow> P(y)) \<Longrightarrow> P(x)" and a: "N(a)"
  have "N(a) \<longrightarrow> P(a)"
  proof (rule wf_induct_raw [OF wf [OF e], of _ a])
    fix x assume IH: "\<forall>y. \<langle>y,x\<rangle> \<in> R(e) \<longrightarrow> N(y) \<longrightarrow> P(y)"
    show "N(x) \<longrightarrow> P(x)"
    proof
      assume x: "N(x)"
      then show "P(x)"
      proof (rule step)
        fix y assume "y \<in> R(e)-``{x}"
        then have y: "\<langle>y,x\<rangle> \<in> R(e)" by blast
        have "N(y)" by (rule N_pairD [OF mem_N [OF y FN_N [OF r e]]])
        with IH y show "P(y)" by blast
      qed
    qed
  qed
  then show "P(a)" using a ..
qed

section \<open>Iteration and transitive closures\<close>

lemma FN_iterates:
  assumes f: "FNK(N,K, \<lambda>d. F(fst(d), snd(d)))" and a: "FNK(N,K,A)"
  shows "FNK(N,K, \<lambda>e. \<lambda>n\<in>nat. (\<lambda>x. F(x,e))^n (A(e)))"
proof -
  let ?G = "\<lambda>n e. if n \<in> nat then (\<lambda>x. F(x,e))^n (A(e)) else 0"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eps_recursion [of "\<lambda>n f e. if n \<in> nat then (if n = 0 then A(e) else F(f`(\<Union>(n)), e)) else 0"])
    show "FNK(N,K, \<lambda>d. if fst(d) \<in> nat then (if fst(d) = 0 then A(snd(snd(d)))
        else F(fst(snd(d))`(\<Union>(fst(d))), snd(snd(d)))) else 0)"
      by (intro closure FN_app1 [OF a] FN_app2 [OF f])
    fix n e
    show "?G(n,e) = (if n \<in> nat then (if n = 0 then A(e) else F((\<lambda>y\<in>n. ?G(y,e))`(\<Union>(n)), e)) else 0)"
    proof (cases "n \<in> nat")
      case True
      then show ?thesis
      proof (cases rule: natE)
        case 0 then show ?thesis by simp
      next
        case (succ m)
        then have "\<Union>(succ(m)) = m" by (intro Ord_Union_succ_eq) simp
        then show ?thesis using succ by simp
      qed
    qed simp
  qed
  have eq: "(\<lambda>n\<in>nat. (\<lambda>x. F(x,e))^n (A(e))) = (\<lambda>n\<in>nat. ?G(n,e))" for e by (rule lam_cong [OF refl]) simp
  show ?thesis unfolding eq by (rule FN_Lambda [OF FN_nat FN_app2 [of ?G, OF g FN_fst_0 FN_snd_0]])
qed

lemma eclose_iterates: "eclose(A) = \<Union>(range(\<lambda>n\<in>nat. (\<lambda>x. \<Union>(x))^n (A)))"
proof -
  have e: "nat_rec(n, A, \<lambda>m r. \<Union>(r)) = (\<lambda>x. \<Union>(x))^n (A)" if "n \<in> nat" for n
    using that by induct (simp_all add: nat_rec_0 nat_rec_succ)
  have "eclose(A) = (\<Union>n\<in>nat. (\<lambda>x. \<Union>(x))^n (A))" unfolding eclose_def by (rule UN_cong [OF refl e])
  then show ?thesis by (auto simp: lam_def)
qed

lemma FN_eclose [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. eclose(A(e)))"
  unfolding eclose_iterates by (intro closure FN_iterates [of "\<lambda>x e. \<Union>(x)"] FN_app1 [OF a])

text \<open>Recursion on the transitive closure\<close>

lemma eclose_recursion:
  assumes H: "FNK(N,K, \<lambda>d. H(fst(d), fst(snd(d)), snd(snd(d))))"
    and eq: "\<And>x e. N(e) \<Longrightarrow> N(x) \<Longrightarrow> G(x,e) = H(x, \<lambda>y\<in>eclose(x). G(y,e), e)"
  shows "FNK(N,K, \<lambda>d. G(fst(d), snd(d)))"
proof (rule recursion [of H "\<lambda>x e. eclose(x)" G, OF H _ _ eq])
  show "FNK(N,K, \<lambda>d. eclose(fst(d)))" by (intro closure)
  fix P and a e :: i assume step: "\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> eclose(x) \<Longrightarrow> P(y)) \<Longrightarrow> P(x)" and a: "N(a)"
  have "\<forall>x. N(x) \<and> rank(x) = \<alpha> \<longrightarrow> P(x)" if "Ord(\<alpha>)" for \<alpha> using that
  proof (induct rule: trans_induct)
    case (step \<alpha>)
    show ?case
    proof (intro allI impI, elim conjE)
      fix x assume x: "N(x)" and r: "rank(x) = \<alpha>"
      have Ne: "N(eclose(x))" by (rule FN_N [OF FN_eclose [OF FN_id] x])
      show "P(x)"
      proof (rule \<open>\<And>x. N(x) \<Longrightarrow> (\<And>y. y \<in> eclose(x) \<Longrightarrow> P(y)) \<Longrightarrow> P(x)\<close> [OF x])
        fix y assume y: "y \<in> eclose(x)"
        then have "rank(y) \<in> \<alpha>" unfolding r [symmetric] by (rule eclose_rank_lt [THEN ltD])
        then have "\<forall>z. N(z) \<and> rank(z) = rank(y) \<longrightarrow> P(z)" by (rule step(2))
        then show "P(y)" using mem_N [OF y Ne] by blast
      qed
    qed
  qed
  then show "P(a)" using a Ord_rank by blast
qed

section \<open>Ranks, ordinal sums and order types\<close>

lemma FN_cong: assumes f: "FNK(N,K,F)" and eq: "\<And>e. N(e) \<Longrightarrow> F(e) = G(e)" shows "FNK(N,K,G)"
proof (rule FN_I)
  show "N(G(e))" if "N(e)" for e using FN_N [OF f that] eq [OF that] by simp
  show "SEP(K, \<lambda>d. fst(d) = G(snd(d)))" by (rule SEP_cong [OF FN_SEP [OF f]]) (simp add: eq N_fst)
qed

lemma FN_rank [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. rank(A(e)))"
proof (rule FN_app2 [of "\<lambda>x e. rank(x)", OF _ a FN_id])
  show "FNK(N,K, \<lambda>d. rank(fst(d)))"
  proof (rule eps_recursion [of "\<lambda>x f e. \<Union>y\<in>x. succ(f`y)" "\<lambda>x e. rank(x)"])
    show "FNK(N,K, \<lambda>d. \<Union>y\<in>fst(d). succ(fst(snd(d))`y))" by (intro closure)
    fix x e :: i
    have "rank(x) = (\<Union>y\<in>x. succ(rank(y)))" by (rule rank)
    also have "... = (\<Union>y\<in>x. succ((\<lambda>y\<in>x. rank(y))`y))" by (rule UN_cong [OF refl]) simp
    finally show "rank(x) = (\<Union>y\<in>x. succ((\<lambda>y\<in>x. rank(y))`y))" .
  qed
qed

lemma FN_oadd [closure]: assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)" shows "FNK(N,K, \<lambda>e. A(e) ++ B(e))"
proof -
  let ?G = "\<lambda>j i. if Ord(i) \<and> Ord(j) then i ++ j else 0"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eps_recursion [of "\<lambda>j f i. if Ord(i) \<and> Ord(j) then i \<union> (\<Union>k\<in>j. {f`k}) else 0" ?G])
    show "FNK(N,K, \<lambda>d. if Ord(snd(snd(d))) \<and> Ord(fst(d)) then snd(snd(d)) \<union> (\<Union>k\<in>fst(d). {fst(snd(d))`k}) else 0)"
      by (intro closure)
    fix j i
    show "?G(j,i) = (if Ord(i) \<and> Ord(j) then i \<union> (\<Union>k\<in>j. {(\<lambda>k\<in>j. ?G(k,i))`k}) else 0)"
    proof (cases "Ord(i) \<and> Ord(j)")
      case True
      have "(\<Union>k\<in>j. {i ++ k}) = (\<Union>k\<in>j. {(\<lambda>k\<in>j. ?G(k,i))`k})"
      proof (rule UN_cong [OF refl])
        fix k assume k: "k \<in> j"
        then have "Ord(k)" using True by (blast intro: Ord_in_Ord)
        then show "{i ++ k} = {(\<lambda>k\<in>j. ?G(k,i))`k}" using k True by simp
      qed
      then show ?thesis using True oadd_unfold [of i j] by simp
    next
      case False then show ?thesis by (simp only: if_false)
    qed
  qed
  have eq: "i ++ j = ?G(if Ord(j) then j else 0, if Ord(i) then i else 0)" for i j
    by (simp add: oadd_def ordify_def)
  show ?thesis unfolding eq [of "A(e)" "B(e)" for e]
    by (rule FN_app2 [of ?G, OF g]) (intro closure a b)+
qed

lemma wf_of_well_ord: "well_ord(A,r) \<Longrightarrow> wf(r \<inter> A \<times> A)"
  using well_ord_is_wf unfolding wf_on_def by blast

lemma FN_ordermap:
  assumes a: "FNK(N,K,A)" and r: "FNK(N,K,R)" and wo: "\<And>e. N(e) \<Longrightarrow> well_ord(A(e),R(e))"
  shows "FNK(N,K, \<lambda>e. ordermap(A(e),R(e)))"
proof -
  let ?R = "\<lambda>e. R(e) \<inter> A(e) \<times> A(e)"
  let ?G = "\<lambda>x e. if x \<in> A(e) then ordermap(A(e),R(e))`x else 0"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule wf_recursion [of ?R "\<lambda>x f e. if x \<in> A(e) then {f`y. y \<in> domain(f)} else 0" ?G])
    show "FNK(N,K,?R)" by (intro closure FN_app1 [OF a] FN_app1 [OF r])
    show "wf(?R(e))" if "N(e)" for e using wo [OF that] by (rule wf_of_well_ord)
    show "FNK(N,K, \<lambda>d. if fst(d) \<in> A(snd(snd(d))) then {fst(snd(d))`y. y \<in> domain(fst(snd(d)))} else 0)"
      by (intro closure FN_app1 [OF a])
    fix x e assume e: "N(e)"
    show "?G(x,e) = (if x \<in> A(e) then {(\<lambda>y\<in>?R(e)-``{x}. ?G(y,e))`y. y \<in> domain(\<lambda>y\<in>?R(e)-``{x}. ?G(y,e))} else 0)"
    proof (cases "x \<in> A(e)")
      case True
      have p: "?R(e)-``{x} = Order.pred(A(e),x,R(e))" using True unfolding Order.pred_def by blast
      have "ordermap(A(e),R(e))`x = {ordermap(A(e),R(e))`y. y \<in> Order.pred(A(e),x,R(e))}"
        using well_ord_is_wf [OF wo [OF e]] True by (rule ordermap_pred_unfold)
      also have "... = {(\<lambda>y\<in>?R(e)-``{x}. ?G(y,e))`y. y \<in> ?R(e)-``{x}}"
        unfolding p by (rule RepFun_cong [OF refl]) (simp add: Order.pred_def)
      finally show ?thesis using True by (simp only: if_P domain_lam)
    qed simp
  qed
  have "FNK(N,K, \<lambda>e. \<lambda>x\<in>A(e). ?G(x,e))" by (rule FN_Lambda [OF a FN_app2 [of ?G, OF g FN_fst_0 FN_snd_0]])
  moreover have "(\<lambda>x\<in>A(e). ?G(x,e)) = ordermap(A(e),R(e))" for e
  proof -
    have "(\<lambda>x\<in>A(e). ?G(x,e)) = (\<lambda>x\<in>A(e). ordermap(A(e),R(e))`x)" by (rule lam_cong [OF refl]) simp
    then show ?thesis using eta [OF ordermap_type [of "A(e)" "R(e)"]] by simp
  qed
  ultimately show ?thesis by simp
qed

lemma FN_ordertype:
  assumes "FNK(N,K,A)" "FNK(N,K,R)" "\<And>e. N(e) \<Longrightarrow> well_ord(A(e),R(e))"
  shows "FNK(N,K, \<lambda>e. ordertype(A(e),R(e)))"
  unfolding ordertype_def by (rule FN_image [OF FN_ordermap [OF assms] assms(1)])

end

end
