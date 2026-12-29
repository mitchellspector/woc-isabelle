theory Inner_Model_Formulas
  imports Inner_Model_Recursion
begin

text \<open>
  Finite lists, formulas and satisfaction in set structures are the same in every inner model as in V. It
  follows that every subset of \<open>A\<close> that is definable over \<open>(A,\<in>)\<close> with parameters from \<open>A\<close> is in \<open>N\<close> if \<open>A\<close> is.
\<close>

lemma if_one: "(if P then 1 else 0) = 1 \<longleftrightarrow> P"
  by simp

lemma pair_ecloseD: assumes "\<langle>a,b\<rangle> \<in> eclose(x)" shows "a \<in> eclose(x)" "b \<in> eclose(x)"
proof -
  have "{a,b} \<in> \<langle>a,b\<rangle>" unfolding Pair_def by simp
  with assms have ab: "{a,b} \<in> eclose(x)" by (rule ecloseD)
  show "a \<in> eclose(x)" by (rule ecloseD [OF ab]) simp
  show "b \<in> eclose(x)" by (rule ecloseD [OF ab]) simp
qed

lemma snd_eclose: "b \<in> eclose(\<langle>a,b\<rangle>)"
proof -
  have "{a,b} \<in> \<langle>a,b\<rangle>" unfolding Pair_def by simp
  then have ab: "{a,b} \<in> eclose(\<langle>a,b\<rangle>)" by (rule arg_into_eclose)
  show ?thesis by (rule ecloseD [OF ab]) simp
qed

context amenable
begin

section \<open>Lists\<close>

lemma list_pairs: "Cons(a,l) = \<langle>1,\<langle>a,l\<rangle>\<rangle>" "[] = \<langle>0,0\<rangle>"
  unfolding list.con_defs Inl_def Inr_def by (rule refl)+

lemma FN_Nil [closure]: "FNK(N,K, \<lambda>e. [])"
  unfolding list_pairs by (intro closure)

lemma FN_Cons [closure]: "FNK(N,K,A) \<Longrightarrow> FNK(N,K,B) \<Longrightarrow> FNK(N,K, \<lambda>e. Cons(A(e),B(e)))"
  unfolding list_pairs by (intro closure)

lemma list_N: assumes A: "N(A)" and l: "l \<in> list(A)" shows "N(l)"
  using l
proof (induct set: list)
  interpret M: amenable N N by (rule amenable_N)
  case Nil show ?case by (rule M.N_by, intro closure)
next
  interpret M: amenable N N by (rule amenable_N)
  case (Cons a l)
  have "N(a)" using Cons(1) A by (rule mem_N)
  then show ?case using Cons(3) by (intro M.N_by) (intro closure M.FN_const)
qed

lemma list_K: assumes A: "\<And>a. a \<in> A \<Longrightarrow> K(a)" and l: "l \<in> list(A)" shows "K(l)"
  using l
proof (induct set: list)
  case Nil show ?case by (rule N_by, intro closure)
next
  case (Cons a l)
  show ?case using A [OF Cons(1)] Cons(3) by (intro N_by) (intro closure FN_const)
qed

lemma tail_eclose: "l \<in> eclose(Cons(a,l))"
  unfolding list_pairs by (rule pair_ecloseD(2) [OF snd_eclose])

lemma FN_list [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. list(A(e)))"
proof -
  let ?G = "\<lambda>x A. if x \<in> list(A) then 1 else 0"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eclose_recursion [of "\<lambda>x f A. if x = [] \<or> (\<exists>a\<in>A. \<exists>l\<in>domain(f). x = Cons(a,l) \<and> f`l = 1) then 1 else 0" ?G])
    show "FNK(N,K, \<lambda>d. if fst(d) = [] \<or> (\<exists>a\<in>snd(snd(d)). \<exists>l\<in>domain(fst(snd(d))). fst(d) = Cons(a,l) \<and> fst(snd(d))`l = 1)
        then 1 else 0)" by (intro closure)
    fix x A
    have "x \<in> list(A) \<longleftrightarrow> x = [] \<or> (\<exists>a\<in>A. \<exists>l\<in>eclose(x). x = Cons(a,l) \<and> ?G(l,A) = 1)"
    proof
      assume "x \<in> list(A)"
      then show "x = [] \<or> (\<exists>a\<in>A. \<exists>l\<in>eclose(x). x = Cons(a,l) \<and> ?G(l,A) = 1)"
      proof (cases rule: list.cases)
        case (Cons a l) then show ?thesis using tail_eclose [of l a] by (intro disjI2 bexI [of _ a] bexI [of _ l]) simp_all
      qed simp
    next
      assume "x = [] \<or> (\<exists>a\<in>A. \<exists>l\<in>eclose(x). x = Cons(a,l) \<and> ?G(l,A) = 1)"
      then show "x \<in> list(A)" unfolding if_one by (elim disjE bexE conjE) simp_all
    qed
    moreover have "(\<exists>a\<in>A. \<exists>l\<in>eclose(x). x = Cons(a,l) \<and> ?G(l,A) = 1) \<longleftrightarrow>
        (\<exists>a\<in>A. \<exists>l\<in>domain(\<lambda>y\<in>eclose(x). ?G(y,A)). x = Cons(a,l) \<and> (\<lambda>y\<in>eclose(x). ?G(y,A))`l = 1)"
      unfolding domain_lam by (intro bex_cong refl) (simp only: beta)
    ultimately show "?G(x,A) = (if x = [] \<or> (\<exists>a\<in>A. \<exists>l\<in>domain(\<lambda>y\<in>eclose(x). ?G(y,A)). x = Cons(a,l) \<and>
        (\<lambda>y\<in>eclose(x). ?G(y,A))`l = 1) then 1 else 0)" by simp
  qed
  show ?thesis
  proof (rule FN_set [of "\<lambda>x e. ?G(x,A(e)) = 1"])
    show "SEP(K, \<lambda>d. ?G(fst(d), A(snd(d))) = 1)"
      by (rule SEP_eq [OF FN_app2 [of ?G, OF g FN_fst_0 FN_app1 [OF a FN_snd_0]]]) (intro closure)
    fix x e assume e: "N(e)"
    show "x \<in> list(A(e)) \<longleftrightarrow> N(x) \<and> ?G(x,A(e)) = 1" using list_N [OF FN_N [OF a e]] by auto
  qed
qed

text \<open>The table of all entries of lists in \<open>list(A)\<close>\<close>

lemma FN_nth_table: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. \<lambda>l\<in>list(A(e)). \<lambda>n\<in>nat. nth(n,l))"
proof -
  let ?G = "\<lambda>l A. if l \<in> list(A) then (\<lambda>n\<in>nat. nth(n,l)) else 0"
  let ?H = "\<lambda>l f A. if l \<in> list(A) then (\<lambda>n\<in>nat. if l = [] then 0 else if n = 0 then fst(snd(l))
      else f`snd(snd(l))`(\<Union>(n))) else 0"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eclose_recursion [of ?H ?G])
    show "FNK(N,K, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" by (intro closure)
    fix l A
    show "?G(l,A) = ?H(l, \<lambda>y\<in>eclose(l). ?G(y,A), A)"
    proof (cases "l \<in> list(A)")
      case True
      have "nth(n,l) = (if l = [] then 0 else if n = 0 then fst(snd(l))
          else (\<lambda>y\<in>eclose(l). ?G(y,A))`snd(snd(l))`(\<Union>(n)))" if n: "n \<in> nat" for n
        using True
      proof (cases rule: list.cases)
        case Nil then show ?thesis using n by simp
      next
        case (Cons a k)
        have s: "fst(snd(l)) = a" "snd(snd(l)) = k" unfolding Cons(1) list_pairs by simp_all
        have ne: "l \<noteq> []" unfolding Cons(1) by simp
        from n show ?thesis
        proof (cases rule: natE)
          case 0 then show ?thesis using ne s Cons(1) by simp
        next
          case (succ m)
          then have m: "\<Union>(succ(m)) = m" by (intro Ord_Union_succ_eq) simp
          have k: "k \<in> eclose(l)" unfolding Cons(1) by (rule tail_eclose)
          have "nth(n,l) = nth(m,k)" unfolding Cons(1) succ(1) using succ by (simp add: nth_Cons)
          also have "... = (\<lambda>n\<in>nat. nth(n,k))`m" using succ by simp
          also have "... = (\<lambda>y\<in>eclose(l). ?G(y,A))`k`m" using k Cons(3) by simp
          finally show ?thesis unfolding s using ne m succ by simp
        qed
      qed
      then show ?thesis using True by (simp only: if_P) (rule lam_cong [OF refl], simp)
    next
      case False then show ?thesis by (simp only: if_not_P if_false)
    qed
  qed
  have eq: "(\<lambda>l\<in>list(A(e)). \<lambda>n\<in>nat. nth(n,l)) = (\<lambda>l\<in>list(A(e)). ?G(l,A(e)))" for e by (rule lam_cong [OF refl]) simp
  show ?thesis unfolding eq
    by (rule FN_Lambda [OF FN_list [OF a] FN_app2 [of ?G, OF g FN_fst_0 FN_app1 [OF a FN_snd_0]]])
qed

section \<open>Formulas\<close>

lemma formula_pairs: "Member(i,j) = \<langle>0,\<langle>0,\<langle>i,j\<rangle>\<rangle>\<rangle>" "Equal(i,j) = \<langle>0,\<langle>1,\<langle>i,j\<rangle>\<rangle>\<rangle>"
  "Nand(p,q) = \<langle>1,\<langle>0,\<langle>p,q\<rangle>\<rangle>\<rangle>" "Forall(p) = \<langle>1,\<langle>1,p\<rangle>\<rangle>"
  unfolding formula.con_defs Inl_def Inr_def by (rule refl)+

lemma part_eclose: "p \<in> eclose(Nand(p,q))" "q \<in> eclose(Nand(p,q))" "p \<in> eclose(Forall(p))"
proof -
  have "\<langle>p,q\<rangle> \<in> eclose(Nand(p,q))" unfolding formula_pairs by (rule pair_ecloseD(2) [OF snd_eclose])
  then show "p \<in> eclose(Nand(p,q))" "q \<in> eclose(Nand(p,q))" by (rule pair_ecloseD)+
  show "p \<in> eclose(Forall(p))" unfolding formula_pairs by (rule pair_ecloseD(2) [OF snd_eclose])
qed

lemma formula_K: assumes "p \<in> formula" shows "K(p)"
  using assms
proof (induct set: formula)
  case (Member i j) then have "K(i)" "K(j)" by (simp_all add: nat_K)
  then show ?case unfolding formula_pairs by (intro N_by) (intro closure FN_const)
next
  case (Equal i j) then have "K(i)" "K(j)" by (simp_all add: nat_K)
  then show ?case unfolding formula_pairs by (intro N_by) (intro closure FN_const)
next
  case (Nand p q) then show ?case unfolding formula_pairs by (intro N_by) (intro closure FN_const)
next
  case (Forall p) then show ?case unfolding formula_pairs by (intro N_by) (intro closure FN_const)
qed

lemma formula_N: "p \<in> formula \<Longrightarrow> N(p)"
  by (rule K_N [OF formula_K])

lemma FN_formula [closure]: "FNK(N,K, \<lambda>e. formula)"
proof -
  let ?G = "\<lambda>x e. if x \<in> formula then 1 else 0"
  let ?C = "\<lambda>x f. (\<exists>i\<in>nat. \<exists>j\<in>nat. x = \<langle>0,\<langle>0,\<langle>i,j\<rangle>\<rangle>\<rangle> \<or> x = \<langle>0,\<langle>1,\<langle>i,j\<rangle>\<rangle>\<rangle>) \<or>
      (\<exists>p\<in>domain(f). \<exists>q\<in>domain(f). x = \<langle>1,\<langle>0,\<langle>p,q\<rangle>\<rangle>\<rangle> \<and> f`p = 1 \<and> f`q = 1) \<or> (\<exists>p\<in>domain(f). x = \<langle>1,\<langle>1,p\<rangle>\<rangle> \<and> f`p = 1)"
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eclose_recursion [of "\<lambda>x f e. if ?C(x,f) then 1 else 0" ?G])
    show "FNK(N,K, \<lambda>d. if ?C(fst(d), fst(snd(d))) then 1 else 0)" by (intro closure)
    fix x e
    have "x \<in> formula \<longleftrightarrow> ?C(x, \<lambda>y\<in>eclose(x). ?G(y,e))"
    proof
      assume "x \<in> formula"
      then show "?C(x, \<lambda>y\<in>eclose(x). ?G(y,e))"
      proof (cases rule: formula.cases)
        case (Member i j) then show ?thesis unfolding formula_pairs
          by (intro disjI1 [OF bexI [of _ i, OF bexI [of _ j]]] disjI1) simp_all
      next
        case (Equal i j) then show ?thesis unfolding formula_pairs
          by (intro disjI1 [OF bexI [of _ i, OF bexI [of _ j]]] disjI2) simp_all
      next
        case (Nand p q)
        then have "p \<in> eclose(x)" "q \<in> eclose(x)" using part_eclose(1,2) by simp_all
        then show ?thesis using Nand unfolding formula_pairs domain_lam
          by (intro disjI2 disjI1 bexI [of _ p] bexI [of _ q]) simp_all
      next
        case (Forall p)
        then have "p \<in> eclose(x)" using part_eclose(3) by simp
        then show ?thesis using Forall unfolding formula_pairs domain_lam by (intro disjI2 bexI [of _ p]) simp_all
      qed
    next
      have v: "p \<in> formula" if "p \<in> eclose(x)" "(\<lambda>y\<in>eclose(x). ?G(y,e))`p = 1" for p
        using that(2) unfolding beta [OF that(1)] if_one .
      assume "?C(x, \<lambda>y\<in>eclose(x). ?G(y,e))"
      then show "x \<in> formula" unfolding domain_lam formula_pairs [symmetric]
      proof (elim disjE bexE conjE)
        fix i j assume "i \<in> nat" "j \<in> nat" "x = Member(i,j)" then show ?thesis by simp
      next
        fix i j assume "i \<in> nat" "j \<in> nat" "x = Equal(i,j)" then show ?thesis by simp
      next
        fix p q assume h: "p \<in> eclose(x)" "q \<in> eclose(x)" "x = Nand(p,q)"
          "(\<lambda>y\<in>eclose(x). ?G(y,e))`p = 1" "(\<lambda>y\<in>eclose(x). ?G(y,e))`q = 1"
        from v [OF h(1,4)] v [OF h(2,5)] show ?thesis unfolding h(3) by (rule formula.intros)
      next
        fix p assume h: "p \<in> eclose(x)" "x = Forall(p)" "(\<lambda>y\<in>eclose(x). ?G(y,e))`p = 1"
        from v [OF h(1,3)] show ?thesis unfolding h(2) by (rule formula.intros)
      qed
    qed
    then show "?G(x,e) = (if ?C(x, \<lambda>y\<in>eclose(x). ?G(y,e)) then 1 else 0)" by simp
  qed
  show ?thesis
  proof (rule FN_set [of "\<lambda>x e. ?G(x,e) = 1"])
    show "SEP(K, \<lambda>d. ?G(fst(d), snd(d)) = 1)" by (rule SEP_eq [OF g]) (intro closure)
    show "x \<in> formula \<longleftrightarrow> N(x) \<and> ?G(x,e) = 1" for x e using formula_N by auto
  qed
qed

section \<open>Satisfaction\<close>

text \<open>The table of the satisfaction relation of the structure \<open>(A,\<in>)\<close>\<close>

lemma FN_satisfies_table: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. \<lambda>p\<in>formula. satisfies(A(e),p))"
proof -
  let ?G = "\<lambda>p A. if p \<in> formula then satisfies(A,p) else 0"
  let ?T = "\<lambda>A. \<lambda>l\<in>list(A). \<lambda>n\<in>nat. nth(n,l)"
  let ?B = "\<lambda>p f A. \<lambda>v\<in>list(A).
      if fst(p) = 0 then
        (if fst(snd(p)) = 0 then (if ?T(A)`v`fst(snd(snd(p))) \<in> ?T(A)`v`snd(snd(snd(p))) then 1 else 0)
         else (if ?T(A)`v`fst(snd(snd(p))) = ?T(A)`v`snd(snd(snd(p))) then 1 else 0))
      else
        (if fst(snd(p)) = 0 then (if f`fst(snd(snd(p)))`v = 1 \<and> f`snd(snd(snd(p)))`v = 1 then 0 else 1)
         else (if \<forall>x\<in>A. f`snd(snd(p))`Cons(x,v) = 1 then 1 else 0))"
  let ?H = "\<lambda>p f A. if p \<in> formula then ?B(p,f,A) else 0"
  have T: "FNK(N,K,?T)" by (rule FN_nth_table [OF FN_id])
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d), snd(d)))"
  proof (rule eclose_recursion [of ?H ?G])
    show "FNK(N,K, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" by (intro closure FN_app1 [OF T])
    fix p A
    show "?G(p,A) = ?H(p, \<lambda>y\<in>eclose(p). ?G(y,A), A)"
    proof (cases "p \<in> formula")
      case True
      have "satisfies(A,p) = ?B(p, \<lambda>y\<in>eclose(p). ?G(y,A), A)"
        using True
      proof (cases rule: formula.cases)
        case (Member i j)
        have s: "fst(p) = 0" "fst(snd(p)) = 0" "fst(snd(snd(p))) = i" "snd(snd(snd(p))) = j"
          unfolding Member(1) formula_pairs by simp_all
        show ?thesis unfolding s unfolding Member(1) satisfies.simps
          by (rule lam_cong [OF refl]) (use Member in \<open>simp add: bool_of_o_def\<close>)
      next
        case (Equal i j)
        have s: "fst(p) = 0" "fst(snd(p)) = 1" "fst(snd(snd(p))) = i" "snd(snd(snd(p))) = j"
          unfolding Equal(1) formula_pairs by simp_all
        show ?thesis unfolding s unfolding Equal(1) satisfies.simps
          by (rule lam_cong [OF refl]) (use Equal in \<open>simp add: bool_of_o_def\<close>)
      next
        case (Nand q r)
        have s: "fst(p) = 1" "fst(snd(p)) = 0" "fst(snd(snd(p))) = q" "snd(snd(snd(p))) = r"
          unfolding Nand(1) formula_pairs by simp_all
        have e: "q \<in> eclose(p)" "r \<in> eclose(p)" unfolding Nand(1) by (rule part_eclose)+
        show ?thesis unfolding s unfolding beta [OF e(1)] beta [OF e(2)]
          unfolding Nand(1) satisfies.simps
          by (rule lam_cong [OF refl]) (use Nand in \<open>simp add: Bool.and_def Bool.not_def cond_def\<close>)
      next
        case (Forall q)
        have s: "fst(p) = 1" "fst(snd(p)) = 1" "snd(snd(p)) = q"
          unfolding Forall(1) formula_pairs by simp_all
        have e: "q \<in> eclose(p)" unfolding Forall(1) by (rule part_eclose)
        show ?thesis unfolding s unfolding beta [OF e]
          unfolding Forall(1) satisfies.simps
          by (rule lam_cong [OF refl]) (use Forall in \<open>simp add: bool_of_o_def\<close>)
      qed
      then show ?thesis using True by (simp only: if_P)
    next
      case False then show ?thesis by (simp only: if_not_P if_false)
    qed
  qed
  have eq: "(\<lambda>p\<in>formula. satisfies(A(e),p)) = (\<lambda>p\<in>formula. ?G(p,A(e)))" for e by (rule lam_cong [OF refl]) simp
  show ?thesis unfolding eq
    by (rule FN_Lambda [OF FN_formula FN_app2 [of ?G, OF g FN_fst_0 FN_app1 [OF a FN_snd_0]]])
qed

section \<open>Definable subsets\<close>

text \<open>\<open>DPow'(A)\<close> is the set of all subsets of \<open>A\<close> that are definable over \<open>(A,\<in>)\<close> with parameters from \<open>A\<close>.\<close>

lemma FN_DPow [closure]: assumes a: "FNK(N,K,A)" shows "FNK(N,K, \<lambda>e. DPow'(A(e)))"
proof -
  let ?S = "\<lambda>A. \<lambda>p\<in>formula. satisfies(A,p)"
  have S: "FNK(N,K,?S)" by (rule FN_satisfies_table [OF FN_id])
  have eq: "DPow'(A) = {{x\<in>A. ?S(A)`fst(z)`Cons(x,snd(z)) = 1}. z \<in> formula \<times> list(A)}" for A
  proof (intro equalityI subsetI)
    fix D assume "D \<in> DPow'(A)"
    then obtain v p where "v \<in> list(A)" "p \<in> formula" "D = {x\<in>A. sats(A,p,Cons(x,v))}" unfolding DPow'_def by blast
    then show "D \<in> {{x\<in>A. ?S(A)`fst(z)`Cons(x,snd(z)) = 1}. z \<in> formula \<times> list(A)}"
      by (intro RepFun_eqI [of _ _ "\<langle>p,v\<rangle>"]) simp_all
  next
    fix D assume "D \<in> {{x\<in>A. ?S(A)`fst(z)`Cons(x,snd(z)) = 1}. z \<in> formula \<times> list(A)}"
    then obtain p v where z: "p \<in> formula" "v \<in> list(A)" "D = {x\<in>A. ?S(A)`fst(\<langle>p,v\<rangle>)`Cons(x,snd(\<langle>p,v\<rangle>)) = 1}" by blast
    then have "D = {x\<in>A. sats(A,p,Cons(x,v))}" by simp
    with z(1,2) show "D \<in> DPow'(A)" unfolding DPow'_def by blast
  qed
  show ?thesis unfolding eq by (intro closure FN_app1 [OF S] FN_app1 [OF a])
qed

text \<open>Satisfaction as a relation\<close>

lemma SEP_sats [closure]:
  assumes a: "FNK(N,K,A)" and p: "FNK(N,K,P)" and v: "FNK(N,K,V)"
  shows "SEP(K, \<lambda>e. P(e) \<in> formula \<and> sats(A(e),P(e),V(e)))"
proof (rule SEP_cong)
  let ?T = "\<lambda>A. \<lambda>p\<in>formula. satisfies(A,p)"
  have T: "FNK(N,K,?T)" by (rule FN_satisfies_table [OF FN_id])
  show "SEP(K, \<lambda>e. P(e) \<in> formula \<and> ?T(A(e))`P(e)`V(e) = 1)"
    by (intro closure FN_app1 [OF T] FN_app1 [OF a] FN_app1 [OF p] FN_app1 [OF v])
  show "P(e) \<in> formula \<and> ?T(A(e))`P(e)`V(e) = 1 \<longleftrightarrow> P(e) \<in> formula \<and> sats(A(e),P(e),V(e))" for e
    by auto
qed

end

end
