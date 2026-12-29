theory Relative_Branch
  imports Stage5_Start
begin

text \<open>Relative version of the recursive-tree argument of Section 4.
  Adapted by ChatGPT from the ambient proofs by Claude Opus 5.6.
  N is the inner model. K will be the class ordinal definable in N
  from a fixed parameter. K need not be transitive.\<close>

context amenable
begin

section \<open>Recursion and coding on the natural numbers\<close>

lemma FN_case_nat:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K, \<lambda>d. B(fst(d),snd(d)))" and x: "FNK(N,K,X)"
  shows "FNK(N,K, \<lambda>e. nat_case(A(e), \<lambda>m. B(m,e), X(e)))"
proof -
  have eq: "nat_case(a,b,x) = (if x=0 then a else (\<Union>m\<in>{m\<in>x. x=succ(m)}. b(m)))" for a b x
  proof (rule nat_cases [of x])
    assume "x=0" then show ?thesis by simp
  next
    fix y assume eq: "x=succ(y)"
    have "{m\<in>x. x=succ(m)} = {y}" by (auto simp: eq)
    then show ?thesis by (simp only: eq) simp
  next
    assume q: "\<not>quasinat(x)"
    then have "{m\<in>x. x=succ(m)} = 0" and "x\<noteq>0" unfolding quasinat_def by blast+
    then show ?thesis by (simp add: non_nat_case [OF q])
  qed
  show ?thesis unfolding eq by (intro closure FN_app1 [OF x] FN_app1 [OF a] FN_app2 [OF b])
qed

lemma FN_rec_nat:
  assumes x: "FNK(N,K,X)" and a: "FNK(N,K,A)"
    and b: "FNK(N,K, \<lambda>d. B(fst(d), fst(snd(d)), snd(snd(d))))"
  shows "FNK(N,K, \<lambda>e. nat_rec(X(e), A(e), \<lambda>m r. B(m,r,e)))"
proof (rule FN_app2 [of "\<lambda>n e. nat_rec(n,A(e), \<lambda>m r. B(m,r,e))", OF _ x FN_id])
  show "FNK(N,K, \<lambda>d. nat_rec(fst(d), A(snd(d)), \<lambda>m r. B(m,r,snd(d))))"
  proof (rule wf_recursion [of "\<lambda>e. Memrel(nat)" "\<lambda>n f e. nat_case(A(e), \<lambda>m. B(m,f`m,e), n)"
       "\<lambda>n e. nat_rec(n,A(e), \<lambda>m r. B(m,r,e))"])
    show "FNK(N,K, \<lambda>e. Memrel(nat))" by (intro closure)
    show "wf(Memrel(nat))" by (rule wf_Memrel)
    show "FNK(N,K, \<lambda>d. nat_case(A(snd(snd(d))), \<lambda>m. B(m,fst(snd(d))`m,snd(snd(d))),fst(d)))"
      by (intro closure FN_case_nat FN_app1 [OF a] FN_app3 [OF b])
    fix n e
    show "nat_rec(n,A(e),\<lambda>m r. B(m,r,e)) =
       nat_case(A(e),\<lambda>m. B(m,(\<lambda>i\<in>Memrel(nat)-``{n}. nat_rec(i,A(e),\<lambda>m r. B(m,r,e)))`m,e),n)"
      by (rule nat_rec_def [THEN def_wfrec, OF wf_Memrel])
  qed
qed

lemma FN_natify:
  assumes a: "FNK(N,K,A)"
  shows "FNK(N,K, \<lambda>e. natify(A(e)))"
proof (rule FN_app2 [of "\<lambda>n e. natify(n)", OF _ a FN_id])
  show "FNK(N,K, \<lambda>d. natify(fst(d)))"
  proof (rule eps_recursion [of "\<lambda>n f e. nat_case(0, \<lambda>m. succ(f`m), n)" "\<lambda>n e. natify(n)"])
    show "FNK(N,K, \<lambda>d. nat_case(0,\<lambda>m. succ(fst(snd(d))`m),fst(d)))" by (intro closure FN_case_nat)
    fix n e :: i
    show "natify(n) = nat_case(0, \<lambda>m. succ((\<lambda>i\<in>n. natify(i))`m), n)"
    proof (rule nat_cases [of n])
      assume "n=0" then show ?thesis by simp
    next
      fix y assume "n=succ(y)" then show ?thesis by (simp add: natify_succ)
    next
      assume q: "\<not>quasinat(n)"
      then have "\<forall>y. n\<noteq>succ(y)" unfolding quasinat_def by blast
      then show ?thesis by (simp add: natify_non_succ non_nat_case [OF q])
    qed
  qed
qed

lemma FN_add_nat:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)"
  shows "FNK(N,K, \<lambda>e. A(e) #+ B(e))"
proof -
  have eq: "m #+ n = nat_rec(m,natify(n),\<lambda>i r. succ(r))" if "m\<in>nat" for m n
    using that by (induct rule: nat_induct) (simp_all add: nat_rec_0 nat_rec_succ)
  have add: "m #+ n = nat_rec(natify(m),natify(n),\<lambda>i r. succ(r))" for m n using eq [OF natify_in_nat, of m n] by simp
  show ?thesis unfolding add by (intro closure FN_rec_nat FN_natify FN_app1 [OF a] FN_app1 [OF b])
qed

lemma FN_cantor:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)"
  shows "FNK(N,K, \<lambda>e. cantor(A(e),B(e)))"
  unfolding cantor_def tri_def by (intro closure FN_rec_nat FN_add_nat FN_app1 [OF a] FN_app1 [OF b])

lemma FN_seq_code:
  assumes a: "FNK(N,K,A)"
  shows "FNK(N,K, \<lambda>e. seq_code(A(e)))"
  unfolding seq_code_def bar_def by (intro closure FN_rec_nat FN_cantor FN_app1 [OF a])

lemma K_tail_code: assumes d: "K(d)" shows "K(tail_code(cantor_map,d,0))"
  unfolding tail_code_def cantor_map_def
  by (rule N_by, intro closure FN_add_nat FN_cantor FN_const [OF d])

lemma K_baire: assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> N(g)" shows "K(\<omega> \<rightarrow> \<omega>)"
  by (rule N_by, rule FN_set [of "\<lambda>g e. g \<in> \<omega> \<rightarrow> \<omega>"], intro closure) (use same in blast)

section \<open>Finite sequences and recursion in an oracle\<close>

lemma K_finite_sequence: "m \<in> \<omega> \<Longrightarrow> \<forall>i\<in>m. K(h`i) \<Longrightarrow> K(\<lambda>i\<in>m. h`i)"
proof (induct m rule: nat_induct)
  case 0 show ?case using K_0 by simp
next
  case (succ m)
  have e: "(\<lambda>i\<in>succ(m). h`i) = cons(\<langle>m,h`m\<rangle>,\<lambda>i\<in>m. h`i)" using seg_succ [of h m] unfolding seg_def .
  have v: "K(h`m)" using succ(3) by blast
  have r: "K(\<lambda>i\<in>m. h`i)" by (rule succ(2)) (use succ(3) in blast)
  show ?case unfolding e by (rule K_cons [OF _ r], rule N_by, intro closure FN_const [OF nat_K [OF succ(1)]] FN_const [OF v])
qed

lemma N_tuple: assumes k: "k \<in> \<omega>" and t: "t \<in> k \<rightarrow> \<omega>" shows "N(t)"
proof -
  have "K(\<lambda>i\<in>k. t`i)" by (rule K_finite_sequence [OF k], intro ballI nat_K apply_type [OF t])
  then show ?thesis unfolding eta [OF t] by (rule K_N)
qed

lemma K_tuple_space: assumes k: "k \<in> \<omega>" shows "K(k \<rightarrow> \<omega>)"
  by (rule N_by, rule FN_set [of "\<lambda>t e. t \<in> k \<rightarrow> \<omega>"], intro closure FN_const [OF nat_K [OF k]])
    (use N_tuple [OF k] in blast)

lemma K_finite_tuples: "K(\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)"
proof (rule N_by, rule FN_set [of "\<lambda>t e. \<exists>k\<in>\<omega>. t \<in> k \<rightarrow> \<omega>"])
  show "SEP(K, \<lambda>d. \<exists>k\<in>\<omega>. fst(d) \<in> k \<rightarrow> \<omega>)" by (intro closure)
  fix x e :: i
  show "x \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>) \<longleftrightarrow> N(x) \<and> (\<exists>k\<in>\<omega>. x \<in> k \<rightarrow> \<omega>)"
  proof
    assume "x \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)"
    then obtain k where k: "k \<in> \<omega>" "x \<in> k \<rightarrow> \<omega>" by (rule UN_E)
    show "N(x) \<and> (\<exists>k\<in>\<omega>. x \<in> k \<rightarrow> \<omega>)" by (rule conjI [OF N_tuple [OF k]], rule bexI [of _ k], rule k(2), rule k(1))
  next
    assume "N(x) \<and> (\<exists>k\<in>\<omega>. x \<in> k \<rightarrow> \<omega>)"
    then obtain k where k: "k \<in> \<omega>" "x \<in> k \<rightarrow> \<omega>" by blast
    show "x \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)" by (rule UN_I [OF k(1)], rule k(2))
  qed
qed

theorem K_recursive_in: assumes yy: "K(y)" and y: "y \<in> \<omega> \<rightarrow> \<omega>" and f: "recursive_in({y},k,f)" shows "K(f)"
proof -
  let ?U = "\<Union>k\<in>\<omega>. (k\<rightarrow>\<omega>)\<rightarrow>\<omega>"
  let ?R = "{f\<in>?U. K(f)}"
  have in_R: "f \<in> ?R" if "k \<in> \<omega>" "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" "K(f)" for k f using that by blast
  have one: "K(1\<rightarrow>\<omega>)" by (rule K_tuple_space) simp
  have "recursive_closed({y},?R)" unfolding recursive_closed_def
  proof (intro conjI ballI allI impI)
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> ?R" if k: "k \<in> \<omega>" for k
    proof (rule in_R [OF k])
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type) simp
      show "K(\<lambda>a\<in>k\<rightarrow>\<omega>. 0)" by (rule N_by, intro closure FN_const [OF K_tuple_space [OF k]])
    qed
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> ?R"
    proof (rule in_R [of 1])
      show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type, rule nat_succI, erule apply_type, simp)
      show "K(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0))" by (rule N_by, intro closure FN_const [OF one])
    qed simp
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> ?R" if k: "k \<in> \<omega>" and i: "i \<in> k" for k i
    proof (rule in_R [OF k])
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type) (rule apply_type [OF _ i])
      have ii: "i \<in> \<omega>" using i k by (rule Ord_trans [OF _ _ Ord_nat])
      show "K(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i)" by (rule N_by, intro closure FN_const [OF K_tuple_space [OF k]] FN_const [OF nat_K [OF ii]])
    qed
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. z`(a`0)) \<in> ?R" if z: "z \<in> {y}" for z
    proof -
      have zy: "z = y" using z by simp
      show ?thesis unfolding zy
      proof (rule in_R [of 1])
        show "(\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type, rule apply_type [OF y], erule apply_type, simp)
        show "K(\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))" by (rule N_by, intro closure FN_const [OF one] FN_const [OF yy])
      qed simp
    qed
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> ?R"
      if k: "k \<in> \<omega>" and m: "m \<in> \<omega>" and c: "g \<in> ?R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" for k m g h
    proof (rule in_R [OF k])
      have g: "g \<in> ?R" "g \<in> (m\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule IntD1 [OF conjunct1 [OF c]], rule IntD2 [OF conjunct1 [OF c]])
      have h: "h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" by (rule conjunct2 [OF c])
      have hi: "h`i \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" "K(h`i)" if "i \<in> m" for i using apply_type [OF h that] by blast+
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>"
        by (rule lam_type, rule apply_type [OF g(2)], rule lam_type, rule apply_type [OF hi(1)])
      have hO: "K(h)" using K_finite_sequence [OF m, of h] hi(2) unfolding eta [OF h] by blast
      have gO: "K(g)" using g(1) by blast
      show "K(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a))"
        by (rule N_by, intro closure FN_const [OF K_tuple_space [OF k]] FN_const [OF nat_K [OF m]] FN_const [OF gO] FN_const [OF hO])
    qed
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> ?R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n))))" for k g h f
    proof (rule in_R [OF nat_succI [OF k]])
      have gO: "K(g)" and hO: "K(h)" using IntD1 [OF conjunct1 [OF c]] IntD1 [OF conjunct1 [OF conjunct2 [OF c]]] by blast+
      show ft: "f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF conjunct2 [OF c]]])
      have "K(\<lambda>b\<in>succ(k)\<rightarrow>\<omega>. nat_rec(b`k, g`(\<lambda>i\<in>k. b`i), \<lambda>n r. h`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r)))"
        unfolding snoc_def by (rule N_by, intro closure FN_rec_nat FN_const [OF K_tuple_space [OF nat_succI [OF k]]]
            FN_const [OF nat_K [OF k]] FN_const [OF gO] FN_const [OF hO])
      then show "K(f)" unfolding rec_explicit [OF ft conjunct2 [OF conjunct2 [OF conjunct2 [OF c]]], symmetric] .
    qed
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0))" for k g f
    proof (rule in_R [OF k])
      have gO: "K(g)" using IntD1 [OF conjunct1 [OF c]] by blast
      show ft: "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF c]])
      have "K(\<lambda>a\<in>k\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> g`snoc(k,a,n) = 0)"
        unfolding snoc_def by (rule N_by, intro closure FN_const [OF K_tuple_space [OF k]] FN_const [OF nat_K [OF k]] FN_const [OF gO])
      then show "K(f)" unfolding min_explicit [OF ft conjunct2 [OF conjunct2 [OF c]], symmetric] .
    qed
  qed
  then have "f \<in> ?R" using f unfolding recursive_in_def by blast
  then show ?thesis by blast
qed

lemma K_recursive_tree: assumes yy: "K(y)" and y: "y \<in> \<omega> \<rightarrow> \<omega>" and T: "recursive_tree(y,T)" shows "K(T)"
proof -
  let ?A = "{seq_code(s). s \<in> T}"
  let ?c = "\<lambda>a\<in>1\<rightarrow>\<omega>. if a`0 \<in> ?A then 1 else 0"
  have t: "T \<subseteq> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)" and A: "?A \<subseteq> \<omega>" and c: "recursive_in({y},1,?c)"
    using T unfolding recursive_tree_def tree_on_omega_def recursive_set_def by blast+
  have v: "?c`(\<lambda>i\<in>1. n) = 1 \<longleftrightarrow> n \<in> ?A" if n: "n \<in> \<omega>" for n
  proof -
    have "(\<lambda>i\<in>1. n) \<in> 1 \<rightarrow> \<omega>" using n by (intro lam_type)
    then have "?c`(\<lambda>i\<in>1. n) = (if n \<in> ?A then 1 else 0)" by simp
    then show ?thesis by simp
  qed
  have "T = {s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). ?c`(\<lambda>i\<in>1. seq_code(s)) = 1}"
  proof (rule equality_iffI)
    fix s
    show "s \<in> T \<longleftrightarrow> s \<in> {s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). ?c`(\<lambda>i\<in>1. seq_code(s)) = 1}"
    proof
      assume s: "s \<in> T"
      then have sA: "seq_code(s) \<in> ?A" by blast
      then have "?c`(\<lambda>i\<in>1. seq_code(s)) = 1" using v [OF subsetD [OF A sA]] by blast
      then show "s \<in> {s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). ?c`(\<lambda>i\<in>1. seq_code(s)) = 1}" using s t by blast
    next
      assume "s \<in> {s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). ?c`(\<lambda>i\<in>1. seq_code(s)) = 1}"
      then obtain k where k: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" and e: "?c`(\<lambda>i\<in>1. seq_code(s)) = 1" by blast
      have "seq_code(s) \<in> \<omega>" unfolding seq_code [OF k(2)] using k(1) by simp
      then have "seq_code(s) \<in> ?A" using v e by blast
      then obtain u where u: "u \<in> T" "seq_code(s) = seq_code(u)" by blast
      obtain m where m: "m \<in> \<omega>" "u \<in> m \<rightarrow> \<omega>" using u(1) t by blast
      have "s = u" by (rule seq_code_inj [OF k m u(2)])
      then show "s \<in> T" using u(1) by simp
    qed
  qed
  also have "K(\<dots>)"
    by (rule N_by, intro closure FN_seq_code FN_const [OF K_finite_tuples] FN_const [OF K_recursive_in [OF yy y c]])
  finally show ?thesis .
qed

section \<open>The leftmost branch\<close>

lemma FN_path_entry:
  assumes q: "FNK(N,K,Q)" and x: "FNK(N,K,X)"
  shows "FNK(N,K, \<lambda>e. path_entry(Q(e),X(e)))"
proof (rule FN_app2 [of "\<lambda>k Q. path_entry(Q,k)", OF _ x q])
  show "FNK(N,K, \<lambda>d. path_entry(snd(d),fst(d)))"
    by (rule eps_recursion [of "\<lambda>k g Q. \<mu> c. cons(\<langle>k,c\<rangle>,g) \<in> Q" "\<lambda>k Q. path_entry(Q,k)"],
      intro closure, rule path_entry_eq)
qed

lemma K_tree_branch: assumes B: "K(\<omega> \<rightarrow> \<omega>)" and t: "K(T)" shows "K(tree_branch(T))"
  unfolding tree_branch_def path_def seg_def
  by (rule N_by, intro closure FN_path_entry FN_const [OF B] FN_const [OF t])

lemma K_recursive_tree_branch:
  assumes B: "K(\<omega> \<rightarrow> \<omega>)" and yy: "K(y)" and y: "y \<in> \<omega> \<rightarrow> \<omega>" and t: "recursive_tree(y,T)"
  shows "K(tree_branch(T))"
  by (rule K_tree_branch [OF B K_recursive_tree [OF yy y t]])

end

end
