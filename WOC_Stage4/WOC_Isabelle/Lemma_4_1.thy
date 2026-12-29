theory Lemma_4_1
  imports Recursive_In
begin

text \<open>
  Lemma 4.1 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with Well-Ordered Choice"
  (Hexagon 2612.06433).

  Fix a recursive bijection \<open>(i,j) \<mapsto> \<langle>i,j\<rangle>\<close> from \<open>\<omega> \<times> \<omega>\<close> onto \<open>\<omega>\<close>. For a sequence \<open>(d_n)\<close> of functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> let \<open>y_n\<close> be
  the function with \<open>y_n(\<langle>i,j\<rangle>) = d_(n+i)(j)\<close>. There is no such sequence for which, for every \<open>n\<close>, each ill-founded \<open>y_(n+1)\<close>-recursive
  tree on \<open>\<omega>\<close> has a branch \<open>b \<le>\<^sup>* d_n\<close>.

  The proof is the one that the paper gives after Lemma 5.5. The trees \<open>T_r\<close> are defined by recursion on the code of a
  sequence. A test for a pair \<open>j, m\<close> looks at all nodes \<open>t\<close> of \<open>T_(r+1)\<close> of length \<open>m\<close> with \<open>t(i) \<le> d_r(i) + j\<close>. Here such a test is
  carried out for the nodes \<open>t\<close> whose code is less than the length of the given node. So the recursion refers to finitely many
  smaller sequences, and it is recursive in the tail.
\<close>

section \<open>Trees and tails\<close>

text \<open>A tree on \<open>\<omega>\<close> is a set of finite sequences that contains the empty sequence and all initial segments of its members.\<close>

definition tree_on_omega :: "i \<Rightarrow> o"
  where "tree_on_omega(T) \<equiv> T \<subseteq> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>) \<and> 0 \<in> T \<and> (\<forall>s\<in>T. \<forall>m\<in>domain(s). (\<lambda>i\<in>m. s`i) \<in> T)"

text \<open>A tree is ill-founded if the relation "\<open>t\<close> is a proper extension of \<open>s\<close>" on it is not well-founded.\<close>

definition ill_founded :: "i \<Rightarrow> o"
  where "ill_founded(T) \<equiv> \<not> wf({z \<in> T \<times> T. snd(z) \<subseteq> fst(z) \<and> snd(z) \<noteq> fst(z)})"

definition recursive_tree :: "[i,i] \<Rightarrow> o"
  where "recursive_tree(y,T) \<equiv> tree_on_omega(T) \<and> recursive_set({y},{seq_code(s). s \<in> T})"

text \<open>The function \<open>y_n\<close> for the sequence \<open>d\<close> and the bijection \<open>p\<close>\<close>

definition tail_code :: "[i,i,i] \<Rightarrow> i"
  where "tail_code(p,d,n) \<equiv> \<lambda>c\<in>\<omega>. d`(n #+ fst(converse(p)`c))`snd(converse(p)`c)"

lemma tail_code_type: assumes p: "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" and d: "d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" shows "tail_code(p,d,n) \<in> \<omega> \<rightarrow> \<omega>"
  unfolding tail_code_def
proof (rule lam_type)
  fix c assume "c \<in> \<omega>"
  then have "converse(p)`c \<in> \<omega> \<times> \<omega>" by (rule apply_type [OF bij_is_fun [OF bij_converse_bij [OF p]]])
  then have "snd(converse(p)`c) \<in> \<omega>" by (rule snd_type)
  then show "d`(n #+ fst(converse(p)`c))`snd(converse(p)`c) \<in> \<omega>" by (rule apply_type [OF apply_type [OF d add_type]])
qed

lemma tail_code: assumes p: "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" and ij: "i \<in> \<omega>" "j \<in> \<omega>" shows "tail_code(p,d,n)`(p`\<langle>i,j\<rangle>) = d`(n #+ i)`j"
proof -
  have "p`\<langle>i,j\<rangle> \<in> \<omega>" using ij by (intro apply_type [OF bij_is_fun [OF p]]) blast
  moreover have "converse(p)`(p`\<langle>i,j\<rangle>) = \<langle>i,j\<rangle>" using ij by (intro left_inverse_bij [OF p]) blast
  ultimately show ?thesis unfolding tail_code_def by simp
qed

section \<open>The nodes of the trees\<close>

text \<open>The code of \<open>(cfst(b_1), \<dots>, cfst(b_k))\<close>, for the code \<open>u\<close> of \<open>(b_0, \<dots>, b_k)\<close>\<close>

definition shift_code :: "i \<Rightarrow> i"
  where "shift_code(u) \<equiv> nat_rec(pred(code_len(u)), 0, \<lambda>i r. succ(cantor(r,cfst(code_ent(u,succ(i))))))"

lemma REC_shift_code [recs]: "REC(Y,U) \<Longrightarrow> REC(Y,\<lambda>e. shift_code(U(e)))"
proof (rule REC_subst [of _ shift_code])
  show "REC(Y,\<lambda>u. shift_code(u))" unfolding shift_code_def by (rule REC_natrec) (intro recs)+
qed

lemma shift_code_bar:
  assumes k: "k \<in> \<omega>" and b: "\<forall>i\<in>succ(k). b`i \<in> \<omega>" shows "shift_code(bar(b,succ(k))) = bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),k)"
proof -
  let ?u = "bar(b,succ(k))"
  have "nat_rec(n, 0, \<lambda>i r. succ(cantor(r,cfst(code_ent(?u,succ(i)))))) = bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),n)" if "n \<in> \<omega>" "n \<le> k" for n
    using that
  proof (induct n rule: nat_induct)
    case 0 show ?case by (simp add: nat_rec_0)
  next
    case (succ n)
    have n: "n < k" using succ(3) by (rule succ_leE)
    then have "succ(n) \<in> succ(k)" using k by (intro ltD) simp
    then have "code_ent(?u,succ(n)) = b`succ(n)" by (rule code_ent_bar [OF nat_succI [OF k] b])
    then show ?case unfolding nat_rec_succ [OF succ(1)] succ(2) [OF leI [OF n]] bar_succ [OF succ(1)] using succ(1) by simp
  qed
  from this [OF k] show ?thesis unfolding shift_code_def code_len_bar [OF nat_succI [OF k] b] using k by simp
qed

lemma shift_less: "k \<in> \<omega> \<Longrightarrow> (\<forall>i\<in>succ(k). b`i \<in> \<omega>) \<Longrightarrow> bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),k) < bar(b,succ(k))"
proof (induct k rule: nat_induct)
  case 0 show ?case unfolding bar_succ [OF nat_0I] by simp
next
  case (succ k)
  let ?b = "\<lambda>i\<in>\<omega>. cfst(b`succ(i))"
  have "b`succ(k) \<in> \<omega>" using succ(3) by blast
  then have "cfst(b`succ(k)) \<le> b`succ(k)" unfolding cfst_def by (rule diff_le_self)
  then have "?b`k \<le> b`succ(k)" using succ(1) by simp
  moreover have "bar(?b,k) < bar(b,succ(k))" by (rule succ(2)) (use succ(3) in blast)
  ultimately have "cantor(bar(?b,k),?b`k) < cantor(bar(b,succ(k)),b`succ(k))"
    using \<open>b`succ(k) \<in> \<omega>\<close> succ(1) by (intro cantor_less) simp_all
  then show ?case unfolding bar_succ [OF succ(1), of ?b] bar_succ [OF nat_succI [OF succ(1)], of b] by simp
qed

text \<open>
  Let \<open>D(r,i) = d_r(i)\<close>. Whether the sequence with code \<open>u\<close> is a node of \<open>T_r\<close> is decided by \<open>node_test\<close> from a finite set \<open>w\<close>
  that contains the numbers \<open>cantor(t, r+1+t)\<close> for the nodes \<open>t\<close> of \<open>T_(r+1)\<close> with \<open>t < u\<close>.
\<close>

definition node_test :: "[[i,i] \<Rightarrow> i,i,i,i] \<Rightarrow> o"
  where "node_test(D,r,u,w) \<equiv> u = 0 \<or>
    (code_ent(u,0) = 0 \<and> code_mem(cantor(shift_code(u),succ(r) #+ shift_code(u)),w) \<and>
      (\<forall>j\<in>pred(code_len(u)). \<forall>t\<in>pred(code_len(u)).
        code_len(t) = csnd(code_ent(u,succ(j))) \<and> code_mem(cantor(t,succ(r) #+ t),w) \<longrightarrow>
        (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)))"

definition nodes_below :: "[[i,i] \<Rightarrow> i,i] \<Rightarrow> i"
  where "nodes_below(D,n) \<equiv> table(\<lambda>x w. node_test(D,csnd(x) #- cfst(x),cfst(x),w),n)"

definition node :: "[[i,i] \<Rightarrow> i,i,i] \<Rightarrow> o"
  where "node(D,r,u) \<equiv> node_test(D,r,u,nodes_below(D,cantor(u,r #+ u)))"

text \<open>The relation is recursive in every oracle in which \<open>D\<close> is recursive.\<close>

lemma DEC_node_test:
  assumes D: "REC(Y,\<lambda>d. D(cfst(d),csnd(d)))" and R: "REC(Y,R)" and U: "REC(Y,U)" and W: "REC(Y,W)"
  shows "DEC(Y,\<lambda>e. node_test(D,R(e),U(e),W(e)))"
  unfolding node_test_def by (intro recs REC_pair [OF D] REC_subst [OF R] REC_subst [OF U] REC_subst [OF W])

lemma DEC_node:
  assumes D: "REC(Y,\<lambda>d. D(cfst(d),csnd(d)))" and R: "REC(Y,R)" and U: "REC(Y,U)" shows "DEC(Y,\<lambda>e. node(D,R(e),U(e)))"
  unfolding node_def nodes_below_def
  by (intro DEC_node_test [OF D R U] REC_table [where Q = "\<lambda>x w. node_test(D,csnd(x) #- cfst(x),cfst(x),w)"] DEC_node_test [OF D] recs R U)

lemma node_0: "node(D,r,0)"
  unfolding node_def node_test_def by blast

lemma nodes_below_mem:
  assumes n: "n \<in> \<omega>" and r: "r \<in> \<omega>" and t: "t \<in> \<omega>"
  shows "code_mem(cantor(t,r #+ t),nodes_below(D,n)) \<longleftrightarrow> cantor(t,r #+ t) \<in> n \<and> node(D,r,t)"
proof -
  have "(r #+ t) #- t = r" using r by (simp add: diff_add_inverse2)
  then show ?thesis unfolding nodes_below_def table_mem [OF n] node_def using t by simp
qed

lemma query_less: assumes "t < u" "u \<in> \<omega>" "r \<in> \<omega>" shows "cantor(t,succ(r) #+ t) \<in> cantor(u,r #+ u)"
proof (rule ltD, rule cantor_less [OF assms(1) _ assms(2)])
  have "r #+ succ(t) \<le> r #+ u" using assms by (intro add_le_mono succ_leI) simp_all
  then show "succ(r) #+ t \<le> r #+ u" by simp
qed simp

text \<open>The defining property of the trees, in terms of sequences. The variable \<open>t\<close> stands for the code of a sequence.\<close>

lemma node_bar:
  assumes r: "r \<in> \<omega>" and k: "k \<in> \<omega>" and b: "\<forall>i\<in>succ(k). b`i \<in> \<omega>"
  shows "node(D,r,bar(b,succ(k))) \<longleftrightarrow> b`0 = 0 \<and> node(D,succ(r),bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),k)) \<and>
    (\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j))"
proof -
  let ?u = "bar(b,succ(k))" and ?v = "bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),k)"
  let ?w = "nodes_below(D,cantor(?u,r #+ ?u))"
  have u: "?u \<in> \<omega>" "?u \<noteq> 0" using k by (simp_all add: bar_succ)
  have mem: "code_mem(cantor(t,succ(r) #+ t),?w) \<longleftrightarrow> node(D,succ(r),t)" if t: "t \<in> \<omega>" "t < ?u" for t
    unfolding nodes_below_mem [OF cantor_type nat_succI [OF r] t(1)] using query_less [OF t(2) u(1) r] by blast
  have v: "code_mem(cantor(?v,succ(r) #+ ?v),?w) \<longleftrightarrow> node(D,succ(r),?v)" by (rule mem [OF bar_type [OF k] shift_less [OF k b]])
  have "0 \<in> succ(k)" by (rule ltD [OF Ord_0_le [OF nat_into_Ord [OF k]]])
  then have e0: "code_ent(?u,0) = b`0" by (rule code_ent_bar [OF nat_succI [OF k] b])
  have l: "pred(code_len(?u)) = k" unfolding code_len_bar [OF nat_succI [OF k] b] by simp
  have q: "(\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(code_ent(?u,succ(j))) \<and> code_mem(cantor(t,succ(r) #+ t),?w) \<longrightarrow>
        (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)) \<longleftrightarrow>
      (\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j))"
  proof (intro ball_cong refl)
    fix j t assume j: "j \<in> k" and t: "t \<in> k"
    have "succ(j) \<in> succ(k)" using j k by (rule succ_in_succ)
    then have e: "code_ent(?u,succ(j)) = b`succ(j)" by (rule code_ent_bar [OF nat_succI [OF k] b])
    have tw: "t \<in> \<omega>" using t k by (rule Ord_trans [OF _ _ Ord_nat])
    have "t < k" using t k by (blast intro: ltI nat_into_Ord)
    also have "k \<le> succ(k)" using k by simp
    also have "succ(k) \<le> ?u" using nat_succI [OF k] by (rule bar_upper)
    finally have m: "code_mem(cantor(t,succ(r) #+ t),?w) \<longleftrightarrow> node(D,succ(r),t)" by (rule mem [OF tw])
    show "(code_len(t) = csnd(code_ent(?u,succ(j))) \<and> code_mem(cantor(t,succ(r) #+ t),?w) \<longrightarrow>
          (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)) \<longleftrightarrow>
        (code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j))"
      unfolding e m ..
  qed
  have "node(D,r,?u) \<longleftrightarrow> code_ent(?u,0) = 0 \<and> code_mem(cantor(shift_code(?u),succ(r) #+ shift_code(?u)),?w) \<and>
      (\<forall>j\<in>pred(code_len(?u)). \<forall>t\<in>pred(code_len(?u)).
        code_len(t) = csnd(code_ent(?u,succ(j))) \<and> code_mem(cantor(t,succ(r) #+ t),?w) \<longrightarrow>
        (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j))"
    unfolding node_def node_test_def using u(2) by blast
  then show ?thesis unfolding shift_code_bar [OF k b] v e0 l q .
qed

section \<open>Branches\<close>

definition is_branch :: "[[i,i] \<Rightarrow> i,i,i] \<Rightarrow> o"
  where "is_branch(D,r,b) \<equiv> b \<in> \<omega> \<rightarrow> \<omega> \<and> (\<forall>k\<in>\<omega>. node(D,r,bar(b,k)))"

lemma is_branchD: assumes "is_branch(D,r,b)" shows "b \<in> \<omega> \<rightarrow> \<omega>" "k \<in> \<omega> \<Longrightarrow> node(D,r,bar(b,k))"
  using assms unfolding is_branch_def by blast+

lemma is_branchI: "b \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> (\<And>k. k \<in> \<omega> \<Longrightarrow> node(D,r,bar(b,k))) \<Longrightarrow> is_branch(D,r,b)"
  unfolding is_branch_def by blast

lemma down_type: "(\<lambda>i\<in>\<omega>. cfst(b`succ(i))) \<in> \<omega> \<rightarrow> \<omega>"
  by (rule lam_type) simp

text \<open>Initial segments of nodes are nodes.\<close>

lemma node_shorter:
  "k \<in> \<omega> \<Longrightarrow> \<forall>r\<in>\<omega>. \<forall>b. (\<forall>i\<in>succ(k). b`i \<in> \<omega>) \<longrightarrow> node(D,r,bar(b,succ(k))) \<longrightarrow> node(D,r,bar(b,k))"
proof (induct k rule: nat_induct)
  case 0 show ?case using node_0 by simp
next
  case (succ k)
  show ?case
  proof (intro ballI allI impI)
    fix r b assume r: "r \<in> \<omega>" and b: "\<forall>i\<in>succ(succ(k)). b`i \<in> \<omega>" and h: "node(D,r,bar(b,succ(succ(k))))"
    let ?b = "\<lambda>i\<in>\<omega>. cfst(b`succ(i))"
    have b1: "\<forall>i\<in>succ(k). b`i \<in> \<omega>" using b by blast
    have b2: "\<forall>i\<in>succ(k). ?b`i \<in> \<omega>" using apply_type [OF down_type] subsetD [OF nat_subset_omega [OF nat_succI [OF succ(1)]]] by blast
    from h have 1: "b`0 = 0" "node(D,succ(r),bar(?b,succ(k)))"
        "\<forall>j\<in>succ(k). \<forall>t\<in>succ(k). code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)"
      unfolding node_bar [OF r nat_succI [OF succ(1)] b] by blast+
    have "node(D,succ(r),bar(?b,k))" using succ(2) nat_succI [OF r] b2 1(2) by blast
    moreover have "\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)"
    proof (intro ballI)
      fix j t assume "j \<in> k" "t \<in> k"
      then have "j \<in> succ(k)" "t \<in> succ(k)" by blast+
      then show "code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)"
        by (rule 1(3) [THEN bspec, THEN bspec])
    qed
    ultimately show "node(D,r,bar(b,succ(k)))" unfolding node_bar [OF r succ(1) b1] using 1(1) by blast
  qed
qed

lemma node_mono:
  assumes r: "r \<in> \<omega>" and m: "m \<in> \<omega>"
  shows "k \<in> \<omega> \<Longrightarrow> m \<le> k \<Longrightarrow> (\<forall>i\<in>k. b`i \<in> \<omega>) \<Longrightarrow> node(D,r,bar(b,k)) \<Longrightarrow> node(D,r,bar(b,m))"
proof (induct k rule: nat_induct)
  case 0 then show ?case by simp
next
  case (succ k)
  have "m = succ(k) \<or> m \<le> k" using succ(3) by (auto simp: le_iff)
  then show ?case
  proof
    assume "m = succ(k)" then show ?thesis using succ(5) by simp
  next
    assume mk: "m \<le> k"
    have "node(D,r,bar(b,k))" using node_shorter [OF succ(1), of D] r succ(4,5) by blast
    then show ?thesis using succ(4) by (intro succ(2) [OF mk]) blast+
  qed
qed

lemma branch_down:
  assumes r: "r \<in> \<omega>" and b: "is_branch(D,r,b)" shows "is_branch(D,succ(r),\<lambda>i\<in>\<omega>. cfst(b`succ(i)))"
proof (rule is_branchI)
  show "(\<lambda>i\<in>\<omega>. cfst(b`succ(i))) \<in> \<omega> \<rightarrow> \<omega>" by (rule down_type)
  fix k assume k: "k \<in> \<omega>"
  have bt: "b \<in> \<omega> \<rightarrow> \<omega>" and n: "node(D,r,bar(b,succ(k)))" by (rule is_branchD [OF b], rule is_branchD(2) [OF b nat_succI [OF k]])
  have "\<forall>i\<in>succ(k). b`i \<in> \<omega>" using apply_type [OF bt] subsetD [OF nat_subset_omega [OF nat_succI [OF k]]] by blast
  from n [unfolded node_bar [OF r k this]] show "node(D,succ(r),bar(\<lambda>i\<in>\<omega>. cfst(b`succ(i)),k))" by blast
qed

text \<open>If \<open>T_r\<close> has a branch, then no branch \<open>f\<close> of \<open>T_(r+1)\<close> satisfies \<open>f \<le>\<^sup>* d_r\<close>.\<close>

lemma branch_escapes:
  assumes D: "\<And>i. i \<in> \<omega> \<Longrightarrow> D(r,i) \<in> \<omega>" and r: "r \<in> \<omega>" and b: "is_branch(D,r,b)" and f: "is_branch(D,succ(r),f)"
    and m: "m \<in> \<omega>" "\<forall>n\<in>\<omega>. m \<le> n \<longrightarrow> f`n \<le> D(r,n)"
  shows False
proof -
  have bt: "b \<in> \<omega> \<rightarrow> \<omega>" and ft: "f \<in> \<omega> \<rightarrow> \<omega>" by (rule is_branchD(1) [OF b], rule is_branchD(1) [OF f])
  let ?j = "max_upto(f,m)"
  have j: "?j \<in> \<omega>" using ft m(1) by (rule max_upto_type)
  have le: "f`i \<le> D(r,i) #+ ?j" if i: "i \<in> \<omega>" for i
  proof (cases "m \<le> i")
    case True
    then have "f`i \<le> D(r,i)" using m(2) i by blast
    also have "D(r,i) \<le> D(r,i) #+ ?j" by (rule add_le_self [OF D [OF i]])
    finally show ?thesis .
  next
    case False
    then have "i \<le> m" using not_le_iff_lt i m(1) by (blast intro: nat_into_Ord leI)
    then have "f`i \<le> ?j" by (rule max_upto_upper [OF ft _ m(1)])
    also have "?j \<le> D(r,i) #+ ?j" by (rule add_le_self2 [OF j])
    finally show ?thesis .
  qed
  let ?l = "csnd(b`succ(?j))"
  let ?t = "bar(f,?l)"
  have fl: "\<forall>i\<in>?l. f`i \<in> \<omega>" using apply_type [OF ft] subsetD [OF nat_subset_omega [OF csnd_type]] by blast
  have t: "?t \<in> \<omega>" by simp
  let ?k = "succ(?j #+ ?t)"
  have k: "?k \<in> \<omega>" by simp
  have jk: "?j \<in> ?k" "?t \<in> ?k" by (rule ltD [OF add_le_self [OF j]], rule ltD [OF add_le_self2 [OF t]])
  have bk: "\<forall>i\<in>succ(?k). b`i \<in> \<omega>" using apply_type [OF bt] subsetD [OF nat_subset_omega [OF nat_succI [OF k]]] by blast
  have "node(D,r,bar(b,succ(?k)))" by (rule is_branchD(2) [OF b nat_succI [OF k]])
  then have "\<forall>j\<in>?k. \<forall>t\<in>?k. code_len(t) = csnd(b`succ(j)) \<and> node(D,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j)"
    unfolding node_bar [OF r k bk] by (elim conjE)
  from this [THEN bspec, THEN bspec, OF jk]
  have "code_len(?t) = ?l \<and> node(D,succ(r),?t) \<longrightarrow> (\<exists>i\<in>code_len(?t). \<not> code_ent(?t,i) \<le> D(r,i) #+ ?j)" .
  moreover have "node(D,succ(r),?t)" by (rule is_branchD(2) [OF f csnd_type])
  ultimately have "\<exists>i\<in>?l. \<not> code_ent(?t,i) \<le> D(r,i) #+ ?j" unfolding code_len_bar [OF csnd_type fl] by simp
  then obtain i where i: "i \<in> ?l" "\<not> code_ent(?t,i) \<le> D(r,i) #+ ?j" by blast
  have "i \<in> \<omega>" using i(1) by (rule subsetD [OF nat_subset_omega [OF csnd_type]])
  from le [OF this] i(2) show False unfolding code_ent_bar [OF csnd_type fl i(1)] by (rule notE [rotated])
qed

text \<open>Some \<open>T_r\<close> has a branch.\<close>

lemma omitted_level:
  assumes D: "\<And>i. i \<in> \<omega> \<Longrightarrow> D(r,i) \<in> \<omega>" and r: "r \<in> \<omega>" and j: "j \<in> \<omega>" and no: "\<not> (\<exists>f. is_branch(D,succ(r),f))"
  shows "\<exists>m\<in>\<omega>. \<forall>s \<in> m \<rightarrow> \<omega>. node(D,succ(r),bar(s,m)) \<longrightarrow> \<not> (\<forall>i\<in>m. s`i \<le> D(r,i) #+ j)"
proof (rule ccontr)
  assume h: "\<not> (\<exists>m\<in>\<omega>. \<forall>s \<in> m \<rightarrow> \<omega>. node(D,succ(r),bar(s,m)) \<longrightarrow> \<not> (\<forall>i\<in>m. s`i \<le> D(r,i) #+ j))"
  let ?U = "\<lambda>k. {s \<in> k \<rightarrow> \<omega>. node(D,succ(r),bar(s,k)) \<and> (\<forall>i\<in>k. s`i \<le> D(r,i) #+ j)}"
  have "\<exists>f \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. seg(f,k) \<in> ?U(k)"
  proof (rule bounded_tree_has_branch [where g = "\<lambda>i\<in>\<omega>. D(r,i) #+ j"])
    show "s \<in> k \<rightarrow> \<omega>" if "s \<in> ?U(k)" for k s using that by blast
    show "seg(s,m) \<in> ?U(m)" if k: "k \<in> \<omega>" and s: "s \<in> ?U(k)" and mk: "m \<le> k" for k m s
    proof -
      have m: "m \<in> \<omega>" using mk k by (rule le_in_nat)
      have sub: "m \<subseteq> k" using mk by (rule le_imp_subset)
      have st: "s \<in> k \<rightarrow> \<omega>" and sn: "node(D,succ(r),bar(s,k))" and sb: "\<forall>i\<in>k. s`i \<le> D(r,i) #+ j" using s by blast+
      have "node(D,succ(r),bar(s,m))"
        by (rule node_mono [OF nat_succI [OF r] m k mk _ sn]) (use apply_type [OF st] in blast)
      moreover have "bar(seg(s,m),m) = bar(s,m)" using m by (rule bar_cong) (rule seg_apply)
      moreover have "\<forall>i\<in>m. seg(s,m)`i \<le> D(r,i) #+ j" using sb sub by simp blast
      ultimately show ?thesis using seg_type [OF st sub] by simp
    qed
    show "s`i \<le> (\<lambda>i\<in>\<omega>. D(r,i) #+ j)`i" if "k \<in> \<omega>" "s \<in> ?U(k)" "i \<in> k" for k s i
      using that subsetD [OF nat_subset_omega [OF that(1)] that(3)] by simp
    show "(\<lambda>i\<in>\<omega>. D(r,i) #+ j) \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
    show "?U(k) \<noteq> 0" if "k \<in> \<omega>" for k using h that by blast
  qed
  then obtain f where f: "f \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(f,k) \<in> ?U(k)" by blast
  have "node(D,succ(r),bar(f,k))" if k: "k \<in> \<omega>" for k
  proof -
    have "bar(seg(f,k),k) = bar(f,k)" using k by (rule bar_cong) (rule seg_apply)
    moreover have "node(D,succ(r),bar(seg(f,k),k))" using f(2) k by blast
    ultimately show ?thesis by simp
  qed
  with f(1) have "is_branch(D,succ(r),f)" by (rule is_branchI)
  with no show False by blast
qed

lemma some_branch:
  assumes D: "\<And>r i. r \<in> \<omega> \<Longrightarrow> i \<in> \<omega> \<Longrightarrow> D(r,i) \<in> \<omega>" shows "\<exists>r\<in>\<omega>. \<exists>b. is_branch(D,r,b)"
proof (rule ccontr)
  assume no: "\<not> (\<exists>r\<in>\<omega>. \<exists>b. is_branch(D,r,b))"
  let ?P = "\<lambda>r j m. m \<in> \<omega> \<and> (\<forall>s \<in> m \<rightarrow> \<omega>. node(D,succ(r),bar(s,m)) \<longrightarrow> \<not> (\<forall>i\<in>m. s`i \<le> D(r,i) #+ j))"
  let ?M = "\<lambda>r j. \<mu> m. ?P(r,j,m)"
  have M: "?P(r,j,?M(r,j))" if r: "r \<in> \<omega>" and j: "j \<in> \<omega>" for r j
  proof -
    have "\<not> (\<exists>f. is_branch(D,succ(r),f))" using no nat_succI [OF r] by blast
    from omitted_level [OF D [OF r] r j this] obtain m where "?P(r,j,m)" by blast
    then show ?thesis by (intro LeastI [of "?P(r,j)" m]) (blast intro: nat_into_Ord)+
  qed
  let ?C = "\<lambda>i. nat_rec(i, \<lambda>r\<in>\<omega>. 0, \<lambda>i f. \<lambda>r\<in>\<omega>. cantor(f`succ(r),?M(r,i)))"
  have C0: "?C(0)`r = 0" if "r \<in> \<omega>" for r using that by (simp add: nat_rec_0)
  have Cs: "?C(succ(i))`r = cantor(?C(i)`succ(r),?M(r,i))" if "r \<in> \<omega>" "i \<in> \<omega>" for r i
    unfolding nat_rec_succ [OF that(2)] using that(1) by simp
  have Cw: "?C(i)`r \<in> \<omega>" if r: "r \<in> \<omega>" and i: "i \<in> \<omega>" for r i
  proof -
    from i have "i = 0 \<or> (\<exists>j\<in>\<omega>. i = succ(j))" by (rule natE) simp_all
    then show ?thesis using C0 [OF r] Cs [OF r] by auto
  qed
  let ?c = "\<lambda>r. \<lambda>i\<in>\<omega>. ?C(i)`r"
  have ct: "?c(r) \<in> \<omega> \<rightarrow> \<omega>" if "r \<in> \<omega>" for r using Cw [OF that] by (rule lam_type)
  have down: "(\<lambda>i\<in>\<omega>. cfst(?c(r)`succ(i))) = ?c(succ(r))" if r: "r \<in> \<omega>" for r
  proof (rule lam_cong [OF refl])
    fix i assume i: "i \<in> \<omega>"
    then have "?c(r)`succ(i) = cantor(?C(i)`succ(r),?M(r,i))" using Cs [OF r i] by simp
    then show "cfst(?c(r)`succ(i)) = ?C(i)`succ(r)" using Cw [OF nat_succI [OF r] i] M [OF r i] by simp
  qed
  have "\<forall>r\<in>\<omega>. node(D,r,bar(?c(r),k))" if "k \<in> \<omega>" for k using that
  proof (induct k rule: nat_induct)
    case 0 show ?case using node_0 by simp
  next
    case (succ k)
    show ?case
    proof
      fix r assume r: "r \<in> \<omega>"
      have cw: "\<forall>i\<in>succ(k). ?c(r)`i \<in> \<omega>"
        using apply_type [OF ct [OF r]] subsetD [OF nat_subset_omega [OF nat_succI [OF succ(1)]]] by blast
      have t: "\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(r,i) #+ j"
        if j: "j \<in> k" and tk: "t \<in> k" and h: "code_len(t) = csnd(?c(r)`succ(j)) \<and> node(D,succ(r),t)" for j t
      proof -
        have jw: "j \<in> \<omega>" and tw: "t \<in> \<omega>" using j tk subsetD [OF nat_subset_omega [OF succ(1)]] by blast+
        have "?c(r)`succ(j) = cantor(?C(j)`succ(r),?M(r,j))" using Cs [OF r jw] jw by simp
        then have "csnd(?c(r)`succ(j)) = ?M(r,j)" using Cw [OF nat_succI [OF r] jw] M [OF r jw] by simp
        with h have l: "code_len(t) = ?M(r,j)" and n: "node(D,succ(r),t)" by simp_all
        from decode [OF tw] obtain l s where s: "l \<in> \<omega>" "s \<in> l \<rightarrow> \<omega>" "t = bar(s,l)" by blast
        have sw: "\<forall>i\<in>l. s`i \<in> \<omega>" using apply_type [OF s(2)] by blast
        have ll: "code_len(t) = l" unfolding s(3) by (rule code_len_bar [OF s(1) sw])
        with l have "l = ?M(r,j)" by simp
        with M [OF r jw] have "?P(r,j,l)" by simp
        then have "\<not> (\<forall>i\<in>l. s`i \<le> D(r,i) #+ j)" using s(2) n unfolding s(3) by blast
        then obtain i where i: "i \<in> l" "\<not> s`i \<le> D(r,i) #+ j" by blast
        have "code_ent(t,i) = s`i" unfolding s(3) by (rule code_ent_bar [OF s(1) sw i(1)])
        then show ?thesis unfolding ll using i by (intro bexI [of _ i]) simp_all
      qed
      have "?c(r)`0 = 0" using C0 [OF r] by simp
      moreover have "node(D,succ(r),bar(?c(succ(r)),k))" using succ(2) nat_succI [OF r] by blast
      ultimately show "node(D,r,bar(?c(r),succ(k)))" unfolding node_bar [OF r succ(1) cw] down [OF r] using t by blast
    qed
  qed
  then have "node(D,0,bar(?c(0),k))" if "k \<in> \<omega>" for k using that nat_0I by blast
  with ct [OF nat_0I] have "is_branch(D,0,?c(0))" by (rule is_branchI)
  with no show False by blast
qed

section \<open>The trees for a tail of the sequence\<close>

lemma node_shift:
  assumes E: "\<And>r i. r \<in> \<omega> \<Longrightarrow> i \<in> \<omega> \<Longrightarrow> E(r,i) = D(n #+ r,i)" and n: "n \<in> \<omega>"
  shows "u \<in> \<omega> \<Longrightarrow> \<forall>r\<in>\<omega>. node(E,r,u) \<longleftrightarrow> node(D,n #+ r,u)"
proof (induct u rule: complete_induct_rule)
  case (less u)
  show ?case
  proof
    fix r assume r: "r \<in> \<omega>"
    from decode [OF less(1)] obtain l s where s: "l \<in> \<omega>" "s \<in> l \<rightarrow> \<omega>" "u = bar(s,l)" by blast
    have "l = 0 \<or> (\<exists>k\<in>\<omega>. l = succ(k))" using s(1) by (rule natE) simp_all
    then show "node(E,r,u) \<longleftrightarrow> node(D,n #+ r,u)"
    proof
      assume "l = 0" then show ?thesis unfolding s(3) using node_0 by simp
    next
      assume "\<exists>k\<in>\<omega>. l = succ(k)"
      then obtain k where k: "k \<in> \<omega>" "l = succ(k)" by blast
      have b: "\<forall>i\<in>succ(k). s`i \<in> \<omega>" using apply_type [OF s(2)] unfolding k(2) by blast
      let ?v = "bar(\<lambda>i\<in>\<omega>. cfst(s`succ(i)),k)"
      have v: "?v \<in> u" unfolding s(3) k(2) by (rule ltD [OF shift_less [OF k(1) b]])
      have ih: "node(E,succ(r),t) \<longleftrightarrow> node(D,succ(n #+ r),t)" if t: "t \<in> u" for t
        using bspec [OF less(2) [OF t] nat_succI [OF r]] by simp
      have q: "(\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(s`succ(j)) \<and> node(E,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> E(r,i) #+ j)) \<longleftrightarrow>
          (\<forall>j\<in>k. \<forall>t\<in>k. code_len(t) = csnd(s`succ(j)) \<and> node(D,succ(n #+ r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(n #+ r,i) #+ j))"
      proof (intro ball_cong refl)
        fix j t assume j: "j \<in> k" and t: "t \<in> k"
        have tw: "t \<in> \<omega>" using t k(1) by (rule Ord_trans [OF _ _ Ord_nat])
        have "t < k" using t k(1) by (blast intro: ltI nat_into_Ord)
        also have "k \<le> succ(k)" using k(1) by simp
        also have "succ(k) \<le> bar(s,succ(k))" using nat_succI [OF k(1)] by (rule bar_upper)
        finally have tu: "t \<in> u" unfolding s(3) k(2) by (rule ltD)
        have lw: "code_len(t) \<in> \<omega>" by (rule REC_type [OF REC_code_len [OF REC_id] tw])
        have "(\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> E(r,i) #+ j) \<longleftrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(n #+ r,i) #+ j)"
        proof (rule bex_cong [OF refl])
          fix i assume "i \<in> code_len(t)"
          then have iw: "i \<in> \<omega>" by (rule subsetD [OF nat_subset_omega [OF lw]])
          show "\<not> code_ent(t,i) \<le> E(r,i) #+ j \<longleftrightarrow> \<not> code_ent(t,i) \<le> D(n #+ r,i) #+ j" unfolding E [OF r iw] ..
        qed
        then show "(code_len(t) = csnd(s`succ(j)) \<and> node(E,succ(r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> E(r,i) #+ j)) \<longleftrightarrow>
            (code_len(t) = csnd(s`succ(j)) \<and> node(D,succ(n #+ r),t) \<longrightarrow> (\<exists>i\<in>code_len(t). \<not> code_ent(t,i) \<le> D(n #+ r,i) #+ j))"
          unfolding ih [OF tu] by blast
      qed
      show ?thesis unfolding s(3) k(2) node_bar [OF r k(1) b] node_bar [OF add_type k(1) b] ih [OF v] q ..
    qed
  qed
qed

section \<open>Lemma 4.1\<close>

text \<open>A tree with an infinite branch is ill-founded.\<close>

lemma branch_ill_founded: assumes b: "b \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(b,k) \<in> T" shows "ill_founded(T)"
  unfolding ill_founded_def
proof
  let ?R = "{z \<in> T \<times> T. snd(z) \<subseteq> fst(z) \<and> snd(z) \<noteq> fst(z)}" and ?Z = "{seg(b,k). k \<in> \<omega>}"
  assume "wf(?R)"
  then have "?Z = 0 \<or> (\<exists>x\<in>?Z. \<forall>y. \<langle>y,x\<rangle> \<in> ?R \<longrightarrow> y \<notin> ?Z)" unfolding wf_def by (rule spec)
  moreover have "seg(b,0) \<in> ?Z" using nat_0I by (rule RepFunI)
  ultimately obtain k where k: "k \<in> \<omega>" and no: "\<forall>y. \<langle>y,seg(b,k)\<rangle> \<in> ?R \<longrightarrow> y \<notin> ?Z" by blast
  have "seg(b,k) \<subseteq> seg(b,succ(k))" unfolding seg_succ by blast
  moreover have "seg(b,k) \<noteq> seg(b,succ(k))"
  proof
    assume e: "seg(b,k) = seg(b,succ(k))"
    have "\<langle>k,b`k\<rangle> \<in> seg(b,succ(k))" unfolding seg_succ by blast
    then have "\<langle>k,b`k\<rangle> \<in> seg(b,k)" unfolding e .
    then have "k \<in> k" unfolding seg_def by (blast elim: lamE)
    then show False by (rule mem_irrefl)
  qed
  ultimately have "\<langle>seg(b,succ(k)),seg(b,k)\<rangle> \<in> ?R" using b(2) k by simp
  with no have "seg(b,succ(k)) \<notin> ?Z" by blast
  then show False using nat_succI [OF k] by blast
qed

lemma not_wf: assumes n: "\<not> wf(r)" shows "\<exists>Z. Z \<noteq> 0 \<and> (\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle> \<in> r)"
proof (rule ccontr)
  assume h: "\<not> (\<exists>Z. Z \<noteq> 0 \<and> (\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle> \<in> r))"
  have "Z = 0 \<or> (\<exists>x\<in>Z. \<forall>y. \<langle>y,x\<rangle> \<in> r \<longrightarrow> y \<notin> Z)" for Z
  proof (cases "Z = 0")
    case False
    then have "\<not> (\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle> \<in> r)" using h by blast
    then show ?thesis by blast
  qed simp
  then have "wf(r)" unfolding wf_def by blast
  with n show False ..
qed

text \<open>As the paper remarks, in ZF a tree on \<open>\<omega>\<close> is ill-founded if and only if it has an infinite branch.\<close>

lemma ill_founded_iff_branch:
  assumes T: "tree_on_omega(T)" shows "ill_founded(T) \<longleftrightarrow> (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T)"
proof
  assume "\<exists>b \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T"
  then obtain b where "b \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(b,k) \<in> T" unfolding seg_def by blast
  then show "ill_founded(T)" by (rule branch_ill_founded)
next
  let ?R = "{z \<in> T \<times> T. snd(z) \<subseteq> fst(z) \<and> snd(z) \<noteq> fst(z)}"
  assume "ill_founded(T)"
  from not_wf [OF this [unfolded ill_founded_def]] obtain Z where Z0: "Z \<noteq> 0" and ZR: "\<forall>x\<in>Z. \<exists>y\<in>Z. \<langle>y,x\<rangle> \<in> ?R" by (elim exE conjE)
  have Z: "\<exists>w\<in>Z. x \<subseteq> w \<and> x \<noteq> w \<and> w \<in> T \<and> x \<in> T" if x: "x \<in> Z" for x
  proof -
    from bspec [OF ZR x] obtain w where w: "w \<in> Z" "\<langle>w,x\<rangle> \<in> ?R" by (rule bexE)
    then have "w \<in> T" "x \<in> T" "x \<subseteq> w" "x \<noteq> w" by simp_all
    then show ?thesis using w(1) by blast
  qed
  have sub: "T \<subseteq> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)" and T0: "0 \<in> T" and closed: "\<And>s m. s \<in> T \<Longrightarrow> m \<in> domain(s) \<Longrightarrow> seg(s,m) \<in> T"
    using T unfolding tree_on_omega_def seg_def by blast+
  txt \<open>\<open>Q\<close> is the set of all nodes that are included in a member of \<open>Z\<close>.\<close>
  let ?Q = "{s \<in> T. \<exists>z\<in>Z \<inter> T. s \<subseteq> z}"
  have ZT: "Z \<subseteq> T" using Z by blast
  have Q0: "0 \<in> ?Q" using Z0 ZT T0 by blast
  have ext: "\<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>,s) \<in> ?Q" if k: "k \<in> \<omega>" and s: "s \<in> ?Q" and sk: "s \<in> k \<rightarrow> \<omega>" for k s
  proof -
    from s obtain z where z: "z \<in> Z" "s \<subseteq> z" by blast
    from Z [OF z(1)] obtain w where w: "w \<in> Z" "z \<subseteq> w" "z \<noteq> w" by blast
    have sw: "s \<subseteq> w" "s \<noteq> w" using z(2) w(2,3) by blast+
    obtain l where l: "l \<in> \<omega>" "w \<in> l \<rightarrow> \<omega>" using w(1) ZT sub by blast
    have "domain(s) \<subseteq> domain(w)" using sw(1) by blast
    then have kl0: "k \<subseteq> l" unfolding domain_of_fun [OF sk] domain_of_fun [OF l(2)] .
    have "k \<noteq> l"
    proof
      assume kl: "k = l"
      have "s`i = w`i" if i: "i \<in> k" for i
      proof -
        have "\<langle>i,s`i\<rangle> \<in> w" by (rule subsetD [OF sw(1) apply_Pair [OF sk i]])
        from apply_equality [OF this l(2)] show ?thesis by simp
      qed
      then have "s = w" by (rule fun_extension [OF sk l(2) [folded kl]])
      with sw(2) show False ..
    qed
    moreover have "k \<le> l" by (rule subset_imp_le [OF kl0 nat_into_Ord [OF l(1)] nat_into_Ord [OF k]])
    ultimately have "k < l" by (auto simp: le_iff)
    then have kl: "k \<in> l" by (rule ltD)
    have c: "w`k \<in> \<omega>" using l(2) kl by (rule apply_type)
    have "seg(w,k) = s"
    proof (rule fun_extension [OF seg_type [OF l(2) kl0] sk])
      fix i assume i: "i \<in> k"
      have "\<langle>i,s`i\<rangle> \<in> w" by (rule subsetD [OF sw(1) apply_Pair [OF sk i]])
      from apply_equality [OF this l(2)] show "seg(w,k)`i = s`i" using i by simp
    qed
    then have e: "seg(w,succ(k)) = cons(\<langle>k,w`k\<rangle>,s)" unfolding seg_succ by simp
    have wT: "w \<in> T" by (rule subsetD [OF ZT w(1)])
    have "seg(w,succ(k)) \<in> T"
    proof (cases "succ(k) = l")
      case True
      then have "seg(w,succ(k)) = w" using seg_self [OF l(2)] by simp
      then show ?thesis using wT by simp
    next
      case False
      have "succ(k) \<le> l" using \<open>k < l\<close> by (rule succ_leI)
      then have "succ(k) \<in> l" using False by (auto simp: le_iff intro: ltD)
      then show ?thesis using domain_of_fun [OF l(2)] by (intro closed [OF wT]) simp
    qed
    moreover have "cons(\<langle>k,w`k\<rangle>,s) \<subseteq> w" using sw(1) apply_Pair [OF l(2) kl] by blast
    ultimately have "cons(\<langle>k,w`k\<rangle>,s) \<in> ?Q" unfolding e using w(1) wT by blast
    then show ?thesis using c by blast
  qed
  have "path(?Q) \<in> \<omega> \<rightarrow> \<omega>" using Q0 ext by (rule path_props(1))
  moreover have "seg(path(?Q),k) \<in> ?Q" if "k \<in> \<omega>" for k using Q0 ext that by (rule path_props(2))
  ultimately show "\<exists>b \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T" unfolding seg_def by blast
qed

theorem Lemma_4_1:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" and rp: "recursive_in(0,2,\<lambda>a\<in>2\<rightarrow>\<omega>. p`\<langle>a`0,a`1\<rangle>)"
  shows "\<not> (\<exists>d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(p,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
    (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n))"
proof
  assume "\<exists>d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(p,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
    (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n)"
  then obtain d where d: "d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    and h: "\<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(p,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
      (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n)" by blast
  let ?D = "\<lambda>r i. d`r`i"
  have D: "?D(r,i) \<in> \<omega>" if "r \<in> \<omega>" "i \<in> \<omega>" for r i using that by (intro apply_type [OF apply_type [OF d]])
  from some_branch [of ?D, OF D] obtain n b where n: "n \<in> \<omega>" and b: "is_branch(?D,n,b)" by blast
  let ?y = "tail_code(p,d,succ(n))"
  let ?E = "\<lambda>r i. ?y`(p`\<langle>r,i\<rangle>)"
  have y: "?y \<in> \<omega> \<rightarrow> \<omega>" using p d by (rule tail_code_type)
  have E: "?E(r,i) = ?D(succ(n) #+ r,i)" if "r \<in> \<omega>" "i \<in> \<omega>" for r i using p that by (rule tail_code)
  have shift: "node(?E,0,u) \<longleftrightarrow> node(?D,succ(n),u)" if u: "u \<in> \<omega>" for u
    using bspec [OF node_shift [of ?E ?D, OF E nat_succI [OF n] u] nat_0I] n by simp
  let ?T = "{s \<in> \<Union>k\<in>\<omega>. k \<rightarrow> \<omega>. node(?E,0,seq_code(s))}"
  have mem: "s \<in> ?T \<longleftrightarrow> node(?E,0,bar(s,k))" if "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" for s k
    unfolding seq_code [OF that(2), symmetric] using that by blast
  have segs: "seg(c,k) \<in> ?T \<longleftrightarrow> node(?E,0,bar(c,k))" if c: "c \<in> \<omega> \<rightarrow> \<omega>" and k: "k \<in> \<omega>" for c k
  proof -
    have "bar(seg(c,k),k) = bar(c,k)" using k by (rule bar_cong) (rule seg_apply)
    then show ?thesis using mem [OF k seg_type [OF c nat_subset_omega [OF k]]] by simp
  qed
  have tree: "tree_on_omega(?T)" unfolding tree_on_omega_def
  proof (intro conjI ballI)
    show "?T \<subseteq> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>)" by blast
    show "0 \<in> ?T" using mem [OF nat_0I, of 0] node_0 by simp
    fix s m assume s: "s \<in> ?T" and m: "m \<in> domain(s)"
    from s obtain k where k: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" by blast
    have mk: "m \<in> k" using m k(2) by (simp add: domain_of_fun)
    have mw: "m \<in> \<omega>" using mk k(1) by (rule Ord_trans [OF _ _ Ord_nat])
    have le: "m \<le> k" using mk k(1) by (blast intro: leI ltI nat_into_Ord)
    have "node(?E,0,bar(s,k))" using s unfolding mem [OF k] .
    then have "node(?E,0,bar(s,m))"
      by (intro node_mono [OF nat_0I mw k(1) le]) (use apply_type [OF k(2)] in blast)+
    moreover have "bar(seg(s,m),m) = bar(s,m)" using mw by (rule bar_cong) (rule seg_apply)
    ultimately have "seg(s,m) \<in> ?T" using mem [OF mw seg_type [OF k(2) le_imp_subset [OF le]]] by simp
    then show "(\<lambda>i\<in>m. s`i) \<in> ?T" unfolding seg_def .
  qed
  have codes: "{seq_code(s). s \<in> ?T} = {u\<in>\<omega>. node(?E,0,u)}"
  proof (rule equality_iffI)
    fix u
    show "u \<in> {seq_code(s). s \<in> ?T} \<longleftrightarrow> u \<in> {u\<in>\<omega>. node(?E,0,u)}"
    proof
      assume "u \<in> {seq_code(s). s \<in> ?T}"
      then obtain s where s: "s \<in> ?T" "u = seq_code(s)" by blast
      from s(1) obtain k where k: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" by blast
      have "u \<in> \<omega>" unfolding s(2) seq_code [OF k(2)] using k(1) by simp
      then show "u \<in> {u\<in>\<omega>. node(?E,0,u)}" using s by blast
    next
      assume u: "u \<in> {u\<in>\<omega>. node(?E,0,u)}"
      then obtain k s where s: "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" "u = bar(s,k)" using decode [of u] by blast
      have "s \<in> ?T" unfolding mem [OF s(1,2)] using u unfolding s(3) by blast
      then show "u \<in> {seq_code(s). s \<in> ?T}" unfolding s(3) seq_code [OF s(2), symmetric] by blast
    qed
  qed
  have "RK({?y},2,\<lambda>a. p`\<langle>a`0,a`1\<rangle>)" unfolding RK_def using rp by (rule recursive_in_any)
  then have "REC({?y},\<lambda>e. ?E(cfst(e),csnd(e)))"
    by (intro REC_oracle [OF singletonI y] REC_app2 [where G = "\<lambda>x z. p`\<langle>x,z\<rangle>"] recs)
  then have "DEC({?y},\<lambda>u. node(?E,0,u))" by (rule DEC_node [of _ ?E]) (rule recs)+
  then have "recursive_tree(?y,?T)" unfolding recursive_tree_def codes using tree by (blast intro: recursive_set_I)
  moreover
  let ?c = "\<lambda>i\<in>\<omega>. cfst(b`succ(i))"
  have c: "is_branch(?D,succ(n),?c)" using n b by (rule branch_down)
  have "seg(?c,k) \<in> ?T" if "k \<in> \<omega>" for k
    unfolding segs [OF is_branchD(1) [OF c] that] shift [OF bar_type [OF that]] by (rule is_branchD(2) [OF c that])
  then have "ill_founded(?T)" by (intro branch_ill_founded [OF is_branchD(1) [OF c]] ballI)
  ultimately have "\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> ?T) \<and> b \<le>\<^sup>* d`n" using h n by blast
  then obtain f where f: "f \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. f`i) \<in> ?T" "f \<le>\<^sup>* d`n" by blast
  have "is_branch(?D,succ(n),f)"
  proof (rule is_branchI [OF f(1)])
    fix k assume k: "k \<in> \<omega>"
    have "seg(f,k) \<in> ?T" unfolding seg_def using f(2) k by blast
    then show "node(?D,succ(n),bar(f,k))" unfolding segs [OF f(1) k] shift [OF bar_type [OF k]] .
  qed
  from f(3) obtain m where "m \<in> \<omega>" "\<forall>i\<in>\<omega>. m \<le> i \<longrightarrow> f`i \<le> ?D(n,i)" unfolding eventually_le_def by blast
  from branch_escapes [of ?D, OF D [OF n] n b \<open>is_branch(?D,succ(n),f)\<close> this] show False .
qed

end
