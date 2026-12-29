theory Section_4
  imports Theorem_5_3 Lemma_4_1
begin

text \<open>
  Proposition 4.2 and Corollary 4.3 of Mitchell Spector, "The Incompatibility of Infinite-Exponent
  Partition Relations with Well-Ordered Choice" (Hexagon 2612.06433), and the first proof of Theorem A.

  The proof of Proposition 4.2 is the paper's proof, by means of Lemma 4.1. A function that is recursive in \<open>y\<close> is ordinal
  definable from \<open>y\<close>. So a tree that is recursive in \<open>y\<close> is ordinal definable from \<open>y\<close>, and if it is ill-founded, so is its
  leftmost branch. Every step is proved, and the theories imported do not include the axiom of choice.
\<close>

section \<open>Definability of the notions in Lemma 4.1\<close>

lemma DEF_eventually_le [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. A(e) \<le>\<^sup>* B(e)]"
  by (rule DEF_comp2 [of eventually_le], unfold eventually_le_def, intro defn)

lemma FUN_sh [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. sh(A(e))]"
  by (rule FUN_comp1 [of sh], unfold sh_def, intro defn)

lemma FUN_seg [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. seg(A(e), B(e))]"
  by (rule FUN_comp2 [of seg], unfold seg_def, intro defn)

lemma FUN_path [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. path(A(e))]"
  by (rule FUN_comp1 [of path], unfold path_def path_entry_def, intro defn)

lemma FUN_snoc [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. snoc(A(e), B(e), C(e))]"
  unfolding snoc_def by (intro defn)

lemma FUN_tri [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. tri(A(e))]"
  by (rule FUN_comp1 [of tri], unfold tri_def, intro defn)

lemma FUN_cantor [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. cantor(A(e), B(e))]"
  unfolding cantor_def by (intro defn)

lemma FUN_seq_code [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. seq_code(A(e))]"
  by (rule FUN_comp1 [of seq_code], unfold seq_code_def bar_def, intro defn)

lemma FUN_cantor_map [defn]: "FUN[\<lambda>e. cantor_map]"
  unfolding cantor_map_def by (intro defn)

lemma FUN_tail_code [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. tail_code(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of tail_code], unfold tail_code_def, intro defn)

section \<open>Functions and trees that are recursive in an oracle are ordinal definable from it\<close>

lemma finite_sequence_OD: "m \<in> \<omega> \<Longrightarrow> \<forall>i\<in>m. OD([y],h`i) \<Longrightarrow> OD([y],\<lambda>i\<in>m. h`i)"
proof (induct m rule: nat_induct)
  case 0
  have "OD([y],0)" by (rule OD_ordinal) simp
  then show ?case by simp
next
  case (succ m)
  have e: "(\<lambda>i\<in>succ(m). h`i) = cons(\<langle>m,h`m\<rangle>,\<lambda>i\<in>m. h`i)" using seg_succ [of h m] unfolding seg_def .
  have m: "OD([y],m)" using nat_into_Ord [OF succ(1)] by (rule OD_ordinal)
  have h: "OD([y],h`m)" using succ(3) by blast
  have r: "OD([y],\<lambda>i\<in>m. h`i)" by (rule succ(2)) (use succ(3) in blast)
  show ?case unfolding e by (rule OD_closed3 [of "\<lambda>m z w. cons(\<langle>m,z\<rangle>,w)", OF _ m h r], intro defn)
qed

theorem recursive_in_OD: assumes y: "y \<in> \<omega> \<rightarrow> \<omega>" and f: "recursive_in({y},k,f)" shows "OD([y],f)"
proof -
  let ?U = "\<Union>k\<in>\<omega>. (k\<rightarrow>\<omega>)\<rightarrow>\<omega>"
  let ?R = "{f\<in>?U. OD([y],f)}"
  have in_R: "f \<in> ?R" if "k \<in> \<omega>" "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" "OD([y],f)" for k f using that by blast
  have num: "OD([y],k)" if "k \<in> \<omega>" for k using nat_into_Ord [OF that] by (rule OD_ordinal)
  have "recursive_closed({y},?R)" unfolding recursive_closed_def
  proof (intro conjI ballI allI impI)
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> ?R" if k: "k \<in> \<omega>" for k
    proof (rule in_R [OF k])
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. 0) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type) simp
      show "OD([y],\<lambda>a\<in>k\<rightarrow>\<omega>. 0)" by (rule OD_closed1 [OF _ num [OF k]], intro defn)
    qed
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> ?R"
    proof (rule in_R [of 1])
      show "(\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0)) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type, rule nat_succI, erule apply_type, simp)
      show "OD([y],\<lambda>a\<in>1\<rightarrow>\<omega>. succ(a`0))" by (rule OD_closed1 [of "\<lambda>n. \<lambda>a\<in>n\<rightarrow>\<omega>. succ(a`0)", OF _ num], intro defn) simp
    qed simp
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> ?R" if k: "k \<in> \<omega>" and i: "i \<in> k" for k i
    proof (rule in_R [OF k])
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. a`i) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type) (rule apply_type [OF _ i])
      have "i \<in> \<omega>" using i k by (rule Ord_trans [OF _ _ Ord_nat])
      then show "OD([y],\<lambda>a\<in>k\<rightarrow>\<omega>. a`i)" by (intro OD_closed2 [of "\<lambda>k i. \<lambda>a\<in>k\<rightarrow>\<omega>. a`i", OF _ num [OF k] num], intro defn)
    qed
    show "(\<lambda>a\<in>1\<rightarrow>\<omega>. z`(a`0)) \<in> ?R" if z: "z \<in> {y}" for z
    proof -
      have zy: "z = y" using z by simp
      show ?thesis unfolding zy
      proof (rule in_R [of 1])
        show "(\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)) \<in> (1\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule lam_type, rule apply_type [OF y], erule apply_type, simp)
        show "OD([y],\<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0))" by (rule OD_closed1 [of "\<lambda>y. \<lambda>a\<in>1\<rightarrow>\<omega>. y`(a`0)", OF _ OD_param], intro defn)
      qed simp
    qed
    show "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> ?R"
      if k: "k \<in> \<omega>" and m: "m \<in> \<omega>" and c: "g \<in> ?R \<inter> ((m\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" for k m g h
    proof (rule in_R [OF k])
      have g: "g \<in> ?R" "g \<in> (m\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule IntD1 [OF conjunct1 [OF c]], rule IntD2 [OF conjunct1 [OF c]])
      have h: "h \<in> m \<rightarrow> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>)" by (rule conjunct2 [OF c])
      have hi: "h`i \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" "OD([y],h`i)" if "i \<in> m" for i using apply_type [OF h that] by blast+
      show "(\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)) \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>"
        by (rule lam_type, rule apply_type [OF g(2)], rule lam_type, rule apply_type [OF hi(1)])
      have hO: "OD([y],h)" using finite_sequence_OD [OF m, of y h] hi(2) unfolding eta [OF h] by blast
      have gO: "OD([y],g)" using g(1) by blast
      show "OD([y],\<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a))"
        by (rule OD_closed4 [of "\<lambda>k m g h. \<lambda>a\<in>k\<rightarrow>\<omega>. g`(\<lambda>i\<in>m. h`i`a)", OF _ num [OF k] num [OF m] gO hO], intro defn)
    qed
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((k\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> h \<in> ?R \<inter> ((succ(succ(k))\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. f`snoc(k,a,0) = g`a \<and> (\<forall>n\<in>\<omega>. f`snoc(k,a,succ(n)) = h`snoc(succ(k),snoc(k,a,n),f`snoc(k,a,n))))" for k g h f
    proof (rule in_R [OF nat_succI [OF k]])
      have gO: "OD([y],g)" and hO: "OD([y],h)" using IntD1 [OF conjunct1 [OF c]] IntD1 [OF conjunct1 [OF conjunct2 [OF c]]] by blast+
      show ft: "f \<in> (succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF conjunct2 [OF c]]])
      have "OD([y],\<lambda>b\<in>succ(k)\<rightarrow>\<omega>. nat_rec(b`k, g`(\<lambda>i\<in>k. b`i), \<lambda>n r. h`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r)))"
        by (rule OD_closed3 [of "\<lambda>k g h. \<lambda>b\<in>succ(k)\<rightarrow>\<omega>. nat_rec(b`k, g`(\<lambda>i\<in>k. b`i), \<lambda>n r. h`snoc(succ(k),snoc(k,\<lambda>i\<in>k. b`i,n),r))",
          OF _ num [OF k] gO hO], intro defn)
      then show "OD([y],f)" unfolding rec_explicit [OF ft conjunct2 [OF conjunct2 [OF conjunct2 [OF c]]], symmetric] .
    qed
    show "f \<in> ?R" if k: "k \<in> \<omega>" and c: "g \<in> ?R \<inter> ((succ(k)\<rightarrow>\<omega>)\<rightarrow>\<omega>) \<and> f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega> \<and>
        (\<forall>a\<in>k\<rightarrow>\<omega>. g`snoc(k,a,f`a) = 0 \<and> (\<forall>n\<in>f`a. g`snoc(k,a,n) \<noteq> 0))" for k g f
    proof (rule in_R [OF k])
      have gO: "OD([y],g)" using IntD1 [OF conjunct1 [OF c]] by blast
      show ft: "f \<in> (k\<rightarrow>\<omega>)\<rightarrow>\<omega>" by (rule conjunct1 [OF conjunct2 [OF c]])
      have "OD([y],\<lambda>a\<in>k\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> g`snoc(k,a,n) = 0)"
        by (rule OD_closed2 [of "\<lambda>k g. \<lambda>a\<in>k\<rightarrow>\<omega>. \<mu> n. n \<in> \<omega> \<and> g`snoc(k,a,n) = 0", OF _ num [OF k] gO], intro defn)
      then show "OD([y],f)" unfolding min_explicit [OF ft conjunct2 [OF conjunct2 [OF c]], symmetric] .
    qed
  qed
  then have "f \<in> ?R" using f unfolding recursive_in_def by blast
  then show ?thesis by blast
qed

lemma recursive_tree_OD: assumes y: "y \<in> \<omega> \<rightarrow> \<omega>" and T: "recursive_tree(y,T)" shows "OD([y],T)"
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
  also have "OD([y],\<dots>)"
    by (rule OD_closed1 [of "\<lambda>c. {s \<in> (\<Union>k\<in>\<omega>. k \<rightarrow> \<omega>). c`(\<lambda>i\<in>1. seq_code(s)) = 1}", OF _ recursive_in_OD [OF y c]], intro defn)
  finally show ?thesis .
qed

text \<open>The leftmost branch of a tree with a branch: at each step take the least next term that has an infinite continuation.\<close>

definition tree_branch :: "i \<Rightarrow> i"
  where "tree_branch(T) \<equiv> path({s\<in>T. \<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. seg(b,k) \<in> T) \<and> (\<exists>k\<in>\<omega>. s = seg(b,k))})"

lemma FUN_tree_branch [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. tree_branch(A(e))]"
  by (rule FUN_comp1 [of tree_branch], unfold tree_branch_def, intro defn)

lemma tree_branch:
  assumes b: "b \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(b,k) \<in> T"
  shows "tree_branch(T) \<in> \<omega> \<rightarrow> \<omega>" "k \<in> \<omega> \<Longrightarrow> seg(tree_branch(T),k) \<in> T"
proof -
  let ?Q = "{s\<in>T. \<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. seg(b,k) \<in> T) \<and> (\<exists>k\<in>\<omega>. s = seg(b,k))}"
  have mem: "seg(c,k) \<in> ?Q" if "c \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(c,k) \<in> T" "k \<in> \<omega>" for c k using that by blast
  have Q0: "0 \<in> ?Q" using mem [OF b nat_0I] by simp
  have ext: "\<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>,s) \<in> ?Q" if k: "k \<in> \<omega>" and s: "s \<in> ?Q" and sk: "s \<in> k \<rightarrow> \<omega>" for k s
  proof -
    from s obtain c m where c: "c \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(c,k) \<in> T" and m: "m \<in> \<omega>" "s = seg(c,m)" by blast
    have sm: "s \<in> m \<rightarrow> \<omega>" unfolding m(2) using c(1) nat_subset_omega [OF m(1)] by (rule seg_type)
    have "m = k" using domain_of_fun [OF sk] domain_of_fun [OF sm] by simp
    then have "cons(\<langle>k,c`k\<rangle>,s) = seg(c,succ(k))" unfolding m(2) seg_succ by simp
    then have "cons(\<langle>k,c`k\<rangle>,s) \<in> ?Q" using mem [OF c nat_succI [OF k]] by simp
    moreover have "c`k \<in> \<omega>" using c(1) k by (rule apply_type)
    ultimately show ?thesis by blast
  qed
  show "tree_branch(T) \<in> \<omega> \<rightarrow> \<omega>" unfolding tree_branch_def using Q0 ext by (rule path_props(1))
  show "k \<in> \<omega> \<Longrightarrow> seg(tree_branch(T),k) \<in> T" unfolding tree_branch_def using path_props(2) [of ?Q, OF Q0 ext] by blast
qed

lemma recursive_tree_branch_OD:
  assumes y: "y \<in> \<omega> \<rightarrow> \<omega>" and T: "recursive_tree(y,T)" "ill_founded(T)"
  shows "OD([y],tree_branch(T))" "tree_branch(T) \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. tree_branch(T)`i) \<in> T"
proof -
  show "OD([y],tree_branch(T))" by (rule OD_closed1 [OF _ recursive_tree_OD [OF y T(1)]], intro defn)
  have "tree_on_omega(T)" using T(1) unfolding recursive_tree_def by blast
  from ill_founded_iff_branch [OF this] T(2) obtain b where "b \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(b,k) \<in> T" unfolding seg_def by blast
  note t = tree_branch [OF this]
  show "tree_branch(T) \<in> \<omega> \<rightarrow> \<omega>" by (rule t(1))
  show "\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. tree_branch(T)`i) \<in> T" using t(2) unfolding seg_def by blast
qed

lemma tail_code_shift: assumes p: "p \<in> bij(\<omega> \<times> \<omega>,\<omega>)" and n: "n \<in> \<omega>" shows "tail_code(p,d,n) = tail_code(p,sh^n (d),0)"
  unfolding tail_code_def
proof (rule lam_cong [OF refl])
  fix c assume "c \<in> \<omega>"
  then have "converse(p)`c \<in> \<omega> \<times> \<omega>" by (rule apply_type [OF bij_is_fun [OF bij_converse_bij [OF p]]])
  then have i: "fst(converse(p)`c) \<in> \<omega>" by (rule fst_type)
  from bspec [OF sh_iter_apply [OF n, of d] this]
  show "d`(n #+ fst(converse(p)`c))`snd(converse(p)`c) = (sh^n (d))`(0 #+ fst(converse(p)`c))`snd(converse(p)`c)" using i by simp
qed

section \<open>Proposition 4.2\<close>

text \<open>The family \<open>A\<^sub>p(X)\<close>: the nonempty subsets of \<open>X \<times> (\<omega> \<rightarrow> \<omega>)\<close> that are in \<open>OD\<^sub>p\<close>\<close>

definition OD_family :: "[i,i] \<Rightarrow> i"
  where "OD_family(p,X) \<equiv> {A \<in> Pow(X \<times> (\<omega> \<rightarrow> \<omega>)). A \<noteq> 0 \<and> OD([p],A)}"

text \<open>The functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> that are in \<open>OD(ps)\<close>\<close>

definition OD_reals :: "i \<Rightarrow> i"
  where "OD_reals(ps) \<equiv> {f \<in> \<omega> \<rightarrow> \<omega>. OD(ps,f)}"

lemma FUN_OD_family [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. OD_family(A(e), B(e))]"
  by (rule FUN_comp2 [of OD_family], unfold OD_family_def, intro defn)

lemma FUN_OD_reals [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. OD_reals(A(e))]"
  by (rule FUN_comp1 [of OD_reals], unfold OD_reals_def, intro defn)

theorem Proposition_4_2:
  assumes X: "OD([p],X)" and x: "x \<in> X"
    and meets: "\<forall>A\<in>OD_family(p,X). \<exists>z\<in>A. OD([p,x],z)"
  shows "unbounded_family(OD_reals([p,x]))"
proof (rule ccontr)
  assume "\<not> unbounded_family(OD_reals([p,x]))"
  then obtain d where d: "d \<in> \<omega> \<rightarrow> \<omega>" "\<forall>f\<in>OD_reals([p,x]). f \<le>\<^sup>* d"
    unfolding unbounded_family_def OD_reals_def by blast
  define C where "C \<equiv> {u\<in>X. \<forall>A\<in>OD_family(p,X). \<exists>z\<in>A. OD([p,u],z)}"
  define D where "D \<equiv> {z \<in> C \<times> (\<omega> \<rightarrow> \<omega>). \<forall>f\<in>OD_reals([p,fst(z)]). f \<le>\<^sup>* snd(z)}"
  have C: "OD([p],C)" unfolding C_def by (rule OD_closed2 [OF _ OD_param X], intro defn)
  have D: "OD([p],D)" unfolding D_def by (rule OD_closed2 [OF _ OD_param C], intro defn)
  have xC: "x \<in> C" using x meets by (simp add: C_def)
  have "\<langle>x,d\<rangle> \<in> D" using xC d by (simp add: D_def)
  moreover have DZ: "D \<subseteq> C \<times> (\<omega> \<rightarrow> \<omega>)" and CX: "C \<subseteq> X" by (auto simp: D_def C_def)
  ultimately have DF: "D \<in> OD_family(p,X)" unfolding OD_family_def using D by blast

  txt \<open>The least pair in \<open>D\<close> relative to \<open>p,u\<close>; the points \<open>x_0 = u\<close>, \<open>(x_(n+1), d_n) = F(x_n)\<close>; and the
    sequence \<open>y = (d_0, d_1, \<dots>)\<close>\<close>
  define F where "F \<equiv> \<lambda>u. OD_least([p,u],D)"
  define pt where "pt \<equiv> \<lambda>u n. (\<lambda>v. fst(F(v)))^n (u)"
  define y where "y \<equiv> \<lambda>u. \<lambda>n\<in>\<omega>. snd(F(pt(u,n)))"
  have F: "F(u) \<in> D" if u: "u \<in> C" for u
  proof -
    from u DF obtain z where "z \<in> D" "OD([p,u],z)" unfolding C_def by blast
    then show ?thesis unfolding F_def by (intro OD_least(1) [of "[p,u]" "{p,u}"]) simp_all
  qed
  have F1: "fst(F(u)) \<in> C" "snd(F(u)) \<in> \<omega> \<rightarrow> \<omega>" if "u \<in> C" for u
    using subsetD [OF DZ F [OF that]] by auto
  have pt0: "pt(u,0) = u" and ptS: "pt(u,succ(n)) = fst(F(pt(u,n)))" for u n by (simp_all add: pt_def)
  have ptC: "pt(u,n) \<in> C" if u: "u \<in> C" and n: "n \<in> \<omega>" for u n
    using n by (induct n rule: nat_induct) (simp_all add: pt0 ptS u F1(1))
  have y_type: "y(u) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" if u: "u \<in> C" for u
    unfolding y_def by (rule lam_type) (rule F1(2) [OF ptC [OF u]])
  have pts: "pt(pt(u,n),i) = pt(u, n #+ i)" if "n \<in> \<omega>" "i \<in> \<omega>" for u n i
    using that(2) by (induct i rule: nat_induct) (simp_all add: pt0 ptS that(1))

  txt \<open>Starting the recursion at a later point gives a tail of the same sequence.\<close>
  have tails: "y(pt(u,n)) = sh^n (y(u))" if u: "u \<in> C" and n: "n \<in> \<omega>" for u n
  proof (rule fun_extension)
    show "y(pt(u,n)) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using ptC [OF u n] by (rule y_type)
    show "sh^n (y(u)) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using n y_type [OF u] by (rule sh_iter_type)
    fix i assume i: "i \<in> \<omega>"
    have "(sh^n (y(u)))`i = y(u)`(n #+ i)" using sh_iter_apply [OF n] i by (rule bspec)
    then show "y(pt(u,n))`i = (sh^n (y(u)))`i" using i by (simp add: y_def pts [OF n i])
  qed

  txt \<open>The sequence that starts at \<open>u\<close> is in \<open>OD\<^sub>p\<^sub>,\<^sub>u\<close>, and so is the function that codes it.\<close>
  have y_OD: "OD([p,u], y(u))" for u
  proof -
    let ?q = "\<langle>p,u\<rangle>"
    have "OD([?q], fst(?q))" by (rule OD_closed1 [OF _ OD_param], intro defn)
    then have "OD([?q],p)" by simp
    then have qD: "OD([?q],D)" using D by (rule OD_trans)
    have "OD([?q], (\<lambda>q D. \<lambda>n\<in>\<omega>.
        snd(OD_least([fst(q), (\<lambda>v. fst(OD_least([fst(q),v],D)))^n (snd(q))], D)))(?q, D))"
      by (rule OD_closed2 [OF _ OD_param qD], intro defn)
    then show "OD([p,u], y(u))" unfolding OD_two_params y_def pt_def F_def by simp
  qed
  let ?t = "\<lambda>u. tail_code(cantor_map,y(u),0)"
  have t_type: "?t(u) \<in> \<omega> \<rightarrow> \<omega>" if "u \<in> C" for u using cantor_map_bij y_type [OF that] by (rule tail_code_type)

  txt \<open>Every ill-founded tree that is recursive in it has a branch in \<open>OD\<^sub>p\<^sub>,\<^sub>u\<close>.\<close>
  have branch: "tree_branch(T) \<in> OD_reals([p,u])" if u: "u \<in> C" and T: "recursive_tree(?t(u),T)" "ill_founded(T)" for u T
  proof -
    note b = recursive_tree_branch_OD [OF t_type [OF u] T]
    have "OD([\<langle>p,u\<rangle>],?t(u))"
      by (rule OD_closed1 [of "\<lambda>d. tail_code(cantor_map,d,0)", OF _ y_OD [unfolded OD_two_params]], intro defn)
    then have "OD([\<langle>p,u\<rangle>],tree_branch(T))" using b(1) by (rule OD_trans)
    then show ?thesis unfolding OD_reals_def OD_two_params [symmetric] using b(2) by blast
  qed
  have "\<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(cantor_map,y(x),succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
      (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* y(x)`n)"
  proof (intro ballI allI impI, elim conjE)
    fix n T assume n: "n \<in> \<omega>" and T: "recursive_tree(tail_code(cantor_map,y(x),succ(n)),T)" "ill_founded(T)"
    let ?u = "pt(x,succ(n))"
    have u: "?u \<in> C" by (rule ptC [OF xC nat_succI [OF n]])
    have "tail_code(cantor_map,y(x),succ(n)) = ?t(?u)"
      unfolding tails [OF xC nat_succI [OF n]] by (rule tail_code_shift [OF cantor_map_bij nat_succI [OF n]])
    with T(1) have T1: "recursive_tree(?t(?u),T)" by simp
    have "F(pt(x,n)) \<in> D" using ptC [OF xC n] by (rule F)
    then have "\<forall>f\<in>OD_reals([p,?u]). f \<le>\<^sup>* snd(F(pt(x,n)))" unfolding ptS by (simp add: D_def)
    then have "tree_branch(T) \<le>\<^sup>* snd(F(pt(x,n)))" using branch [OF u T1 T(2)] by (rule bspec)
    then have "tree_branch(T) \<le>\<^sup>* y(x)`n" using n by (simp add: y_def)
    then show "\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* y(x)`n"
      using recursive_tree_branch_OD(2,3) [OF t_type [OF u] T1 T(2)] by blast
  qed
  with y_type [OF xC] have "\<exists>d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(cantor_map,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
      (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n)" by (rule bexI [rotated])
  with Lemma_4_1 [OF cantor_map_bij cantor_map_recursive] show False ..
qed

section \<open>Corollary 4.3\<close>

theorem Corollary_4_3:
  assumes woc: "WOC" and X: "OD([],X)"
    and cover: "\<And>W r. W \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>) \<Longrightarrow> well_ord(W,r) \<Longrightarrow> \<exists>q\<in>X. \<forall>z\<in>W. OD([q],z)"
  shows "\<exists>q\<in>X. unbounded_family(OD_reals([q]))"
proof -
  let ?A = "OD_family(0,X)" and ?r = "OD_order([0], OD_family(0,X))"
  have X0: "OD([0],X)" using X unfolding OD_no_param .
  have w: "well_ord(?A,?r)" by (rule OD_order_wo) (simp add: OD_family_def)
  let ?\<eta> = "ordertype(?A,?r)" and ?a = "\<lambda>\<xi>. converse(ordermap(?A,?r))`\<xi>"
  have \<eta>: "Ord(?\<eta>)" using w by (rule Ord_ordertype)
  have b: "ordermap(?A,?r) \<in> bij(?A,?\<eta>)" using w by (rule ordermap_bij)
  have a: "?a(\<xi>) \<in> ?A" if "\<xi> \<in> ?\<eta>" for \<xi>
    using bij_is_fun [OF bij_converse_bij [OF b]] that by (rule apply_type)
  have "?a(\<xi>) \<noteq> 0" if "\<xi> \<in> ?\<eta>" for \<xi> using a [OF that] by (simp add: OD_family_def)
  from WOC_choice [OF woc \<eta> this] obtain g where g: "\<forall>\<xi>\<in>?\<eta>. g`\<xi> \<in> ?a(\<xi>)" ..
  let ?W = "{g`\<xi>. \<xi> \<in> ?\<eta>}"
  have "?W \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>)"
  proof
    fix z assume "z \<in> ?W"
    then obtain \<xi> where \<xi>: "\<xi> \<in> ?\<eta>" and "z = g`\<xi>" ..
    then have "z \<in> ?a(\<xi>)" using g by simp
    moreover have "?a(\<xi>) \<subseteq> X \<times> (\<omega> \<rightarrow> \<omega>)" using a [OF \<xi>] by (simp add: OD_family_def)
    ultimately show "z \<in> X \<times> (\<omega> \<rightarrow> \<omega>)" by blast
  qed
  moreover from image_of_ordinal_well_orderable [OF \<eta>] obtain s where "well_ord(?W,s)" ..
  ultimately obtain q where q: "q \<in> X" and WO: "\<forall>z\<in>?W. OD([q],z)" using cover by blast
  have "OD([\<langle>0,q\<rangle>], snd(\<langle>0,q\<rangle>))" by (rule OD_closed1 [OF _ OD_param], intro defn)
  then have q1: "OD([\<langle>0,q\<rangle>],q)" by simp
  have q2: "OD([q],\<langle>0,q\<rangle>)" by (rule OD_closed1 [OF _ OD_param], intro defn)
  have "\<forall>A\<in>?A. \<exists>z\<in>A. OD([0,q],z)"
  proof
    fix A assume A: "A \<in> ?A"
    let ?\<xi> = "ordermap(?A,?r)`A"
    have \<xi>: "?\<xi> \<in> ?\<eta>" using bij_is_fun [OF b] A by (rule apply_type)
    have "?a(?\<xi>) = A" using b A by (rule left_inverse_bij)
    then have "g`?\<xi> \<in> A" using g \<xi> by force
    moreover have "OD([q],g`?\<xi>)" using WO \<xi> by blast
    then have "OD([0,q],g`?\<xi>)" unfolding OD_two_params by (rule OD_trans [OF q1])
    ultimately show "\<exists>z\<in>A. OD([0,q],z)" by (rule bexI [rotated])
  qed
  with X0 q have "unbounded_family(OD_reals([0,q]))" by (rule Proposition_4_2)
  moreover have "OD_reals([0,q]) = OD_reals([q])"
    unfolding OD_reals_def OD_two_params using OD_trans [OF q1] OD_trans [OF q2] by blast
  ultimately show ?thesis using q by auto
qed

section \<open>The first proof of Theorem A\<close>

text \<open>Under WOC there is a \<open>q \<in> V\<^sub>(\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>\<omega>\<^sub>1\<^sub>+\<^sub>1\<^sub>)\<close> for which the functions from \<open>\<omega>\<close> to \<open>\<omega>\<close> that are ordinal definable from
  \<open>q\<close> are an unbounded family. This family is well-ordered by least codes.\<close>

theorem First_proof_of_Theorem_A:
  assumes woc: "WOC"
  shows "\<exists>q\<in>VV(csucc(\<omega>)). unbounded_family(OD_reals([q])) \<and> well_ord(OD_reals([q]), OD_order([q], OD_reals([q])))"
proof -
  have dc: "DC" using woc by (rule WOC_implies_DC)
  have o: "Ord(csucc(\<omega>))" using Card_csucc [OF Ord_nat] by (rule Card_is_Ord)
  have X: "OD([],VV(csucc(\<omega>)))" by (rule OD_FUN [of "\<lambda>e. VV(csucc(\<omega>))" "[]" 0 "[]" 0], intro defn) simp_all
  have "\<exists>q\<in>VV(csucc(\<omega>)). unbounded_family(OD_reals([q]))"
  proof (rule Corollary_4_3 [OF woc X])
    fix W r assume "W \<subseteq> VV(csucc(\<omega>)) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,r)"
    from Theorem_5_3 [OF dc le_refl [OF o] this]
    show "\<exists>q\<in>VV(csucc(\<omega>)). \<forall>z\<in>W. OD([q],z)" by blast
  qed
  moreover have "well_ord(OD_reals(ps), OD_order(ps, OD_reals(ps)))" for ps
    by (rule OD_order_wo) (simp add: OD_reals_def)
  ultimately show ?thesis by blast
qed

end
