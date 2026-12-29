theory Lemma_5_5
  imports Lemma_3_1
begin

text \<open>
  Lemma 5.5 of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations
  with Well-Ordered Choice" (Hexagon 2612.06433). Write B for the set of functions from \<omega> to \<omega>.

    In ZF there is a function b from the set of sequences of members of B to B, such that no
    y = (d_0, d_1, \<dots>) satisfies \<open>b(sh^(n+1)(y)) \<le>\<^sup>* d_n\<close> for all n.

  The result is the theorem \<open>Lemma_5_5\<close> at the end of the file. Every step is proved. The theories
  imported do not include the axiom of choice. \<open>\<omega>\<close> and \<open>\<le>\<^sup>*\<close> are defined in Lemma_3_1.thy, which
  has to be in the same folder. Lemma 3.1 itself is not used, only the running maximum \<open>max_upto\<close>
  and its basic properties.

  The proof follows the paper. The trees and branches below are part of the proof, not of the
  statement. The paper fixes a recursive bijection from \<omega> \<times> \<omega> onto \<omega>; here any bijection will do.
\<close>

section \<open>The shift\<close>

text \<open>\<open>sh(y)\<close> drops the first term of the sequence \<open>y\<close>, and \<open>sh^n (y)\<close> drops the first \<open>n\<close> terms.\<close>

definition sh :: "i \<Rightarrow> i"
  where "sh(y) \<equiv> \<lambda>n\<in>\<omega>. y`succ(n)"

lemma sh_type: assumes y: "y \<in> \<omega> \<rightarrow> A" shows "sh(y) \<in> \<omega> \<rightarrow> A"
  unfolding sh_def by (rule lam_type) (rule apply_type [OF y nat_succI])

lemma sh_iter_type: "n \<in> \<omega> \<Longrightarrow> y \<in> \<omega> \<rightarrow> A \<Longrightarrow> sh^n (y) \<in> \<omega> \<rightarrow> A"
  by (induct n rule: nat_induct) (simp_all add: sh_type)

lemma sh_iter_apply: "n \<in> \<omega> \<Longrightarrow> \<forall>i\<in>\<omega>. (sh^n (y))`i = y`(n #+ i)"
  by (induct n rule: nat_induct) (simp_all add: sh_def)

section \<open>Finite sequences and branches\<close>

text \<open>The first \<open>k\<close> terms of \<open>f\<close>, usually written \<open>f \<restriction> k\<close>. A sequence of length \<open>k\<close> is a function on
  \<open>k = {0, \<dots>, k-1}\<close>.\<close>

definition seg :: "[i,i] \<Rightarrow> i"
  where "seg(f,k) \<equiv> \<lambda>i\<in>k. f`i"

lemma seg_apply [simp]: "i \<in> k \<Longrightarrow> seg(f,k)`i = f`i"
  by (simp add: seg_def)

lemma seg_0 [simp]: "seg(f,0) = 0"
  by (simp add: seg_def)

lemma seg_type: assumes f: "f \<in> n \<rightarrow> \<omega>" and k: "k \<subseteq> n" shows "seg(f,k) \<in> k \<rightarrow> \<omega>"
  unfolding seg_def by (rule lam_type) (use k in \<open>blast intro: apply_type [OF f]\<close>)

lemma seg_self: "f \<in> k \<rightarrow> \<omega> \<Longrightarrow> seg(f,k) = f"
  by (simp add: seg_def)

lemma seg_seg: "m \<subseteq> k \<Longrightarrow> seg(seg(f,k),m) = seg(f,m)"
  unfolding seg_def by (rule lam_cong [OF refl]) (simp add: subsetD)

lemma seg_succ: "seg(f,succ(k)) = cons(\<langle>k,f`k\<rangle>, seg(f,k))"
  by (simp add: seg_def lam_def succ_def)

lemma nat_subset_omega: "k \<in> \<omega> \<Longrightarrow> k \<subseteq> \<omega>"
  by (blast intro: lt_nat_in_nat ltI nat_into_Ord)

text \<open>
  Let \<open>Q\<close> be a set of finite sequences in which every sequence can be extended by one more term.
  Starting from the empty sequence and always taking the least possible next term, we get an
  infinite sequence all of whose initial segments are in \<open>Q\<close>. No choice is used.
\<close>

definition path_entry :: "[i,i] \<Rightarrow> i"
  where "path_entry(Q,k) \<equiv> transrec(k, \<lambda>k g. \<mu> c. cons(\<langle>k,c\<rangle>, g) \<in> Q)"

definition path :: "i \<Rightarrow> i"
  where "path(Q) \<equiv> \<lambda>k\<in>\<omega>. path_entry(Q,k)"

lemma path_entry_eq: "path_entry(Q,k) = (\<mu> c. cons(\<langle>k,c\<rangle>, \<lambda>i\<in>k. path_entry(Q,i)) \<in> Q)"
  by (rule path_entry_def [THEN def_transrec])

lemma path_step:
  assumes Q0: "0 \<in> Q"
    and ext: "\<And>k s. k \<in> \<omega> \<Longrightarrow> s \<in> Q \<Longrightarrow> s \<in> k \<rightarrow> \<omega> \<Longrightarrow> \<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>, s) \<in> Q"
    and k: "k \<in> \<omega>"
  shows "(\<lambda>i\<in>k. path_entry(Q,i)) \<in> Q \<and> (\<lambda>i\<in>k. path_entry(Q,i)) \<in> k \<rightarrow> \<omega>"
  using k
proof (induct k rule: nat_induct)
  case 0 show ?case using Q0 by simp
next
  case (succ k)
  let ?s = "\<lambda>i\<in>k. path_entry(Q,i)"
  let ?e = "path_entry(Q,k)"
  from succ have s: "?s \<in> Q" and t: "?s \<in> k \<rightarrow> \<omega>" by blast+
  from ext [OF succ(1) s t] obtain c where c: "c \<in> \<omega>" and cQ: "cons(\<langle>k,c\<rangle>, ?s) \<in> Q" by blast
  have "?e \<le> c" unfolding path_entry_eq [of Q k]
    using cQ nat_into_Ord [OF c] by (rule Least_le [where P = "\<lambda>c. cons(\<langle>k,c\<rangle>, ?s) \<in> Q"])
  then have ew: "?e \<in> \<omega>" using c by (rule le_in_nat)
  have eQ: "cons(\<langle>k,?e\<rangle>, ?s) \<in> Q"
    using cQ nat_into_Ord [OF c]
    by (subst (1) path_entry_eq [of Q k]) (rule LeastI [where P = "\<lambda>c. cons(\<langle>k,c\<rangle>, ?s) \<in> Q"])
  have eq: "(\<lambda>i\<in>succ(k). path_entry(Q,i)) = cons(\<langle>k,?e\<rangle>, ?s)" by (simp add: lam_def succ_def)
  have "(\<lambda>i\<in>succ(k). path_entry(Q,i)) \<in> succ(k) \<rightarrow> \<omega>"
  proof (rule lam_type)
    fix i assume "i \<in> succ(k)"
    then consider "i = k" | "i \<in> k" by blast
    then show "path_entry(Q,i) \<in> \<omega>"
    proof cases
      case 1 then show ?thesis using ew by simp
    next
      case 2 then show ?thesis using apply_type [OF t 2] by simp
    qed
  qed
  then show ?case using eQ eq by simp
qed

lemma path_props:
  assumes Q0: "0 \<in> Q"
    and ext: "\<And>k s. k \<in> \<omega> \<Longrightarrow> s \<in> Q \<Longrightarrow> s \<in> k \<rightarrow> \<omega> \<Longrightarrow> \<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>, s) \<in> Q"
  shows "path(Q) \<in> \<omega> \<rightarrow> \<omega>" "k \<in> \<omega> \<Longrightarrow> seg(path(Q),k) \<in> Q"
proof -
  have entry: "path_entry(Q,k) \<in> \<omega>" if k: "k \<in> \<omega>" for k
  proof -
    have "(\<lambda>i\<in>succ(k). path_entry(Q,i)) \<in> succ(k) \<rightarrow> \<omega>"
      using path_step [OF Q0 ext nat_succI [OF k]] by blast
    then have "(\<lambda>i\<in>succ(k). path_entry(Q,i))`k \<in> \<omega>" by (rule apply_type) simp
    then show ?thesis by simp
  qed
  then show "path(Q) \<in> \<omega> \<rightarrow> \<omega>" unfolding path_def by (rule lam_type)
  show "seg(path(Q),k) \<in> Q" if k: "k \<in> \<omega>"
  proof -
    have "seg(path(Q),k) = (\<lambda>i\<in>k. path_entry(Q,i))"
      unfolding seg_def path_def using nat_subset_omega [OF k]
      by (intro lam_cong refl) (simp add: subsetD)
    then show ?thesis using path_step [OF Q0 ext k] by simp
  qed
qed

text \<open>
  The finite-branching step. \<open>U(k)\<close> is the set of nodes of length \<open>k\<close> of a tree, all of whose nodes
  satisfy \<open>t(i) \<le> g(i)\<close>. If every level has a node, the tree has a branch. As in the paper, we
  repeatedly take the least next entry that still has arbitrarily long extensions.
\<close>

lemma max_upto_upper:
  assumes h: "h \<in> \<omega> \<rightarrow> \<omega>" and i: "i \<le> n" and n: "n \<in> \<omega>" shows "h`i \<le> max_upto(h,n)"
proof -
  have iw: "i \<in> \<omega>" using i n by (rule le_in_nat)
  have "h`i \<le> max_upto(h,i)" using h iw by (rule le_max_upto)
  also have "max_upto(h,i) \<le> max_upto(h,n)" using h i n by (rule max_upto_mono)
  finally show ?thesis .
qed

lemma bounded_tree_has_branch:
  assumes node: "\<And>k t. k \<in> \<omega> \<Longrightarrow> t \<in> U(k) \<Longrightarrow> t \<in> k \<rightarrow> \<omega>"
    and closed: "\<And>k m t. k \<in> \<omega> \<Longrightarrow> t \<in> U(k) \<Longrightarrow> m \<le> k \<Longrightarrow> seg(t,m) \<in> U(m)"
    and bounded: "\<And>k t i. k \<in> \<omega> \<Longrightarrow> t \<in> U(k) \<Longrightarrow> i \<in> k \<Longrightarrow> t`i \<le> g`i"
    and g: "g \<in> \<omega> \<rightarrow> \<omega>"
    and nonempty: "\<And>k. k \<in> \<omega> \<Longrightarrow> U(k) \<noteq> 0"
  shows "\<exists>f \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. seg(f,k) \<in> U(k)"
proof -
  txt \<open>\<open>s\<close> is good if it has extensions of all greater lengths in the tree.\<close>
  define Q where "Q \<equiv> {s \<in> \<Union>k\<in>\<omega>. k \<rightarrow> \<omega>.
    \<exists>k\<in>\<omega>. s \<in> k \<rightarrow> \<omega> \<and> (\<forall>m\<in>\<omega>. k \<le> m \<longrightarrow> (\<exists>t\<in>U(m). seg(t,k) = s))}"
  have goodD: "\<exists>t\<in>U(m). seg(t,k) = s" if "s \<in> Q" "s \<in> k \<rightarrow> \<omega>" "m \<in> \<omega>" "k \<le> m" for s k m
  proof -
    from that(1) obtain k' where "s \<in> k' \<rightarrow> \<omega>" and *: "\<forall>m\<in>\<omega>. k' \<le> m \<longrightarrow> (\<exists>t\<in>U(m). seg(t,k') = s)"
      unfolding Q_def by blast
    then have "k' = k" using that(2) by (blast dest: domain_of_fun intro: sym trans)
    then show ?thesis using * that(3,4) by blast
  qed
  have goodI: "s \<in> Q" if "k \<in> \<omega>" "s \<in> k \<rightarrow> \<omega>" "\<And>m. m \<in> \<omega> \<Longrightarrow> k \<le> m \<Longrightarrow> \<exists>t\<in>U(m). seg(t,k) = s" for s k
    unfolding Q_def using that by blast
  have Q0: "0 \<in> Q"
  proof (rule goodI [OF nat_0I])
    show "0 \<in> 0 \<rightarrow> \<omega>" by simp
    fix m assume "m \<in> \<omega>"
    then obtain t where "t \<in> U(m)" using nonempty by blast
    then show "\<exists>t\<in>U(m). seg(t,0) = 0" by (intro bexI [of _ t]) simp_all
  qed
  have ext: "\<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>, s) \<in> Q" if k: "k \<in> \<omega>" and s: "s \<in> Q" and t: "s \<in> k \<rightarrow> \<omega>" for k s
  proof (rule ccontr)
    assume no: "\<not> (\<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>, s) \<in> Q)"
    txt \<open>Otherwise each next entry \<open>c\<close> fails at some length; take the least one, \<open>fail(c)\<close>.\<close>
    let ?bad = "\<lambda>c m. m \<in> \<omega> \<and> succ(k) \<le> m \<and> \<not> (\<exists>t\<in>U(m). seg(t,succ(k)) = cons(\<langle>k,c\<rangle>, s))"
    let ?fail = "\<lambda>c\<in>\<omega>. \<mu> m. ?bad(c,m)"
    have ex: "\<exists>m. ?bad(c,m)" if c: "c \<in> \<omega>" for c
    proof (rule ccontr)
      assume "\<not> (\<exists>m. ?bad(c,m))"
      then have "cons(\<langle>k,c\<rangle>, s) \<in> Q"
      proof (intro goodI [OF nat_succI [OF k]])
        have "cons(\<langle>k,c\<rangle>, s) \<in> cons(k,k) \<rightarrow> \<omega>" using t c by (intro fun_extend3) (blast elim: mem_irrefl)+
        then show "cons(\<langle>k,c\<rangle>, s) \<in> succ(k) \<rightarrow> \<omega>" by (simp add: succ_def)
      qed blast
      with no c show False by blast
    qed
    have bad: "?bad(c, ?fail`c)" if c: "c \<in> \<omega>" for c
    proof -
      from ex [OF c] obtain m where m: "?bad(c,m)" ..
      then have "Ord(m)" by (blast intro: nat_into_Ord)
      with m have "?bad(c, \<mu> m. ?bad(c,m))" by (rule LeastI [where P = "\<lambda>m. ?bad(c,m)"])
      then show ?thesis using c by simp
    qed
    have fail: "?fail \<in> \<omega> \<rightarrow> \<omega>" using bad by (intro lam_type) simp
    let ?M = "max_upto(?fail, g`k)"
    have gk: "g`k \<in> \<omega>" using g k by (rule apply_type)
    have M: "?M \<in> \<omega>" using fail gk by (rule max_upto_type)
    have "succ(k) \<le> ?fail`0" using bad [OF nat_0I] by blast
    also have "?fail`0 \<le> ?M" using gk by (intro max_upto_upper [OF fail]) simp_all
    finally have kM: "succ(k) \<le> ?M" .
    then have "k \<le> ?M" by (blast intro: leI succ_leE)
    from goodD [OF s t M this] obtain t' where t': "t' \<in> U(?M)" and st: "seg(t',k) = s" by blast
    let ?c = "t'`k"
    have kM': "k \<in> ?M" using kM by (blast intro: ltD succ_leE)
    have cg: "?c \<le> g`k" using M t' kM' by (rule bounded)
    then have cw: "?c \<in> \<omega>" using gk by (rule le_in_nat)
    have cM: "?fail`?c \<le> ?M" using fail cg gk by (rule max_upto_upper)
    have r: "seg(t', ?fail`?c) \<in> U(?fail`?c)" using M t' cM by (rule closed)
    from bad [OF cw] have "succ(k) \<le> ?fail`?c" by (elim conjE)
    then have "succ(k) \<subseteq> ?fail`?c" by (rule le_imp_subset)
    then have "seg(seg(t', ?fail`?c), succ(k)) = seg(t', succ(k))" by (rule seg_seg)
    also have "\<dots> = cons(\<langle>k,?c\<rangle>, seg(t',k))" by (rule seg_succ)
    also have "\<dots> = cons(\<langle>k,?c\<rangle>, s)" unfolding st ..
    finally show False using bad [OF cw] r by blast
  qed
  have path: "path(Q) \<in> \<omega> \<rightarrow> \<omega>" using Q0 ext by (rule path_props(1))
  have "seg(path(Q),k) \<in> U(k)" if k: "k \<in> \<omega>" for k
  proof -
    have in_Q: "seg(path(Q),k) \<in> Q" using Q0 ext k by (rule path_props(2))
    have ty: "seg(path(Q),k) \<in> k \<rightarrow> \<omega>" using path nat_subset_omega [OF k] by (rule seg_type)
    have "k \<le> k" using k by simp
    from goodD [OF in_Q ty k this] obtain t where t: "t \<in> U(k)"
      and e: "seg(t,k) = seg(path(Q),k)" by blast
    have "seg(t,k) = t" using node [OF k t] by (rule seg_self)
    with t e show ?thesis by simp
  qed
  then show ?thesis using path by blast
qed

section \<open>The trees T(y)\<close>

text \<open>
  \<open>p\<close> is a fixed bijection from \<open>\<omega> \<times> \<omega>\<close> onto \<open>\<omega>\<close>. The paper writes \<open>[a,m]\<close> for \<open>p`\<langle>a,m\<rangle>\<close>. When
  \<open>c = [a,m]\<close>, \<open>entry(p,c) = a\<close> and \<open>test(p,c) = m\<close>.
\<close>

definition entry :: "[i,i] \<Rightarrow> i"
  where "entry(p,c) \<equiv> fst(converse(p)`c)"

definition test :: "[i,i] \<Rightarrow> i"
  where "test(p,c) \<equiv> snd(converse(p)`c)"

text \<open>
  The nodes of each length, for all \<open>y\<close> at once, by recursion on the length. \<open>L`k`y\<close> is the set of
  nodes of length \<open>k\<close> of \<open>T(y)\<close>, for lengths already treated. Every tree contains the empty
  sequence.
\<close>

definition levels :: "[i,i] \<Rightarrow> i"
  where "levels(p,k) \<equiv> transrec(k, \<lambda>k L. nat_case(
      \<lambda>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). {0},
      \<lambda>k. \<lambda>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). {s \<in> succ(k) \<rightarrow> \<omega>.
            s`0 = 0 \<and>
            (\<lambda>i\<in>k. entry(p, s`succ(i))) \<in> L`k`sh(y) \<and>
            (\<forall>j\<in>k. test(p, s`succ(j)) \<le> k \<longrightarrow>
               \<not> (\<exists>t \<in> L`test(p, s`succ(j))`sh(y). \<forall>i\<in>test(p, s`succ(j)). t`i \<le> y`0`i #+ j))},
      k))"

definition level :: "[i,i,i] \<Rightarrow> i"
  where "level(p,k,y) \<equiv> levels(p,k)`y"

lemma levels_eq:
  "levels(p,k) = nat_case(
      \<lambda>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). {0},
      \<lambda>m. \<lambda>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). {s \<in> succ(m) \<rightarrow> \<omega>.
            s`0 = 0 \<and>
            (\<lambda>i\<in>m. entry(p, s`succ(i))) \<in> (\<lambda>x\<in>k. levels(p,x))`m`sh(y) \<and>
            (\<forall>j\<in>m. test(p, s`succ(j)) \<le> m \<longrightarrow>
               \<not> (\<exists>t \<in> (\<lambda>x\<in>k. levels(p,x))`test(p, s`succ(j))`sh(y).
                    \<forall>i\<in>test(p, s`succ(j)). t`i \<le> y`0`i #+ j))},
      k)"
  by (rule levels_def [THEN def_transrec])

lemma level_0: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>) \<Longrightarrow> level(p,0,y) = {0}"
  unfolding level_def by (subst levels_eq) simp

text \<open>The definition in the paper: the nodes of length \<open>k+1\<close> are the sequences
  \<open>(0, [a_0,m_0], \<dots>, [a_(k-1),m_(k-1)])\<close> that satisfy conditions (1) and (2).\<close>

lemma level_succ:
  assumes y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and k: "k \<in> \<omega>"
  shows "level(p,succ(k),y) = {s \<in> succ(k) \<rightarrow> \<omega>.
            s`0 = 0 \<and>
            (\<lambda>i\<in>k. entry(p, s`succ(i))) \<in> level(p,k,sh(y)) \<and>
            (\<forall>j\<in>k. test(p, s`succ(j)) \<le> k \<longrightarrow>
               \<not> (\<exists>t \<in> level(p, test(p, s`succ(j)), sh(y)). \<forall>i\<in>test(p, s`succ(j)). t`i \<le> y`0`i #+ j))}"
proof -
  have here: "(\<lambda>x\<in>succ(k). levels(p,x))`m = levels(p,m)" if "m \<le> k" for m
    using ltD [OF that] by simp
  have kk: "k \<le> k" using k by simp
  show ?thesis unfolding level_def
    by (subst levels_eq) (simp del: beta_if add: beta y here [OF kk] here cong: imp_cong)
qed

lemma nodeD:
  assumes y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and k: "k \<in> \<omega>" and s: "s \<in> level(p,succ(k),y)"
  shows "s \<in> succ(k) \<rightarrow> \<omega>" "s`0 = 0" "(\<lambda>i\<in>k. entry(p, s`succ(i))) \<in> level(p,k,sh(y))"
    "\<And>j. j \<in> k \<Longrightarrow> test(p, s`succ(j)) \<le> k \<Longrightarrow>
       \<not> (\<exists>t \<in> level(p, test(p, s`succ(j)), sh(y)). \<forall>i\<in>test(p, s`succ(j)). t`i \<le> y`0`i #+ j)"
  using s unfolding level_succ [OF y k] by blast+

lemma nodeI:
  assumes y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and k: "k \<in> \<omega>"
    and "s \<in> succ(k) \<rightarrow> \<omega>" "s`0 = 0" "(\<lambda>i\<in>k. entry(p, s`succ(i))) \<in> level(p,k,sh(y))"
    and "\<And>j. j \<in> k \<Longrightarrow> test(p, s`succ(j)) \<le> k \<Longrightarrow>
       \<not> (\<exists>t \<in> level(p, test(p, s`succ(j)), sh(y)). \<forall>i\<in>test(p, s`succ(j)). t`i \<le> y`0`i #+ j)"
  shows "s \<in> level(p,succ(k),y)"
  unfolding level_succ [OF y k] using assms(3-) by blast

lemma node_type:
  assumes y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and k: "k \<in> \<omega>" and s: "s \<in> level(p,k,y)" shows "s \<in> k \<rightarrow> \<omega>"
  using k
proof (cases rule: natE)
  assume "k = 0" then show ?thesis using s y by (simp add: level_0)
next
  fix m assume m: "m \<in> \<omega>" "k = succ(m)"
  then show ?thesis using s nodeD(1) [OF y m(1)] by simp
qed

lemma succ_in_succ: assumes i: "i \<in> m" and m: "m \<in> \<omega>" shows "succ(i) \<in> succ(m)"
proof -
  have "i < m" using i nat_into_Ord [OF m] by (rule ltI)
  then have "succ(i) \<le> m" by (rule succ_leI)
  then show ?thesis by (rule ltD)
qed

text \<open>Shortening a node gives a node: it preserves (1) by induction, and it can only remove
  requirements in (2).\<close>

lemma level_closed:
  assumes k: "k \<in> \<omega>"
  shows "\<forall>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>s \<in> level(p,k,y). \<forall>m\<in>\<omega>. m \<le> k \<longrightarrow> seg(s,m) \<in> level(p,m,y)"
  using k
proof (induct k rule: nat_induct)
  case 0
  show ?case
  proof (intro ballI impI)
    fix y s m assume y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and "m \<le> 0"
    then have "m = 0" by simp
    then show "seg(s,m) \<in> level(p,m,y)" using y by (simp add: level_0)
  qed
next
  case (succ k)
  show ?case
  proof (intro ballI impI)
    fix y s m
    assume y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and s: "s \<in> level(p,succ(k),y)" and m: "m \<in> \<omega>" and mk: "m \<le> succ(k)"
    note sD = nodeD [OF y succ(1) s]
    from m consider "m = 0" | n where "n \<in> \<omega>" "m = succ(n)" by (blast elim: natE)
    then show "seg(s,m) \<in> level(p,m,y)"
    proof cases
      case 1 then show ?thesis using y by (simp add: level_0)
    next
      case (2 n)
      have nk: "n \<le> k" using mk unfolding 2(2) by simp
      have sub: "n \<subseteq> k" using nk by (rule le_imp_subset)
      have val: "seg(s,succ(n))`succ(i) = s`succ(i)" if "i \<in> n" for i
        using succ_in_succ [OF that 2(1)] by simp
      have "seg(s,succ(n)) \<in> level(p,succ(n),y)"
      proof (rule nodeI [OF y 2(1)])
        show "seg(s,succ(n)) \<in> succ(n) \<rightarrow> \<omega>"
          using sD(1) le_imp_subset [OF mk] unfolding 2(2) by (rule seg_type)
        have "0 \<in> succ(n)" using 2(1) by (intro ltD [OF nat_0_le])
        then show "seg(s,succ(n))`0 = 0" using sD(2) by simp
        have "(\<lambda>i\<in>n. entry(p, seg(s,succ(n))`succ(i))) = seg(\<lambda>i\<in>k. entry(p, s`succ(i)), n)"
          unfolding seg_def [of _ n] using sub val by (intro lam_cong refl) (simp add: subsetD)
        then show "(\<lambda>i\<in>n. entry(p, seg(s,succ(n))`succ(i))) \<in> level(p,n,sh(y))"
          using succ(2) sh_type [OF y] sD(3) 2(1) nk by simp
        fix j assume j: "j \<in> n" and t: "test(p, seg(s,succ(n))`succ(j)) \<le> n"
        from t nk have "test(p, s`succ(j)) \<le> k" unfolding val [OF j] by (rule le_trans)
        with sD(4) [of j] sub j
        show "\<not> (\<exists>t \<in> level(p, test(p, seg(s,succ(n))`succ(j)), sh(y)).
                 \<forall>i\<in>test(p, seg(s,succ(n))`succ(j)). t`i \<le> y`0`i #+ j)"
          unfolding val [OF j] by blast
      qed
      then show ?thesis unfolding 2(2) .
    qed
  qed
qed

section \<open>Branches of the trees\<close>

definition branches :: "[i,i] \<Rightarrow> i"
  where "branches(p,y) \<equiv> {f \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. seg(f,k) \<in> level(p,k,y)}"

lemma branchI: "f \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> (\<And>k. k \<in> \<omega> \<Longrightarrow> seg(f,k) \<in> level(p,k,y)) \<Longrightarrow> f \<in> branches(p,y)"
  by (simp add: branches_def)

lemma branchD: assumes "f \<in> branches(p,y)" shows "f \<in> \<omega> \<rightarrow> \<omega>" "k \<in> \<omega> \<Longrightarrow> seg(f,k) \<in> level(p,k,y)"
  using assms by (simp_all add: branches_def)

lemma code_type:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" and c: "c \<in> \<omega>" shows "entry(p,c) \<in> \<omega>" "test(p,c) \<in> \<omega>"
proof -
  have "converse(p)`c \<in> \<omega> \<times> \<omega>" using bij_is_fun [OF bij_converse_bij [OF p]] c by (rule apply_type)
  then show "entry(p,c) \<in> \<omega>" "test(p,c) \<in> \<omega>" by (auto simp: entry_def test_def)
qed

lemma code_apply:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" and a: "a \<in> \<omega>" and m: "m \<in> \<omega>"
  shows "p`\<langle>a,m\<rangle> \<in> \<omega>" "entry(p, p`\<langle>a,m\<rangle>) = a" "test(p, p`\<langle>a,m\<rangle>) = m"
proof -
  have am: "\<langle>a,m\<rangle> \<in> \<omega> \<times> \<omega>" using a m by simp
  show "p`\<langle>a,m\<rangle> \<in> \<omega>" using bij_is_fun [OF p] am by (rule apply_type)
  have "converse(p)`(p`\<langle>a,m\<rangle>) = \<langle>a,m\<rangle>" using p am by (rule left_inverse_bij)
  then show "entry(p, p`\<langle>a,m\<rangle>) = a" "test(p, p`\<langle>a,m\<rangle>) = m" by (simp_all add: entry_def test_def)
qed

text \<open>If \<open>(0, [a_0,m_0], [a_1,m_1], \<dots>)\<close> is a branch of \<open>T(y)\<close>, then \<open>(a_0, a_1, \<dots>)\<close> is a branch of
  \<open>T(sh y)\<close>.\<close>

lemma branch_shift:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" and y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and g: "g \<in> branches(p,y)"
  shows "(\<lambda>i\<in>\<omega>. entry(p, g`succ(i))) \<in> branches(p, sh(y))"
proof (rule branchI)
  let ?a = "\<lambda>i\<in>\<omega>. entry(p, g`succ(i))"
  have gt: "g`succ(i) \<in> \<omega>" if "i \<in> \<omega>" for i
    using branchD(1) [OF g] nat_succI [OF that] by (rule apply_type)
  show "?a \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) (rule code_type(1) [OF p gt])
  fix k assume k: "k \<in> \<omega>"
  have "seg(g,succ(k)) \<in> level(p,succ(k),y)" using g nat_succI [OF k] by (rule branchD(2))
  then have "(\<lambda>i\<in>k. entry(p, seg(g,succ(k))`succ(i))) \<in> level(p,k,sh(y))" by (rule nodeD(3) [OF y k])
  moreover have "(\<lambda>i\<in>k. entry(p, seg(g,succ(k))`succ(i))) = seg(?a,k)"
    unfolding seg_def [of _ k] using nat_subset_omega [OF k] succ_in_succ [OF _ k]
    by (intro lam_cong refl) (simp add: subsetD)
  ultimately show "seg(?a,k) \<in> level(p,k,sh(y))" by simp
qed

text \<open>If \<open>T(y)\<close> has a branch \<open>g\<close>, no branch \<open>f\<close> of \<open>T(sh y)\<close> satisfies \<open>f \<le>\<^sup>* d_0\<close>, where \<open>d_0 = y`0\<close> is
  the first term of \<open>y\<close>. The test \<open>m_j\<close> on \<open>g\<close> would rule out the first \<open>m_j\<close> terms of \<open>f\<close>.\<close>

lemma branch_escapes:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" and y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    and g: "g \<in> branches(p,y)" and f: "f \<in> branches(p,sh(y))"
  shows "\<not> f \<le>\<^sup>* y`0"
proof
  assume "f \<le>\<^sup>* y`0"
  then obtain M where M: "M \<in> \<omega>" and le: "\<forall>n\<in>\<omega>. M \<le> n \<longrightarrow> f`n \<le> y`0`n" unfolding eventually_le_def ..
  note ft = branchD(1) [OF f]
  have d: "y`0 \<in> \<omega> \<rightarrow> \<omega>" using y nat_0I by (rule apply_type)
  txt \<open>\<open>j\<close> absorbs the finitely many exceptions.\<close>
  let ?j = "max_upto(f,M)"
  have j: "?j \<in> \<omega>" using ft M by (rule max_upto_type)
  have all: "f`i \<le> y`0`i #+ ?j" if i: "i \<in> \<omega>" for i
  proof -
    have di: "y`0`i \<in> \<omega>" using d i by (rule apply_type)
    from nat_into_Ord [OF i] nat_into_Ord [OF M] show ?thesis
    proof (rule Ord_linear_le)
      assume "i \<le> M"
      then have "f`i \<le> ?j" using ft M by (intro max_upto_upper)
      also have "?j \<le> y`0`i #+ ?j" using j by (rule add_le_self2)
      finally show ?thesis .
    next
      assume "M \<le> i"
      then have "f`i \<le> y`0`i" using le i by blast
      also have "y`0`i \<le> y`0`i #+ ?j" using di by (rule add_le_self)
      finally show ?thesis .
    qed
  qed
  let ?m = "test(p, g`succ(?j))"
  have m: "?m \<in> \<omega>"
    using apply_type [OF branchD(1) [OF g] nat_succI [OF j]] by (rule code_type(2) [OF p])
  let ?k = "succ(?j) \<union> ?m"
  have k: "?k \<in> \<omega>" using j m by (intro Un_nat_type) simp_all
  have o: "Ord(succ(?j))" "Ord(?m)" using j m by simp_all
  have "succ(?j) \<le> ?k" using o by (rule Un_upper1_le)
  then have jk: "?j \<in> ?k" by (blast intro: ltD succ_leE)
  have mk: "?m \<le> ?k" using o by (rule Un_upper2_le)
  have node: "seg(g,succ(?k)) \<in> level(p,succ(?k),y)" using g nat_succI [OF k] by (rule branchD(2))
  have val: "seg(g,succ(?k))`succ(?j) = g`succ(?j)" using succ_in_succ [OF jk k] by (rule seg_apply)
  have "\<not> (\<exists>t \<in> level(p, ?m, sh(y)). \<forall>i\<in>?m. t`i \<le> y`0`i #+ ?j)"
    using nodeD(4) [OF y k node jk] mk unfolding val by blast
  moreover have "seg(f,?m) \<in> level(p,?m,sh(y))" using f m by (rule branchD(2))
  moreover have "\<forall>i\<in>?m. seg(f,?m)`i \<le> y`0`i #+ ?j"
    using all nat_subset_omega [OF m] by (simp add: subsetD)
  ultimately show False by blast
qed

text \<open>Some tree \<open>T_n = T(sh^n y)\<close> has a branch. If none had, the sequences \<open>c_n\<close> built below would
  be branches after all.\<close>

lemma some_tree_has_branch:
  assumes p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" and y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
  shows "\<exists>n\<in>\<omega>. branches(p, sh^n (y)) \<noteq> 0"
proof (rule ccontr)
  assume "\<not> (\<exists>n\<in>\<omega>. branches(p, sh^n (y)) \<noteq> 0)"
  then have none: "branches(p, sh^n (y)) = 0" if "n \<in> \<omega>" for n using that by blast
  have Y: "sh^n (y) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" if "n \<in> \<omega>" for n using that y by (rule sh_iter_type)
  have d: "(sh^n (y))`0 \<in> \<omega> \<rightarrow> \<omega>" if "n \<in> \<omega>" for n using Y [OF that] nat_0I by (rule apply_type)
  txt \<open>The nodes \<open>t\<close> of \<open>T_(n+1)\<close> with \<open>t(i) \<le> d_n(i) + j\<close> omit some length; \<open>mm(n,j)\<close> is the least.\<close>
  let ?omit = "\<lambda>n j m. m \<in> \<omega> \<and> \<not> (\<exists>t \<in> level(p, m, sh(sh^n (y))). \<forall>i\<in>m. t`i \<le> (sh^n (y))`0`i #+ j)"
  have omits: "\<exists>m. ?omit(n,j,m)" if n: "n \<in> \<omega>" and j: "j \<in> \<omega>" for n j
  proof (rule ccontr)
    assume no: "\<not> (\<exists>m. ?omit(n,j,m))"
    let ?y' = "sh(sh^n (y))"
    let ?g = "\<lambda>i\<in>\<omega>. (sh^n (y))`0`i #+ j"
    let ?U = "\<lambda>m. {t \<in> level(p,m,?y'). \<forall>i\<in>m. t`i \<le> (sh^n (y))`0`i #+ j}"
    have y': "?y' \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using Y [OF n] by (rule sh_type)
    have "\<exists>f \<in> \<omega> \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. seg(f,k) \<in> ?U(k)"
    proof (rule bounded_tree_has_branch)
      show "?g \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
      fix k assume k: "k \<in> \<omega>"
      show "?U(k) \<noteq> 0" using no k by blast
      fix t assume t: "t \<in> ?U(k)"
      show "t \<in> k \<rightarrow> \<omega>" using t node_type [OF y' k] by blast
      show "t`i \<le> ?g`i" if "i \<in> k" for i using t that nat_subset_omega [OF k] by (simp add: subsetD)
      show "seg(t,m) \<in> ?U(m)" if m: "m \<le> k" for m
      proof -
        have "m \<in> \<omega>" using m k by (rule le_in_nat)
        moreover have "m \<subseteq> k" using m by (rule le_imp_subset)
        ultimately show ?thesis using t y' m level_closed [OF k] by (auto simp: subsetD)
      qed
    qed
    then have "\<exists>f. f \<in> branches(p,?y')" by (auto intro: branchI)
    moreover have "branches(p,?y') = 0" using none [OF nat_succI [OF n]] by simp
    ultimately show False by blast
  qed
  define mm where "mm \<equiv> \<lambda>n j. \<mu> m. ?omit(n,j,m)"
  have mm: "?omit(n,j,mm(n,j))" if n: "n \<in> \<omega>" and j: "j \<in> \<omega>" for n j
  proof -
    from omits [OF n j] obtain m where m: "?omit(n,j,m)" ..
    then have "Ord(m)" by (blast intro: nat_into_Ord)
    with m show ?thesis unfolding mm_def by (rule LeastI [where P = "\<lambda>m. ?omit(n,j,m)"])
  qed
  txt \<open>The sequences \<open>c_n(0) = 0\<close>, \<open>c_n(i+1) = [c_(n+1)(i), m_(n,i)]\<close>, for all \<open>n\<close> at once\<close>
  define C where "C \<equiv> \<lambda>i. nat_rec(i, \<lambda>n\<in>\<omega>. 0, \<lambda>i c. \<lambda>n\<in>\<omega>. p`\<langle>c`succ(n), mm(n,i)\<rangle>)"
  have C0: "C(0)`n = 0" if "n \<in> \<omega>" for n using that by (simp add: C_def nat_rec_0)
  have CS: "C(succ(i))`n = p`\<langle>C(i)`succ(n), mm(n,i)\<rangle>" if "i \<in> \<omega>" "n \<in> \<omega>" for i n
    using that by (simp add: C_def nat_rec_succ)
  have Ct: "\<forall>n\<in>\<omega>. C(i)`n \<in> \<omega>" if "i \<in> \<omega>" for i
    using that
  proof (induct i rule: nat_induct)
    case 0 show ?case by (simp add: C0)
  next
    case (succ i)
    then show ?case using mm by (simp add: CS code_apply(1) [OF p])
  qed
  have nodes: "\<forall>n\<in>\<omega>. (\<lambda>i\<in>k. C(i)`n) \<in> level(p, k, sh^n (y))" if "k \<in> \<omega>" for k
    using that
  proof (induct k rule: nat_induct)
    case 0 show ?case using Y by (simp add: level_0)
  next
    case (succ k)
    note k = succ(1)
    show ?case
    proof
      fix n assume n: "n \<in> \<omega>"
      let ?s = "\<lambda>i\<in>succ(k). C(i)`n"
      have val: "?s`succ(j) = p`\<langle>C(j)`succ(n), mm(n,j)\<rangle>" and jw: "j \<in> \<omega>" if j: "j \<in> k" for j
      proof -
        show jw: "j \<in> \<omega>" using nat_subset_omega [OF k] j by (rule subsetD)
        show "?s`succ(j) = p`\<langle>C(j)`succ(n), mm(n,j)\<rangle>"
          using succ_in_succ [OF j k] CS [OF jw n] by simp
      qed
      have ent: "entry(p, ?s`succ(j)) = C(j)`succ(n)" "test(p, ?s`succ(j)) = mm(n,j)"
        if j: "j \<in> k" for j
        using code_apply(2,3) [OF p] Ct [OF jw [OF j]] mm [OF n jw [OF j]] n
        unfolding val [OF j] by simp_all
      show "?s \<in> level(p, succ(k), sh^n (y))"
      proof (rule nodeI [OF Y [OF n] k])
        show "?s \<in> succ(k) \<rightarrow> \<omega>"
        proof (rule lam_type)
          fix i assume "i \<in> succ(k)"
          then have "i \<in> \<omega>" using nat_subset_omega [OF nat_succI [OF k]] by blast
          then show "C(i)`n \<in> \<omega>" using Ct n by blast
        qed
        have "0 \<in> succ(k)" using k by (intro ltD [OF nat_0_le])
        then show "?s`0 = 0" using C0 [OF n] by simp
        have e: "(\<lambda>i\<in>k. entry(p, ?s`succ(i))) = (\<lambda>i\<in>k. C(i)`succ(n))"
          using ent(1) by (intro lam_cong refl)
        have "(\<lambda>i\<in>k. C(i)`succ(n)) \<in> level(p, k, sh^(succ(n)) (y))"
          using succ(2) nat_succI [OF n] by (rule bspec)
        then have "(\<lambda>i\<in>k. C(i)`succ(n)) \<in> level(p, k, sh(sh^n (y)))" by simp
        then show "(\<lambda>i\<in>k. entry(p, ?s`succ(i))) \<in> level(p, k, sh(sh^n (y)))" unfolding e .
        fix j assume j: "j \<in> k"
        show "\<not> (\<exists>t \<in> level(p, test(p, ?s`succ(j)), sh(sh^n (y))).
                 \<forall>i\<in>test(p, ?s`succ(j)). t`i \<le> (sh^n (y))`0`i #+ j)"
          unfolding ent(2) [OF j] using mm [OF n jw [OF j]] by blast
      qed
    qed
  qed
  have "(\<lambda>i\<in>\<omega>. C(i)`0) \<in> branches(p, sh^0 (y))"
  proof (rule branchI)
    show "(\<lambda>i\<in>\<omega>. C(i)`0) \<in> \<omega> \<rightarrow> \<omega>" using Ct by (intro lam_type) simp
    fix k assume k: "k \<in> \<omega>"
    have e: "seg(\<lambda>i\<in>\<omega>. C(i)`0, k) = (\<lambda>i\<in>k. C(i)`0)"
      unfolding seg_def using nat_subset_omega [OF k] by (intro lam_cong refl) (simp add: subsetD)
    show "seg(\<lambda>i\<in>\<omega>. C(i)`0, k) \<in> level(p, k, sh^0 (y))"
      unfolding e using nodes [OF k] nat_0I by (rule bspec)
  qed
  then show False using none [OF nat_0I] by blast
qed

section \<open>Lemma 5.5\<close>

text \<open>The function \<open>b\<close>: the leftmost branch of \<open>T(y)\<close> if there is one, otherwise the zero function.
  At each step, the leftmost branch takes the least next entry for which the resulting initial
  segment lies on a branch.\<close>

definition leftmost :: "[i,i] \<Rightarrow> i"
  where "leftmost(p,y) \<equiv>
    if branches(p,y) = 0 then (\<lambda>n\<in>\<omega>. 0) else path(\<Union>f\<in>branches(p,y). {seg(f,k). k \<in> \<omega>})"

lemma leftmost_branch:
  assumes ne: "branches(p,y) \<noteq> 0" shows "leftmost(p,y) \<in> branches(p,y)"
proof -
  let ?Q = "\<Union>f\<in>branches(p,y). {seg(f,k). k \<in> \<omega>}"
  have Q: "\<exists>f\<in>branches(p,y). s = seg(f,k)" if s: "s \<in> ?Q" and t: "s \<in> k \<rightarrow> \<omega>" for s k
  proof -
    from s obtain f m where f: "f \<in> branches(p,y)" and m: "m \<in> \<omega>" and e: "s = seg(f,m)" by blast
    have "s \<in> m \<rightarrow> \<omega>" unfolding e using branchD(1) [OF f] nat_subset_omega [OF m] by (rule seg_type)
    then have "m = k" using t by (blast dest: domain_of_fun intro: sym trans)
    then show ?thesis using f e by blast
  qed
  have Q0: "0 \<in> ?Q"
  proof -
    from ne obtain f where "f \<in> branches(p,y)" by blast
    moreover have "0 = seg(f,0)" by simp
    ultimately show ?thesis using nat_0I by blast
  qed
  have ext: "\<exists>c\<in>\<omega>. cons(\<langle>k,c\<rangle>, s) \<in> ?Q" if k: "k \<in> \<omega>" and s: "s \<in> ?Q" and t: "s \<in> k \<rightarrow> \<omega>" for k s
  proof -
    from Q [OF s t] obtain f where f: "f \<in> branches(p,y)" and e: "s = seg(f,k)" ..
    have "cons(\<langle>k,f`k\<rangle>, s) = seg(f,succ(k))" unfolding e by (rule seg_succ [symmetric])
    then have "cons(\<langle>k,f`k\<rangle>, s) \<in> ?Q" using f nat_succI [OF k] by blast
    then show ?thesis using apply_type [OF branchD(1) [OF f] k] by blast
  qed
  have path: "path(?Q) \<in> \<omega> \<rightarrow> \<omega>" using Q0 ext by (rule path_props(1))
  have "path(?Q) \<in> branches(p,y)"
  proof (rule branchI [OF path])
    fix k assume k: "k \<in> \<omega>"
    have in_Q: "seg(path(?Q),k) \<in> ?Q" using Q0 ext k by (rule path_props(2))
    have ty: "seg(path(?Q),k) \<in> k \<rightarrow> \<omega>" using path nat_subset_omega [OF k] by (rule seg_type)
    from Q [OF in_Q ty] obtain f where "f \<in> branches(p,y)" "seg(path(?Q),k) = seg(f,k)" ..
    then show "seg(path(?Q),k) \<in> level(p,k,y)" using branchD(2) [OF _ k] by simp
  qed
  then show ?thesis using ne by (simp add: leftmost_def)
qed

theorem Lemma_5_5:
  "\<exists>b \<in> (\<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)) \<rightarrow> (\<omega> \<rightarrow> \<omega>).
     \<forall>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<not> (\<forall>n\<in>\<omega>. b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n)"
proof -
  have "\<omega> \<times> \<omega> \<approx> \<omega>" using InfCard_nat by (rule InfCard_square_eqpoll)
  then obtain p where p: "p \<in> bij(\<omega> \<times> \<omega>, \<omega>)" unfolding eqpoll_def ..
  let ?b = "\<lambda>y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). leftmost(p,y)"
  show ?thesis
  proof (rule bexI [of _ ?b], intro ballI notI)
    show "?b \<in> (\<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)) \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    proof (rule lam_type)
      fix y
      show "leftmost(p,y) \<in> \<omega> \<rightarrow> \<omega>"
      proof (cases "branches(p,y) = 0")
        case True then show ?thesis by (simp add: leftmost_def lam_type)
      next
        case False then show ?thesis by (rule branchD(1) [OF leftmost_branch])
      qed
    qed
    fix y assume y: "y \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" and all: "\<forall>n\<in>\<omega>. ?b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n"
    from some_tree_has_branch [OF p y] obtain n where n: "n \<in> \<omega>" and ne: "branches(p, sh^n (y)) \<noteq> 0" ..
    from ne obtain g where g: "g \<in> branches(p, sh^n (y))" by blast
    have Y: "sh^n (y) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using n y by (rule sh_iter_type)
    have "branches(p, sh(sh^n (y))) \<noteq> 0" using branch_shift [OF p Y g] by blast
    then have "leftmost(p, sh(sh^n (y))) \<in> branches(p, sh(sh^n (y)))" by (rule leftmost_branch)
    then have "\<not> leftmost(p, sh(sh^n (y))) \<le>\<^sup>* (sh^n (y))`0" by (rule branch_escapes [OF p Y g])
    moreover have "(sh^n (y))`0 = y`n" using sh_iter_apply [OF n] n by simp
    moreover have "?b`(sh^(succ(n)) (y)) = leftmost(p, sh(sh^n (y)))" using sh_type [OF Y] n by simp
    moreover have "?b`(sh^(succ(n)) (y)) \<le>\<^sup>* y`n" using all n ..
    ultimately show False by simp
  qed
qed

end
