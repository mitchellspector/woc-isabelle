theory WOC_Words
  imports "WOC.Tests"
begin

section \<open>The equivalence remark of Section 3, in ZF\<close>

text \<open>Supplement to the formalization of Mitchell Spector's
  "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433). The first two predicates
  include dependence on the first omega members, as in Lemma 3.1 and
  Theorem B. The last two do not require it.\<close>

no_notation digit3 (\<open>3\<close>)

definition has_countdown where
  "has_countdown(\<Lambda>) \<equiv>
    \<exists>d \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). 0 < d`a \<longrightarrow> d`(S(a)) = d`a #- 1) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>c \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(c) \<longrightarrow> d`a = d`c)"

definition has_all_words where
  "has_all_words(\<Lambda>) \<equiv>
    \<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>a' \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(a') \<longrightarrow> c`a = c`a')"

definition has_proper_words where
  "has_proper_words(\<Lambda>,k) \<equiv>
    \<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> k. proper_coloring(\<Lambda>,c) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
              (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)))"

definition has_binary_words where
  "has_binary_words(\<Lambda>) \<equiv>
    \<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> 2.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> 2. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i))"

text \<open>Specialize the construction in Theorem B to a given countdown.\<close>

lemma countdown_to_full:
  assumes \<Lambda>: "Ord(\<Lambda>)" and down: "has_countdown(\<Lambda>)"
  shows "has_all_words(\<Lambda>)"
proof -
  let ?I = "infinite_subsets(\<Lambda>)"
  from down [unfolded has_countdown_def] obtain d where d: "d \<in> ?I \<rightarrow> \<omega>"
    and count: "\<forall>a \<in> ?I. \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    and dep: "\<forall>a \<in> ?I. \<forall>c \<in> ?I. first_members(a) = first_members(c) \<longrightarrow> d`a = d`c"
    by (elim bexE conjE)
  from universal_word obtain v where v: "v \<in> \<omega> \<rightarrow> \<omega>"
    and words: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. v`(r #- i) = s`i)" ..
  interpret ordinal_sets \<Lambda> using \<Lambda> by unfold_locales
  let ?c = "\<lambda>a\<in>?I. v`(d`a)"
  have c: "?c \<in> ?I \<rightarrow> \<omega>" by (rule lam_type) (rule apply_type [OF v apply_type [OF d]])
  show ?thesis unfolding has_all_words_def
  proof (rule bexI [OF _ c], intro conjI ballI impI)
    fix a n s k assume a: "a \<in> ?I" and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> \<omega>" and k: "k \<in> \<omega>"
    from bspec [OF bspec [OF words n] s] obtain r where r: "r \<in> \<omega>" and nr: "n \<le> succ(r)"
      and vs: "\<forall>i\<in>n. v`(r #- i) = s`i" by blast
    from bspec [OF bspec [OF bspec [OF count a] r] k] obtain j where j: "j \<in> \<omega>" and kj: "k \<le> j"
      and dj: "\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i" by blast
    have "\<forall>i\<in>n. ?c`(S^(j #+ i) (a)) = s`i"
    proof
      fix i assume i: "i \<in> n"
      have iw: "i \<in> \<omega>" using i n Ord_nat by (rule Ord_trans)
      have "i < n" using i nat_into_Ord [OF n] by (rule ltI)
      then have "i \<le> r" using nr by (rule lt_trans2)
      then have "d`(S^(j #+ i) (a)) = r #- i" using dj iw by blast
      moreover have "S^(j #+ i) (a) \<in> ?I" using a by (intro iter_in) simp_all
      ultimately show "?c`(S^(j #+ i) (a)) = s`i" using vs i by simp
    qed
    with j kj show "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>n. ?c`(S^(j #+ i) (a)) = s`i)" by blast
  next
    fix a a' assume a: "a \<in> ?I" and a': "a' \<in> ?I" and e: "first_members(a) = first_members(a')"
    then have "d`a = d`a'" using dep by blast
    then show "?c`a = ?c`a'" using a a' by simp
  qed
qed

lemma countdown_to_proper:
  assumes L: "Ord(\<Lambda>)" and k: "3 \<le> k" "k \<le> \<omega>" and down: "has_countdown(\<Lambda>)"
  shows "has_proper_words(\<Lambda>,k)"
  using down unfolding has_countdown_def has_proper_words_def
  by (elim bexE conjE) (rule coloring_from_countdown [OF L k], assumption+)

lemma full_to_binary:
  assumes L: "Ord(\<Lambda>)" and full: "has_all_words(\<Lambda>)"
  shows "has_binary_words(\<Lambda>)"
proof -
  interpret ordinal_sets \<Lambda> using L by unfold_locales
  let ?I = "infinite_subsets(\<Lambda>)"
  from full [unfolded has_all_words_def] obtain c where
    words: "\<forall>a\<in>?I. \<forall>n\<in>\<omega>. \<forall>s\<in>n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)"
    by (elim bexE conjE)
  let ?b = "\<lambda>a\<in>?I. c`a mod 2"
  have b: "?b \<in> ?I \<rightarrow> 2" by (rule lam_type) (rule mod_2_in)
  have parity: "u mod 2 = u" if "u \<in> 2" for u using that by auto
  show ?thesis unfolding has_binary_words_def
  proof (rule bexI [OF _ b], intro ballI)
    fix a n s k assume a: "a \<in> ?I" and n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> 2" and k: "k \<in> \<omega>"
    have sw: "s \<in> n \<rightarrow> \<omega>" by (rule fun_weaken_type [OF s]) auto
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] n] sw] k]
    obtain j where j: "j \<in> \<omega>" and kj: "k \<le> j" and cj: "\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i" by blast
    show "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>n. ?b`(S^(j #+ i) (a)) = s`i)"
    proof (rule bexI [OF _ j], rule conjI [OF kj], intro ballI)
      fix i assume i: "i \<in> n"
      have "S^(j #+ i) (a) \<in> ?I" using a by (intro iter_in) simp_all
      then show "?b`(S^(j #+ i) (a)) = s`i" using bspec [OF cj i] parity [OF apply_type [OF s i]] by simp
    qed
  qed
qed

context ordinal_sets
begin

lemma first_infinite:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)"
  shows "first_members(a) \<in> infinite_subsets(\<Lambda>)"
proof -
  let ?A = "first_members(a)"
  have "\<not> Finite(?A)"
  proof
    assume f: "Finite(?A)"
    have "\<not> a \<subseteq> ?A" using f infD'(2) [OF a] by (blast intro: subset_Finite)
    then obtain x where x: "x \<in> a - ?A" by blast
    let ?z = "minimum(a - ?A)"
    have z: "?z \<in> a - ?A" unfolding minimum_def
      by (rule LeastI [where P = "\<lambda>x. x \<in> a - ?A", OF x]) (use x in \<open>blast intro: member_Ord [OF a]\<close>)
    have "a \<inter> ?z \<subseteq> ?A"
    proof
      fix y assume y: "y \<in> a \<inter> ?z"
      have yz: "y < ?z" using y z by (blast intro: ltI member_Ord [OF a])
      show "y \<in> ?A"
      proof (rule ccontr)
        assume "y \<notin> ?A"
        with y have yy: "y \<in> a - ?A" by blast
        have "?z \<le> y" unfolding minimum_def
          by (rule Least_le [where P = "\<lambda>x. x \<in> a - ?A", OF yy]) (use y in \<open>blast intro: member_Ord [OF a]\<close>)
        with yz show False by (blast dest: le_imp_not_lt)
      qed
    qed
    then have "Finite(a \<inter> ?z)" using f by (rule subset_Finite)
    with z show False by (simp add: first_members_def)
  qed
  then show ?thesis using infD'(1) [OF a] by (auto simp: infinite_subsets_def first_members_def)
qed

lemma first_commute:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)"
  shows "first_members(S(a)) = S(first_members(a))"
proof -
  have m: "minimum(first_members(a)) = minimum(a)"
    using elt_first_members [OF a nat_0I] by (simp add: elt_def)
  have f: "Finite(S(a) \<inter> x) \<longleftrightarrow> Finite(a \<inter> x)" for x
  proof -
    have "S(a) \<inter> x = (a \<inter> x) - {minimum(a)}" by (auto simp: S_def)
    then show ?thesis by (auto intro: Diff_sing_Finite Finite_Diff)
  qed
  have "first_members(S(a)) = {x\<in>S(a). Finite(a \<inter> x)}" by (simp add: first_members_def f)
  also have "... = S(first_members(a))" unfolding S_def m by (auto simp: first_members_def)
  finally show ?thesis .
qed

lemma first_iter:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" and j: "j \<in> \<omega>"
  shows "first_members(S^j (a)) = S^j (first_members(a))"
  using j by (induct j rule: nat_induct) (simp_all add: first_commute iter_in a)

text \<open>Wait for the first marker on the orbit of the first omega members.
  Marker-free blocks of arbitrary lengths give unbounded waits.\<close>

lemma marker_countdown:
  assumes hit: "\<And>a. a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> \<exists>j\<in>\<omega>. c`(S^j (a)) = m"
    and gap: "\<And>a r. a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> r \<in> \<omega> \<Longrightarrow> \<exists>j\<in>\<omega>. \<forall>i\<in>r. c`(S^(j #+ i) (a)) \<noteq> m"
  shows "has_countdown(\<Lambda>)"
proof -
  let ?I = "infinite_subsets(\<Lambda>)"
  let ?h = "\<lambda>a. \<mu> n. c`(S^n (first_members(a))) = m"
  let ?d = "\<lambda>a\<in>?I. ?h(a)"
  have props: "?h(a) \<in> \<omega>" "c`(S^(?h(a)) (first_members(a))) = m" if a: "a \<in> ?I" for a
  proof -
    from hit [OF first_infinite [OF a]] obtain j where j: "j \<in> \<omega>" and e: "c`(S^j (first_members(a))) = m" ..
    have "?h(a) \<le> j" using e nat_into_Ord [OF j]
      by (rule Least_le [where P = "\<lambda>n. c`(S^n (first_members(a))) = m"])
    then show "?h(a) \<in> \<omega>" using j by (rule le_in_nat)
    show "c`(S^(?h(a)) (first_members(a))) = m" using e nat_into_Ord [OF j]
      by (rule LeastI [where P = "\<lambda>n. c`(S^n (first_members(a))) = m"])
  qed
  have step: "?h(S(a)) = ?h(a) #- 1" if a: "a \<in> ?I" and pos: "0 < ?h(a)" for a
  proof -
    let ?b = "first_members(a)"
    let ?t = "?h(S(a))"
    note t = props [OF S_in [OF a]]
    have shift: "S^n (first_members(S(a))) = S^(succ(n)) (?b)" if "n \<in> \<omega>" for n
      using iterates_commute [OF that, of S ?b] by (simp add: first_commute a)
    have "?h(a) = succ(?t)"
    proof (rule Least_equality)
      show "c`(S^(succ(?t)) (?b)) = m" using t(2) unfolding shift [OF t(1)] .
      show "Ord(succ(?t))" using t(1) by simp
      fix x assume x: "x < succ(?t)"
      then have xw: "x \<in> \<omega>" using nat_succI [OF t(1)] by (rule lt_nat_in_nat)
      show "\<not> c`(S^x (?b)) = m"
      proof
        assume e: "c`(S^x (?b)) = m"
        show False
        proof (cases "x = 0")
          case True
          with e have "c`(S^0 (?b)) = m" by simp
          then show False using pos by (rule less_LeastE [where P = "\<lambda>n. c`(S^n (?b)) = m"])
        next
          case False
          with xw obtain y where y: "y \<in> \<omega>" and xy: "x = succ(y)" by (blast elim: natE)
          have less: "y < ?t" using x unfolding xy by simp
          have "c`(S^y (first_members(S(a)))) = m" using e unfolding shift [OF y] xy .
          then show False using less by (rule less_LeastE [where P = "\<lambda>n. c`(S^n (first_members(S(a)))) = m"])
        qed
      qed
    qed
    then show ?thesis using t(1) by simp
  qed
  have large: "\<exists>j\<in>\<omega>. r \<le> ?h(S^j (a))" if a: "a \<in> ?I" and r: "r \<in> \<omega>" for a r
  proof -
    from gap [OF first_infinite [OF a] r] obtain j where j: "j \<in> \<omega>"
      and block: "\<forall>i\<in>r. c`(S^(j #+ i) (first_members(a))) \<noteq> m" ..
    let ?t = "?h(S^j (a))"
    note t = props [OF iter_in [OF j a]]
    have add: "S^i (first_members(S^j (a))) = S^(j #+ i) (first_members(a))" if "i \<in> \<omega>" for i
      using that by (induct i rule: nat_induct) (simp_all add: first_iter a j)
    show ?thesis
    proof (rule bexI [OF _ j], rule not_lt_imp_le [OF _ nat_into_Ord [OF t(1)] nat_into_Ord [OF r]])
      show "\<not> ?t < r"
      proof
        assume "?t < r"
        then have "?t \<in> r" by (rule ltD)
        from bspec [OF block this] t(2) show False unfolding add [OF t(1)] by contradiction
      qed
    qed
  qed
  have d: "?d \<in> ?I \<rightarrow> \<omega>" by (rule lam_type) (rule props(1))
  show ?thesis unfolding has_countdown_def
  proof (rule bexI [OF _ d], intro conjI ballI impI)
    fix a assume a: "a \<in> ?I" and p: "0 < ?d`a"
    have "0 < ?h(a)" using p a by simp
    then show "?d`(S(a)) = ?d`a #- 1" using step [OF a] a S_in [OF a] by simp
  next
    fix a r k assume a: "a \<in> ?I" and r: "r \<in> \<omega>" and k: "k \<in> \<omega>"
    show "\<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> ?d`(S^(j #+ i) (a)) = r #- i)"
      using countdown [where d="?h" and T=S, OF S_in props(1) step large [OF a] a r k]
      by (simp add: iter_in a)
  next
    fix a b assume "a \<in> ?I" "b \<in> ?I" "first_members(a) = first_members(b)"
    then show "?d`a = ?d`b" by simp
  qed
qed

end

text \<open>Use 1 as marker and blocks of zeros in the binary case. Use 2 and
  alternating zeros and ones for proper words. The all-words case
  reduces to the binary case by taking parity.\<close>

lemma binary_to_countdown:
  assumes L: "Ord(\<Lambda>)" and binary: "has_binary_words(\<Lambda>)"
  shows "has_countdown(\<Lambda>)"
proof -
  interpret ordinal_sets \<Lambda> using L by unfold_locales
  let ?I = "infinite_subsets(\<Lambda>)"
  from binary [unfolded has_binary_words_def] obtain c where
    words: "\<forall>a\<in>?I. \<forall>n\<in>\<omega>. \<forall>s\<in>n \<rightarrow> 2. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)" ..
  show ?thesis
  proof (rule marker_countdown [where c=c and m=1])
    fix a assume a: "a \<in> ?I"
    let ?s = "\<lambda>i\<in>1. 1"
    have one: "1 \<in> \<omega>" by simp
    have s: "?s \<in> 1 \<rightarrow> 2" by (rule lam_type) simp
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] one] s] nat_0I]
    obtain j where j: "j \<in> \<omega>" and w: "\<forall>i\<in>1. c`(S^(j #+ i) (a)) = ?s`i" by blast
    have "0 \<in> 1" by simp
    from bspec [OF w this] have "c`(S^j (a)) = 1" using j by simp
    then show "\<exists>j\<in>\<omega>. c`(S^j (a)) = 1" using j by blast
  next
    fix a r assume a: "a \<in> ?I" and r: "r \<in> \<omega>"
    let ?s = "\<lambda>i\<in>r. 0"
    have s: "?s \<in> r \<rightarrow> 2" by (rule lam_type) simp
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] r] s] nat_0I]
    obtain j where j: "j \<in> \<omega>" and w: "\<forall>i\<in>r. c`(S^(j #+ i) (a)) = ?s`i" by blast
    show "\<exists>j\<in>\<omega>. \<forall>i\<in>r. c`(S^(j #+ i) (a)) \<noteq> 1"
    proof (rule bexI [OF _ j], intro ballI)
      fix i assume i: "i \<in> r"
      show "c`(S^(j #+ i) (a)) \<noteq> 1" using bspec [OF w i] i by simp
    qed
  qed
qed

lemma proper_to_countdown:
  assumes L: "Ord(\<Lambda>)" and k: "3 \<le> k" and proper: "has_proper_words(\<Lambda>,k)"
  shows "has_countdown(\<Lambda>)"
proof -
  interpret ordinal_sets \<Lambda> using L by unfold_locales
  let ?I = "infinite_subsets(\<Lambda>)"
  from proper [unfolded has_proper_words_def] obtain c where
    words: "\<forall>a\<in>?I. \<forall>n\<in>\<omega>. \<forall>s\<in>n \<rightarrow> k. proper_word(n,s) \<longrightarrow>
      (\<forall>q\<in>\<omega>. \<exists>j\<in>\<omega>. q \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i))"
    by (elim bexE conjE)
  have two: "2 \<in> k" using le_imp_subset [OF k] by auto
  have sub: "2 \<subseteq> k" using le_imp_subset [OF k] by auto
  show ?thesis
  proof (rule marker_countdown [where c=c and m=2])
    fix a assume a: "a \<in> ?I"
    let ?s = "\<lambda>i\<in>1. 2"
    have one: "1 \<in> \<omega>" by simp
    have s: "?s \<in> 1 \<rightarrow> k" by (rule lam_type) (rule two)
    have pw: "proper_word(1,?s)" by (auto simp: proper_word_def)
    from bspec [OF mp [OF bspec [OF bspec [OF bspec [OF words a] one] s] pw] nat_0I]
    obtain j where j: "j \<in> \<omega>" and w: "\<forall>i\<in>1. c`(S^(j #+ i) (a)) = ?s`i" by blast
    have "0 \<in> 1" by simp
    from bspec [OF w this] have "c`(S^j (a)) = 2" using j by simp
    then show "\<exists>j\<in>\<omega>. c`(S^j (a)) = 2" using j by blast
  next
    fix a r assume a: "a \<in> ?I" and r: "r \<in> \<omega>"
    let ?s = "\<lambda>i\<in>r. i mod 2"
    have s: "?s \<in> r \<rightarrow> k" by (rule lam_type) (rule subsetD [OF sub mod_2_in])
    have pw: "proper_word(r,?s)"
      unfolding proper_word_def
    proof (intro ballI impI)
      fix i assume i: "i \<in> \<omega>" and si: "succ(i) \<in> r"
      have ir: "i \<in> r" by (rule Ord_trans [OF succI1 si nat_into_Ord [OF r]])
      show "?s`i \<noteq> ?s`succ(i)" using ir si parity_step [OF i] by auto
    qed
    from bspec [OF mp [OF bspec [OF bspec [OF bspec [OF words a] r] s] pw] nat_0I]
    obtain j where j: "j \<in> \<omega>" and w: "\<forall>i\<in>r. c`(S^(j #+ i) (a)) = ?s`i" by blast
    show "\<exists>j\<in>\<omega>. \<forall>i\<in>r. c`(S^(j #+ i) (a)) \<noteq> 2"
    proof (rule bexI [OF _ j], intro ballI)
      fix i assume i: "i \<in> r"
      have "i mod 2 \<noteq> 2" using mod_2_in [of i] by auto
      then show "c`(S^(j #+ i) (a)) \<noteq> 2" using bspec [OF w i] i by simp
    qed
  qed
qed

text \<open>The four existence assertions are equivalent in ZF. No coherence is
  assumed between the witnesses to the three coloring statements.
  The result holds for every ordinal, vacuously for finite ordinals.\<close>

theorem word_equivalence:
  assumes L: "Ord(\<Lambda>)" and k: "3 \<le> k" "k \<le> \<omega>"
  shows "(has_countdown(\<Lambda>) \<longleftrightarrow> has_all_words(\<Lambda>)) \<and>
         (has_countdown(\<Lambda>) \<longleftrightarrow> has_proper_words(\<Lambda>,k)) \<and>
         (has_countdown(\<Lambda>) \<longleftrightarrow> has_binary_words(\<Lambda>))"
  using countdown_to_full [OF L] countdown_to_proper [OF L k]
    full_to_binary [OF L] binary_to_countdown [OF L] proper_to_countdown [OF L k(1)]
  by blast

thm_oracles word_equivalence

text \<open>Repeat the proof and axiom checks from Statements for this supplement.\<close>

ML \<open>
let
  val thy = \<^theory>;
  fun check what bad =
    if null bad then writeln ("Checked: " ^ what)
    else error ("NOT TRUE: " ^ what ^ "\nExceptions: " ^ commas (sort_distinct string_ord bad));

  (* everything that is proved in this file *)
  val facts = Global_Theory.dest_thms true (Theory.parents_of thy) thy
    |> map (fn (((name, _), _), th) => (Long_Name.base_name name, Thm.transfer thy th));

  (* 1. proofs *)
  val _ = check "there are no unproved steps"
    (map #1 (filter_out (fn (_, th) => null (Thm_Deps.all_oracles [th])) facts));
  val _ = check "there are no hidden hypotheses"
    (map #1 (filter_out (fn (_, th) => null (Thm.hyps_of th)) facts));

  (* 2. axioms *)
  fun names (theory_name, list) = map (Long_Name.qualify theory_name) list;
  val logic = maps names
    [("Pure", ["reflexive", "symmetric", "transitive", "combination", "abstract_rule", "equal_intr", "equal_elim"]),
     ("IFOL", ["refl", "subst", "conjI", "conjunct1", "conjunct2", "disjI1", "disjI2", "disjE", "impI", "mp",
       "FalseE", "allI", "spec", "exI", "exE", "eq_reflection", "iff_reflection"]),
     ("FOL", ["classical"])];
  val zf = names ("ZF_Base", ["extension", "foundation", "infinity", "Pow_iff", "Union_iff", "replacement"]);
  val definitions = Defs.all_specifications_of (Theory.defs_of thy) |> maps (map_filter #def o #2);
  val axioms = map #1 (Theory.all_axioms_of thy) |> subtract (op =) definitions;
  val _ = check "the only axioms are those of classical logic and the six ZF axioms"
    (subtract (op =) (List.concat [logic,zf]) axioms);
  val _ = check "the theory AC is not imported"
    (filter (fn a => a = "AC") (map Context.theory_base_name (Theory.nodes_of thy)));
in
  writeln "Checked the ZF equivalence supplement."
end
\<close>

end
