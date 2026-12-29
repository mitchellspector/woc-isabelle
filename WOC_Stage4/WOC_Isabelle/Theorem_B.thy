theory Theorem_B
  imports WOC_Main_Theorem Lemma_3_1_General
begin

text \<open>
  Theorem B of Mitchell Spector, "The Incompatibility of Infinite-Exponent Partition Relations with
  Well-Ordered Choice" (Hexagon 2612.06433), in full. The paper's ordinal \<open>\<lambda>\<close> is called \<open>\<Lambda>\<close> here,
  because \<open>\<lambda>\<close> is a reserved symbol in Isabelle. In ZF + WOC:

    for each ordinal \<open>\<Lambda>\<close> there is one coloring of all the infinite subsets of \<open>\<Lambda>\<close> by natural numbers
      that spells every finite word infinitely often on every forward orbit, and in which the color
      of a set depends only on its first \<open>\<omega>\<close> members (\<open>Theorem_B_coloring\<close>);
    the relations \<open>\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>\<close> and \<open>\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>\<close> fail for all ordinals \<open>\<omega> \<le> \<alpha> \<le> \<beta> \<le> \<Lambda>\<close> (\<open>Theorem_B\<close>);
    for each ordinal \<open>\<Lambda>\<close> there is a coloring of all the infinite subsets of \<open>\<Lambda>\<close> with two colors such
      that every infinite set changes color if a suitable finite initial segment is deleted
      (\<open>Theorem_B_parity\<close>).

  Every step is proved, and the theories imported do not include the axiom of choice.
  WOC_Main_Theorem.thy, Lemma_3_1_General.thy and the files they import have to be in the same
  folder. WOC is defined in Theorem_A_from_Cover.thy, the infinite
  subsets of \<open>\<Lambda>\<close> and the shift \<open>S\<close> in Lemma_3_1.thy, and the first \<open>\<omega>\<close> members in
  Lemma_3_1_General.thy.
\<close>

section \<open>Order types and partition relations\<close>

text \<open>The order type of a set \<open>a\<close> of ordinals\<close>

definition order_type :: "i \<Rightarrow> i"
  where "order_type(a) \<equiv> ordertype(a, Memrel(a))"

text \<open>\<open>[A]\<^sup>\<alpha>\<close>, the set of subsets of \<open>A\<close> of order type \<open>\<alpha>\<close>. In Lemma_3_1.thy the notation \<open>[A]\<^sup>\<omega>\<close> stood
  for the set of all infinite subsets of \<open>A\<close>. From now on it has the paper's meaning.\<close>

no_notation infinite_subsets  (\<open>[_]\<^sup>\<omega>\<close>)

definition subsets_of_type :: "[i,i] \<Rightarrow> i"  (\<open>[_]\<^sup>_\<close> [0,1000] 999)
  where "[A]\<^sup>\<alpha> \<equiv> {a \<in> Pow(A). order_type(a) = \<alpha>}"

text \<open>\<open>\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>\<close>: for every coloring \<open>c : [\<Lambda>]\<^sup>\<alpha> \<rightarrow> 2\<close> there is some \<open>H \<in> [\<Lambda>]\<^sup>\<beta>\<close> such that \<open>c\<close> is
  constant on \<open>[H]\<^sup>\<alpha>\<close>. (Lemma_3_1.thy defines \<open>\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>\<close> by itself. The general definition replaces that
  one here, and the two agree: see \<open>arrow_omega\<close> at the end of the file.)\<close>

no_notation omega_arrow  (\<open>\<omega> \<rightarrow> '(\<omega>')\<^sup>\<omega>\<close>)

definition arrow :: "[i,i,i] \<Rightarrow> o"  (\<open>_ \<rightarrow> '(_')\<^sup>_\<close> [61,0,1000] 50)
  where "\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha> \<equiv> \<forall>c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> 2. \<exists>H \<in> [\<Lambda>]\<^sup>\<beta>. \<exists>i \<in> 2. \<forall>a \<in> [H]\<^sup>\<alpha>. c`a = i"

text \<open>\<open>\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>\<close>: for every coloring \<open>c : [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>\<close> there is some \<open>H \<in> [\<Lambda>]\<^sup>\<beta>\<close> such that \<open>c\<close> omits
  some value on \<open>[H]\<^sup>\<alpha>\<close>. Its negation says that some coloring takes every value in \<open>\<omega>\<close> on \<open>[H]\<^sup>\<alpha>\<close>, for
  every \<open>H \<in> [\<Lambda>]\<^sup>\<beta>\<close>.\<close>

definition square_arrow :: "[i,i,i] \<Rightarrow> o"  (\<open>_ \<rightarrow> [_]\<^sup>_\<^bsub>\<omega>\<^esub>\<close> [61,0,1000] 50)
  where "\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub> \<equiv> \<forall>c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>. \<exists>H \<in> [\<Lambda>]\<^sup>\<beta>. \<exists>n \<in> \<omega>. \<forall>a \<in> [H]\<^sup>\<alpha>. c`a \<noteq> n"

lemma succ_in_succ: assumes n: "n \<in> \<omega>" shows "succ(k) \<in> succ(n) \<longleftrightarrow> k \<in> n"
proof
  assume "succ(k) \<in> succ(n)"
  then have "succ(k) < succ(n)" using nat_into_Ord [OF nat_succI [OF n]] by (rule ltI)
  then have "k < n" by simp
  then show "k \<in> n" by (rule ltD)
next
  assume "k \<in> n"
  then have "k < n" using nat_into_Ord [OF n] by (rule ltI)
  then have "succ(k) < succ(n)" by simp
  then show "succ(k) \<in> succ(n)" by (rule ltD)
qed

lemma type_of_ordinal: "Ord(\<alpha>) \<Longrightarrow> order_type(\<alpha>) = \<alpha>"
  unfolding order_type_def by (rule ordertype_Memrel)

lemma same_type:
  assumes f: "f \<in> bij(a,c)" and c: "well_ord(c, Memrel(c))"
    and pres: "\<And>x y. x \<in> a \<Longrightarrow> y \<in> a \<Longrightarrow> x \<in> y \<longleftrightarrow> f`x \<in> f`y"
  shows "order_type(a) = order_type(c)"
  unfolding order_type_def
proof (rule ordertype_eq [OF ord_isoI c])
  show "f \<in> bij(a,c)" by (rule f)
  fix x y assume "x \<in> a" "y \<in> a"
  then show "\<langle>x,y\<rangle> \<in> Memrel(a) \<longleftrightarrow> \<langle>f`x, f`y\<rangle> \<in> Memrel(c)"
    using pres apply_type [OF bij_is_fun [OF f]] by simp
qed

context ordinal_sets
begin

lemma wo_subset: assumes a: "a \<subseteq> \<Lambda>" shows "well_ord(a, Memrel(a))"
proof -
  have "well_ord(a, Memrel(\<Lambda>))" using well_ord_Memrel [OF \<Lambda>] a by (rule well_ord_subset)
  then have "well_ord(a, Memrel(\<Lambda>) \<inter> a \<times> a)" by (rule well_ord_Int_iff [THEN iffD2])
  moreover have "Memrel(\<Lambda>) \<inter> a \<times> a = Memrel(a)" using a unfolding Memrel_def by blast
  ultimately show ?thesis by simp
qed

lemma Ord_type: "a \<subseteq> \<Lambda> \<Longrightarrow> Ord(order_type(a))"
  unfolding order_type_def by (rule Ord_ordertype [OF wo_subset])

text \<open>The order isomorphism from \<open>a\<close> onto its order type\<close>

lemma collapse:
  assumes a: "a \<subseteq> \<Lambda>"
  shows "\<exists>h \<in> bij(a, order_type(a)). \<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y"
proof -
  let ?h = "ordermap(a, Memrel(a))"
  have iso: "?h \<in> ord_iso(a, Memrel(a), order_type(a), Memrel(order_type(a)))"
    unfolding order_type_def using wo_subset [OF a] by (rule ordertype_ord_iso)
  then have bij: "?h \<in> bij(a, order_type(a))" by (rule ord_iso_is_bij)
  have "\<forall>x\<in>a. \<forall>y\<in>a. \<langle>x,y\<rangle> \<in> Memrel(a) \<longleftrightarrow> \<langle>?h`x, ?h`y\<rangle> \<in> Memrel(order_type(a))"
    using iso by (simp add: ord_iso_def)
  then have "\<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> ?h`x \<in> ?h`y" using apply_type [OF bij_is_fun [OF bij]] by simp
  then show ?thesis using bij ..
qed

text \<open>A set of order type at least \<open>\<alpha>\<close> has an initial segment of order type \<open>\<alpha>\<close>.\<close>

lemma initial_segment:
  assumes H: "H \<subseteq> \<Lambda>" and \<alpha>: "\<alpha> \<le> order_type(H)" shows "\<exists>a. a \<subseteq> H \<and> order_type(a) = \<alpha>"
proof -
  from collapse [OF H] obtain h where h: "h \<in> bij(H, order_type(H))"
    and pres: "\<forall>x\<in>H. \<forall>y\<in>H. x \<in> y \<longleftrightarrow> h`x \<in> h`y" ..
  have o\<alpha>: "Ord(\<alpha>)" using \<alpha> by (rule lt_Ord)
  have sub: "\<alpha> \<subseteq> order_type(H)" using \<alpha> by (rule le_imp_subset)
  let ?a = "{x \<in> H. h`x \<in> \<alpha>}"
  have "(\<lambda>x\<in>?a. h`x) \<in> bij(?a, \<alpha>)" unfolding bij_def inj_def surj_def
  proof (intro IntI CollectI ballI impI)
    show "(\<lambda>x\<in>?a. h`x) \<in> ?a \<rightarrow> \<alpha>" by (rule lam_type) simp
    then show "(\<lambda>x\<in>?a. h`x) \<in> ?a \<rightarrow> \<alpha>" .
    fix x y assume "x \<in> ?a" "y \<in> ?a" "(\<lambda>x\<in>?a. h`x)`x = (\<lambda>x\<in>?a. h`x)`y"
    then have "x \<in> H" "y \<in> H" "h`x = h`y" by simp_all
    then show "x = y" by (blast intro: inj_apply_equality [OF bij_is_inj [OF h]])
  next
    fix \<beta> assume \<beta>: "\<beta> \<in> \<alpha>"
    with sub have "\<beta> \<in> order_type(H)" by blast
    with bij_is_surj [OF h] obtain x where "x \<in> H" "h`x = \<beta>" unfolding surj_def by blast
    then show "\<exists>x\<in>?a. (\<lambda>x\<in>?a. h`x)`x = \<beta>" using \<beta> by (intro bexI [of _ x]) simp_all
  qed
  then have "order_type(?a) = order_type(\<alpha>)" using well_ord_Memrel [OF o\<alpha>]
    by (rule same_type) (use pres in simp)
  then have "order_type(?a) = \<alpha>" by (simp add: type_of_ordinal o\<alpha>)
  then show ?thesis by blast
qed

lemma infinite_iff_type:
  assumes a: "a \<subseteq> \<Lambda>" shows "\<not> Finite(a) \<longleftrightarrow> \<omega> \<le> order_type(a)"
proof -
  from collapse [OF a] obtain h where "h \<in> bij(a, order_type(a))" ..
  then have "a \<approx> order_type(a)" unfolding eqpoll_def ..
  then have e: "Finite(a) \<longleftrightarrow> Finite(order_type(a))" by (rule eqpoll_imp_Finite_iff)
  show ?thesis
  proof
    assume "\<not> Finite(a)"
    with e show "\<omega> \<le> order_type(a)" using Ord_type [OF a] by (blast intro: nat_le_infinite_Ord)
  next
    assume "\<omega> \<le> order_type(a)"
    then have "\<omega> \<subseteq> order_type(a)" by (rule le_imp_subset)
    then show "\<not> Finite(a)" using e nat_not_Finite by (blast intro: subset_Finite)
  qed
qed

text \<open>Deleting the least member of an infinite set does not change its order type. The first \<open>\<omega>\<close>
  members move down by one place, and the others keep their places.\<close>

lemma S_order_type:
  assumes a: "a \<in> infinite_subsets(\<Lambda>)" shows "order_type(S(a)) = order_type(a)"
proof -
  let ?\<tau> = "order_type(a)"
  let ?m = "minimum(a)"
  note a\<Lambda> = infD'(1) [OF a]
  from collapse [OF a\<Lambda>] obtain h where h: "h \<in> bij(a, ?\<tau>)"
    and pres: "\<forall>x\<in>a. \<forall>y\<in>a. x \<in> y \<longleftrightarrow> h`x \<in> h`y" ..
  have o\<tau>: "Ord(?\<tau>)" using a\<Lambda> by (rule Ord_type)
  have \<omega>\<tau>: "\<omega> \<subseteq> ?\<tau>" using infinite_iff_type [OF a\<Lambda>] infD'(2) [OF a] by (blast dest: le_imp_subset)
  have ht: "h`x \<in> ?\<tau>" if "x \<in> a" for x using bij_is_fun [OF h] that by (rule apply_type)
  have onto: "\<exists>x\<in>a. h`x = \<beta>" if "\<beta> \<in> ?\<tau>" for \<beta> using bij_is_surj [OF h] that unfolding surj_def by blast
  have m0: "h`?m = 0"
  proof -
    from onto [of 0] \<omega>\<tau> nat_0I obtain x where x: "x \<in> a" and hx: "h`x = 0" by blast
    from min_le [OF a x] have "?m = x"
    proof (rule leE)
      assume "?m < x"
      then have "h`?m \<in> h`x" using pres min_in [OF a] x by (blast dest: ltD)
      with hx show ?thesis by simp
    qed
    with hx show ?thesis by simp
  qed
  let ?p = "\<lambda>\<beta>. if \<beta> \<in> \<omega> then \<beta> #- 1 else \<beta>"
  have pmono: "\<beta> \<in> \<gamma> \<longleftrightarrow> ?p(\<beta>) \<in> ?p(\<gamma>)" if o: "Ord(\<gamma>)" and \<beta>0: "\<beta> \<noteq> 0" and \<gamma>0: "\<gamma> \<noteq> 0" for \<beta> \<gamma>
  proof (cases "\<gamma> \<in> \<omega>")
    case \<gamma>: True
    from \<gamma> \<gamma>0 obtain n where n: "n \<in> \<omega>" "\<gamma> = succ(n)" by (blast elim: natE)
    show ?thesis
    proof (cases "\<beta> \<in> \<omega>")
      case True
      with \<beta>0 obtain k where k: "k \<in> \<omega>" "\<beta> = succ(k)" by (blast elim: natE)
      then show ?thesis using n k by (simp add: succ_in_succ)
    next
      case False
      then have "\<beta> \<notin> \<gamma>" "\<beta> \<notin> n"
        using Ord_trans [OF _ \<gamma> Ord_nat] Ord_trans [OF _ n(1) Ord_nat] by blast+
      then show ?thesis using False \<gamma> n by simp
    qed
  next
    case \<gamma>: False
    have "\<not> \<gamma> < \<omega>" using \<gamma> by (blast dest: ltD)
    then have "\<omega> \<le> \<gamma>" using o by (simp add: not_lt_iff_le)
    then have "\<omega> \<subseteq> \<gamma>" by (rule le_imp_subset)
    then show ?thesis using \<gamma> by auto
  qed
  let ?f = "\<lambda>x\<in>S(a). ?p(h`x)"
  have hS: "x \<in> a \<and> h`x \<noteq> 0 \<and> h`x \<in> ?\<tau>" if "x \<in> S(a)" for x
  proof -
    from that have x: "x \<in> a" and ne: "x \<noteq> ?m" by (auto simp: S_def)
    have "h`x \<noteq> h`?m" using ne bij_is_inj [OF h] x min_in [OF a] unfolding inj_def by blast
    then show ?thesis using x ht m0 by simp
  qed
  have oh: "Ord(h`x)" if "x \<in> S(a)" for x using Ord_in_Ord [OF o\<tau>] hS [OF that] by blast
  have order: "x \<in> y \<longleftrightarrow> ?f`x \<in> ?f`y" if x: "x \<in> S(a)" and y: "y \<in> S(a)" for x y
  proof -
    have "x \<in> y \<longleftrightarrow> h`x \<in> h`y" using pres hS [OF x] hS [OF y] by blast
    moreover have "h`x \<in> h`y \<longleftrightarrow> ?p(h`x) \<in> ?p(h`y)" using oh [OF y] hS [OF x] hS [OF y] by (intro pmono) simp_all
    ultimately have "x \<in> y \<longleftrightarrow> ?p(h`x) \<in> ?p(h`y)" by (rule iff_trans)
    then show ?thesis using x y by simp
  qed
  have "?f \<in> bij(S(a), ?\<tau>)" unfolding bij_def inj_def surj_def
  proof (intro IntI CollectI ballI impI)
    show "?f \<in> S(a) \<rightarrow> ?\<tau>"
    proof (rule lam_type)
      fix x assume "x \<in> S(a)"
      then show "?p(h`x) \<in> ?\<tau>" using hS \<omega>\<tau> by auto
    qed
    then show "?f \<in> S(a) \<rightarrow> ?\<tau>" .
    fix x y assume x: "x \<in> S(a)" and y: "y \<in> S(a)" and e: "?f`x = ?f`y"
    have "Ord(x)" "Ord(y)" using member_Ord [OF a] hS [OF x] hS [OF y] by blast+
    moreover have "x \<notin> y" "y \<notin> x" using order [OF x y] order [OF y x] e by (auto dest: mem_irrefl)
    ultimately show "x = y" by (blast intro: Ord_linear dest: ltD elim: Ord_linear_lt)
  next
    fix \<beta> assume \<beta>: "\<beta> \<in> ?\<tau>"
    let ?\<beta>' = "if \<beta> \<in> \<omega> then succ(\<beta>) else \<beta>"
    have "?\<beta>' \<in> ?\<tau>" using \<beta> \<omega>\<tau> by auto
    from onto [OF this] obtain x where x: "x \<in> a" and hx: "h`x = ?\<beta>'" ..
    have "?\<beta>' \<noteq> 0" by (auto split: split_if)
    then have "x \<noteq> ?m" using hx m0 by auto
    then have xS: "x \<in> S(a)" using x by (simp add: S_def)
    have "?p(?\<beta>') = \<beta>" by (cases "\<beta> \<in> \<omega>") simp_all
    then show "\<exists>x\<in>S(a). ?f`x = \<beta>" using xS hx by (intro bexI [of _ x]) simp_all
  qed
  then have "order_type(S(a)) = order_type(?\<tau>)" using well_ord_Memrel [OF o\<tau>] order by (rule same_type)
  then show ?thesis by (simp add: type_of_ordinal o\<tau>)
qed

lemma iter_order_type:
  "n \<in> \<omega> \<Longrightarrow> a \<in> infinite_subsets(\<Lambda>) \<Longrightarrow> order_type(S^n (a)) = order_type(a)"
  by (induct n rule: nat_induct) (simp_all add: S_order_type iter_in)

end

section \<open>A sequence that contains every finite word\<close>

text \<open>A list of sequences \<open>W(0), W(1), \<dots>\<close> such that every finite sequence of natural numbers is an
  initial segment of some \<open>W(k)\<close>. The sequence \<open>W(k)\<close> is read off from \<open>k\<close> by repeated unpairing.\<close>

lemma list_of_words:
  "\<exists>W \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>k\<in>\<omega>. \<forall>i\<in>n. (W`k)`i = s`i"
proof -
  have "\<omega> \<approx> \<omega> \<times> \<omega>" using InfCard_square_eqpoll [OF InfCard_nat] by (rule eqpoll_sym)
  then obtain q where "q \<in> bij(\<omega>, \<omega> \<times> \<omega>)" unfolding eqpoll_def ..
  then have q: "q \<in> \<omega> \<rightarrow> \<omega> \<times> \<omega>" and onto: "\<And>z. z \<in> \<omega> \<times> \<omega> \<Longrightarrow> \<exists>k\<in>\<omega>. q`k = z"
    by (auto simp: bij_def surj_def)
  let ?nx = "\<lambda>k. snd(q`k)"
  have fq: "fst(q`k) \<in> \<omega>" "snd(q`k) \<in> \<omega>" if "k \<in> \<omega>" for k using apply_type [OF q that] by auto
  have nx: "?nx^i (k) \<in> \<omega>" if "i \<in> \<omega>" "k \<in> \<omega>" for i k
    using that(1) by (induct i rule: nat_induct) (simp_all add: that(2) fq)
  let ?W = "\<lambda>k\<in>\<omega>. \<lambda>i\<in>\<omega>. fst(q`(?nx^i (k)))"
  have W: "?W \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" by (intro lam_type fq nx)
  have "\<forall>s \<in> n \<rightarrow> \<omega>. \<exists>k\<in>\<omega>. \<forall>i\<in>n. (?W`k)`i = s`i" if "n \<in> \<omega>" for n
    using that
  proof (induct n rule: nat_induct)
    case 0 show ?case using nat_0I by blast
  next
    case (succ n)
    show ?case
    proof
      fix s assume s: "s \<in> succ(n) \<rightarrow> \<omega>"
      let ?t = "\<lambda>i\<in>n. s`succ(i)"
      have up: "succ(i) \<in> succ(n)" if "i \<in> n" for i
        using that by (rule succ_in_succ [OF succ(1), THEN iffD2])
      have "?t \<in> n \<rightarrow> \<omega>" by (rule lam_type) (rule apply_type [OF s up])
      with succ(2) obtain k where k: "k \<in> \<omega>" and kt: "\<forall>i\<in>n. (?W`k)`i = ?t`i" by blast
      have "0 < succ(n)" using nat_into_Ord [OF succ(1)] by (simp add: Ord_0_le)
      then have s0: "s`0 \<in> \<omega>" by (rule apply_type [OF s ltD])
      with k obtain l where l: "l \<in> \<omega>" and ql: "q`l = \<langle>s`0, k\<rangle>" using onto by blast
      have "\<forall>i\<in>succ(n). (?W`l)`i = s`i"
      proof
        fix i assume i: "i \<in> succ(n)"
        then have iw: "i \<in> \<omega>" using nat_succI [OF succ(1)] Ord_nat by (rule Ord_trans)
        show "(?W`l)`i = s`i"
        proof (cases "i = 0")
          case True then show ?thesis using l ql by simp
        next
          case False
          with iw obtain j where j: "j \<in> \<omega>" and ij: "i = succ(j)" by (blast elim: natE)
          have jn: "j \<in> n" using i unfolding ij by (rule succ_in_succ [OF succ(1), THEN iffD1])
          have "?nx^succ(j) (l) = ?nx^j (?nx(l))" using iterates_commute [OF j, of ?nx l] by simp
          then have "?nx^i (l) = ?nx^j (k)" unfolding ij by (simp add: ql)
          then have "(?W`l)`i = (?W`k)`j" using iw j k l by simp
          also have "\<dots> = s`succ(j)" using bspec [OF kt jn] jn by simp
          finally show ?thesis unfolding ij .
        qed
      qed
      with l show "\<exists>k\<in>\<omega>. \<forall>i\<in>succ(n). (?W`k)`i = s`i" by blast
    qed
  qed
  then have "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>k\<in>\<omega>. \<forall>i\<in>n. (?W`k)`i = s`i" by blast
  with W show ?thesis by blast
qed

text \<open>A partition of \<open>\<omega>\<close> into intervals \<open>[f(j), f(j+1))\<close> of given lengths \<open>l(j) + 1\<close>\<close>

lemma intervals_of_length:
  assumes l: "l \<in> \<omega> \<rightarrow> \<omega>"
  shows "\<exists>f. normalized(f) \<and> (\<forall>j\<in>\<omega>. f`succ(j) = succ(f`j #+ l`j))"
proof -
  let ?g = "\<lambda>j. nat_rec(j, 0, \<lambda>j m. succ(m #+ l`j))"
  have gS: "?g(succ(j)) = succ(?g(j) #+ l`j)" if "j \<in> \<omega>" for j using that by (rule nat_rec_succ)
  have gw: "?g(j) \<in> \<omega>" if "j \<in> \<omega>" for j
    using that by (induct j rule: nat_induct) (simp_all add: nat_rec_0 nat_rec_succ)
  have up: "?g(j) < ?g(succ(j))" if j: "j \<in> \<omega>" for j
  proof -
    have "?g(j) \<le> ?g(j) #+ l`j" using gw [OF j] by (rule add_le_self)
    then show ?thesis unfolding gS [OF j] .
  qed
  have less: "?g(m) < ?g(n)" if n: "n \<in> \<omega>" and mn: "m < n" for m n
    using n mn
  proof (induct n rule: nat_induct)
    case 0 then show ?case by simp
  next
    case (succ n)
    from succ(3) have "m \<le> n" by simp
    then show ?case
    proof (rule leE)
      assume "m < n"
      then have "?g(m) < ?g(n)" by (rule succ(2))
      then show ?thesis using up [OF succ(1)] by (rule lt_trans)
    next
      assume "m = n" then show ?thesis using up [OF succ(1)] by simp
    qed
  qed
  let ?f = "\<lambda>j\<in>\<omega>. ?g(j)"
  have val: "?f`j = ?g(j)" if "j \<in> \<omega>" for j using that by (rule beta)
  have "normalized(?f)" unfolding normalized_def
  proof (intro conjI ballI impI)
    show "?f \<in> \<omega> \<rightarrow> \<omega>" using gw by (rule lam_type)
    show "?f`0 = 0" unfolding val [OF nat_0I] by (rule nat_rec_0)
    fix m n assume m: "m \<in> \<omega>" and n: "n \<in> \<omega>" and "m < n"
    then show "?f`m < ?f`n" unfolding val [OF m] val [OF n] by (intro less)
  qed
  moreover have "\<forall>j\<in>\<omega>. ?f`succ(j) = succ(?f`j #+ l`j)"
  proof
    fix j assume j: "j \<in> \<omega>"
    show "?f`succ(j) = succ(?f`j #+ l`j)" unfolding val [OF j] val [OF nat_succI [OF j]] by (rule gS [OF j])
  qed
  ultimately show ?thesis by blast
qed

text \<open>
  A sequence \<open>v\<close> that spells every finite word \<open>s\<close> when it is read backwards from some place \<open>r\<close>:
  \<open>v(r - i) = s(i)\<close> for all \<open>i < n\<close>, where \<open>n\<close> is the length of \<open>s\<close>. So \<open>v\<close> contains the reversal of
  every finite word as a block, and therefore it contains every finite word. This is the paper's \<open>u\<close>.
  It consists of blocks \<open>[f(j), f(j+1))\<close>, each of which contains one word, written backwards.
\<close>

lemma universal_word:
  "\<exists>v \<in> \<omega> \<rightarrow> \<omega>. \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. v`(r #- i) = s`i)"
proof -
  from list_of_words obtain W where W: "W \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)"
    and words: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>k\<in>\<omega>. \<forall>i\<in>n. (W`k)`i = s`i" ..
  have "\<omega> \<approx> \<omega> \<times> \<omega>" using InfCard_square_eqpoll [OF InfCard_nat] by (rule eqpoll_sym)
  then obtain q where "q \<in> bij(\<omega>, \<omega> \<times> \<omega>)" unfolding eqpoll_def ..
  then have q: "q \<in> \<omega> \<rightarrow> \<omega> \<times> \<omega>" and onto: "\<And>z. z \<in> \<omega> \<times> \<omega> \<Longrightarrow> \<exists>k\<in>\<omega>. q`k = z"
    by (auto simp: bij_def surj_def)
  have fq: "fst(q`k) \<in> \<omega>" "snd(q`k) \<in> \<omega>" if "k \<in> \<omega>" for k using apply_type [OF q that] by auto
  txt \<open>The block with number \<open>j\<close> has length \<open>l(j) + 1\<close>, where \<open>q(j) = \<langle>k, l(j)\<rangle>\<close>, and spells the first
    terms of \<open>W(k)\<close> backwards.\<close>
  define l where "l \<equiv> \<lambda>j\<in>\<omega>. snd(q`j)"
  have "l \<in> \<omega> \<rightarrow> \<omega>" unfolding l_def by (rule lam_type) (rule fq(2))
  from intervals_of_length [OF this] obtain f where f: "normalized(f)"
    and fS: "\<forall>j\<in>\<omega>. f`succ(j) = succ(f`j #+ l`j)" by blast
  define e where "e(x) \<equiv> f`block_index(f,x) #+ l`block_index(f,x)" for x
  define v where "v \<equiv> \<lambda>x\<in>\<omega>. (W`fst(q`block_index(f,x)))`(e(x) #- x)"
  have "v \<in> \<omega> \<rightarrow> \<omega>" unfolding v_def
  proof (rule lam_type)
    fix x assume "x \<in> \<omega>"
    then have "block_index(f,x) \<in> \<omega>" by (rule block_index_props(1) [OF f])
    then have "W`fst(q`block_index(f,x)) \<in> \<omega> \<rightarrow> \<omega>" by (rule apply_type [OF W fq(1)])
    then show "(W`fst(q`block_index(f,x)))`(e(x) #- x) \<in> \<omega>" by (rule apply_type) simp
  qed
  moreover have "\<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. v`(r #- i) = s`i)" if n: "n \<in> \<omega>" and s: "s \<in> n \<rightarrow> \<omega>" for n s
  proof -
    from words n s obtain k where k: "k \<in> \<omega>" and Wk: "\<forall>i\<in>n. (W`k)`i = s`i" by blast
    from onto [of "\<langle>k,n\<rangle>"] k n obtain j where j: "j \<in> \<omega>" and qj: "q`j = \<langle>k,n\<rangle>" by blast
    have lj: "l`j = n" using j by (simp add: l_def qj)
    have fj: "f`j \<in> \<omega>" using f j by (rule norm_val)
    define r where "r \<equiv> f`j #+ n"
    have r: "r \<in> \<omega>" by (simp add: r_def)
    have fSj: "f`succ(j) = succ(r)" using bspec [OF fS j] by (simp add: r_def lj)
    have nr': "n \<le> r" unfolding r_def using n by (rule add_le_self2)
    then have nr: "n \<le> succ(r)" by (rule leI)
    have "\<forall>i\<in>n. v`(r #- i) = s`i"
    proof
      fix i assume i: "i \<in> n"
      then have "i < n" using nat_into_Ord [OF n] by (rule ltI)
      then have le: "i \<le> n" by (rule leI)
      have iw: "i \<in> \<omega>" using le n by (rule le_in_nat)
      define x where "x \<equiv> r #- i"
      have x: "x \<in> \<omega>" by (simp add: x_def)
      have "i \<le> r" using le nr' by (rule le_trans)
      then have sum: "x #+ i = r" unfolding x_def using r by (rule add_diff_inverse2)
      have "\<not> x < f`j"
      proof
        assume "x < f`j"
        then have "x #+ i < f`j #+ n" using le fj n by (rule add_lt_le_mono)
        then have "r < r" unfolding sum r_def .
        then show False by (rule lt_irrefl)
      qed
      then have lo: "f`j \<le> x" using fj x by (simp add: not_lt_iff_le nat_into_Ord)
      have hi: "x < f`succ(j)" unfolding fSj x_def using r by (rule diff_le_self)
      have ind: "block_index(f,x) = j" using f j lo hi by (rule block_index_eq)
      have "r #- x = (x #+ i) #- x" unfolding sum ..
      then have rx: "r #- x = i" using iw by simp
      have "v`x = (W`fst(q`block_index(f,x)))`(e(x) #- x)" unfolding v_def using x by (rule beta)
      also have "\<dots> = (W`k)`(r #- x)" unfolding ind e_def qj lj r_def by simp
      also have "\<dots> = s`i" unfolding rx using Wk i ..
      finally show "v`(r #- i) = s`i" unfolding x_def .
    qed
    with nr r show ?thesis by blast
  qed
  ultimately show ?thesis by blast
qed

section \<open>Theorem B\<close>

text \<open>WOC gives the cofinal sequences that Lemma 3.1 needs.\<close>

lemma cofinal_sequences_from_WOC:
  assumes woc: "WOC" and \<Lambda>: "Ord(\<Lambda>)"
  shows "\<exists>b. \<forall>\<zeta>. \<zeta> \<le> \<Lambda> \<and> cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)"
proof -
  let ?B = "\<lambda>\<zeta>. {h \<in> Pow(\<omega> \<times> \<zeta>). cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(h,\<zeta>)}"
  have "?B(\<zeta>) \<noteq> 0" for \<zeta>
  proof (cases "cofinality_omega(\<zeta>)")
    case True
    then obtain h where h: "cofinal_seq(h,\<zeta>)" unfolding cofinality_omega_def ..
    then have "h \<in> \<omega> \<rightarrow> \<zeta>" by (simp add: cofinal_seq_def)
    then have "h \<subseteq> \<omega> \<times> \<zeta>" by (rule fun_is_rel)
    with h have "h \<in> ?B(\<zeta>)" by simp
    then show ?thesis by blast
  next
    case False
    then have "0 \<in> ?B(\<zeta>)" by simp
    then show ?thesis by blast
  qed
  with woc Ord_succ [OF \<Lambda>] have "\<exists>b. \<forall>\<zeta>\<in>succ(\<Lambda>). b`\<zeta> \<in> ?B(\<zeta>)" by (rule WOC_choice)
  then obtain b where b: "\<forall>\<zeta>\<in>succ(\<Lambda>). b`\<zeta> \<in> ?B(\<zeta>)" ..
  have "cofinal_seq(b`\<zeta>, \<zeta>)" if "\<zeta> \<le> \<Lambda>" "cofinality_omega(\<zeta>)" for \<zeta>
    using bspec [OF b ltD [OF that(1)]] that(2) by simp
  then show ?thesis by blast
qed

text \<open>
  The coloring in Theorem B. Under WOC, for each ordinal \<open>\<Lambda>\<close> there is one coloring \<open>c\<close> of all the
  infinite subsets of \<open>\<Lambda>\<close> by natural numbers such that

    for every infinite \<open>a \<subseteq> \<Lambda>\<close> and every finite sequence \<open>s\<close> of natural numbers there are infinitely
      many \<open>j\<close> with \<open>c(S^(j+i)(a)) = s(i)\<close> for all \<open>i\<close> less than the length \<open>n\<close> of \<open>s\<close>;
    \<open>c(a)\<close> depends only on the first \<open>\<omega>\<close> members of \<open>a\<close>.
\<close>

theorem Theorem_B_coloring:
  assumes woc: "WOC" and \<Lambda>: "Ord(\<Lambda>)"
  shows "\<exists>c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>.
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)) \<and>
           (\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>a' \<in> infinite_subsets(\<Lambda>).
              first_members(a) = first_members(a') \<longrightarrow> c`a = c`a')"
proof -
  let ?I = "infinite_subsets(\<Lambda>)"
  from Theorem_A [OF woc] obtain F R where wo: "well_ord(F,R)" and F: "unbounded_family(F)" by blast
  from cofinal_sequences_from_WOC [OF woc \<Lambda>]
  obtain b where b: "\<forall>\<zeta>. \<zeta> \<le> \<Lambda> \<and> cofinality_omega(\<zeta>) \<longrightarrow> cofinal_seq(b`\<zeta>, \<zeta>)" ..
  from Lemma_3_1_general [OF \<Lambda> wo F b] obtain d where d: "d \<in> ?I \<rightarrow> \<omega>"
    and count: "\<forall>a \<in> ?I. \<forall>r\<in>\<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>\<omega>. i \<le> r \<longrightarrow> d`(S^(j #+ i) (a)) = r #- i)"
    and dep: "\<forall>a \<in> ?I. \<forall>c \<in> ?I. first_members(a) = first_members(c) \<longrightarrow> d`a = d`c"
    by (elim bexE conjE)
  from universal_word obtain v where v: "v \<in> \<omega> \<rightarrow> \<omega>"
    and words: "\<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<exists>r\<in>\<omega>. n \<le> succ(r) \<and> (\<forall>i\<in>n. v`(r #- i) = s`i)" ..
  interpret ordinal_sets \<Lambda> using \<Lambda> by unfold_locales
  let ?c = "\<lambda>a\<in>?I. v`(d`a)"
  have c: "?c \<in> ?I \<rightarrow> \<omega>" by (rule lam_type) (rule apply_type [OF v apply_type [OF d]])
  show ?thesis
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

text \<open>Let \<open>\<omega> \<le> \<alpha> \<le> \<beta> \<le> \<Lambda>\<close>. On \<open>[\<Lambda>]\<^sup>\<alpha>\<close> the coloring takes every value on \<open>[H]\<^sup>\<alpha>\<close>, for every \<open>H\<close> of order type
  \<open>\<beta>\<close>. Take the initial segment \<open>a\<close> of \<open>H\<close> of order type \<open>\<alpha>\<close>. Its tails \<open>S^j (a)\<close> also have order type
  \<open>\<alpha>\<close>, and every color occurs among them.\<close>

lemma every_color:
  assumes woc: "WOC" and \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<beta>: "\<alpha> \<le> \<beta>" and \<beta>\<Lambda>: "\<beta> \<le> \<Lambda>"
  shows "\<exists>c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>. \<forall>H \<in> [\<Lambda>]\<^sup>\<beta>. \<forall>n\<in>\<omega>. \<exists>a \<in> [H]\<^sup>\<alpha>. c`a = n"
proof -
  have \<Lambda>: "Ord(\<Lambda>)" using \<beta>\<Lambda> by (rule le_Ord2)
  interpret ordinal_sets \<Lambda> using \<Lambda> by unfold_locales
  from Theorem_B_coloring [OF woc \<Lambda>] obtain c where c: "c \<in> infinite_subsets(\<Lambda>) \<rightarrow> \<omega>"
    and words: "\<forall>a \<in> infinite_subsets(\<Lambda>). \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and>
              (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)"
    by (elim bexE conjE)
  have inf: "a \<in> infinite_subsets(\<Lambda>)" if "a \<subseteq> \<Lambda>" "order_type(a) = \<alpha>" for a
    using infinite_iff_type [OF that(1)] \<alpha> that by (simp add: infinite_subsets_def)
  let ?c = "\<lambda>a\<in>[\<Lambda>]\<^sup>\<alpha>. c`a"
  have "?c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>"
    by (rule lam_type) (rule apply_type [OF c], rule inf, simp_all add: subsets_of_type_def)
  moreover have "\<exists>a \<in> [H]\<^sup>\<alpha>. ?c`a = n" if H: "H \<in> [\<Lambda>]\<^sup>\<beta>" and n: "n \<in> \<omega>" for H n
  proof -
    from H have H\<Lambda>: "H \<subseteq> \<Lambda>" and tH: "order_type(H) = \<beta>" by (simp_all add: subsets_of_type_def)
    from initial_segment [OF H\<Lambda>, of \<alpha>] \<alpha>\<beta> tH obtain a where aH: "a \<subseteq> H" and ta: "order_type(a) = \<alpha>"
      by auto
    have a: "a \<in> infinite_subsets(\<Lambda>)" using aH H\<Lambda> ta by (intro inf) blast+
    let ?s = "\<lambda>i\<in>1. n"
    have s: "?s \<in> 1 \<rightarrow> \<omega>" using n by (rule lam_type)
    have one: "1 \<in> \<omega>" by simp
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] one] s] nat_0I]
    obtain j where j: "j \<in> \<omega>" and "\<forall>i\<in>1. c`(S^(j #+ i) (a)) = ?s`i" by blast
    then have cj: "c`(S^j (a)) = n" by simp
    have jH: "S^j (a) \<subseteq> H" using iter_subset [OF j, of a] aH by blast
    have tj: "order_type(S^j (a)) = \<alpha>" using iter_order_type [OF j a] ta by simp
    have "S^j (a) \<in> [H]\<^sup>\<alpha>" using jH tj by (simp add: subsets_of_type_def)
    moreover have "S^j (a) \<in> [\<Lambda>]\<^sup>\<alpha>" using jH H\<Lambda> tj by (auto simp: subsets_of_type_def)
    ultimately show ?thesis using cj by (intro bexI [of _ "S^j (a)"]) simp_all
  qed
  ultimately show ?thesis by blast
qed

text \<open>Theorem B. In ZF + WOC, both partition relations fail for all ordinals \<open>\<omega> \<le> \<alpha> \<le> \<beta> \<le> \<Lambda>\<close>.\<close>

theorem Theorem_B:
  assumes woc: "WOC" and \<alpha>: "\<omega> \<le> \<alpha>" and \<alpha>\<beta>: "\<alpha> \<le> \<beta>" and \<beta>\<Lambda>: "\<beta> \<le> \<Lambda>"
  shows "\<not> (\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>)" "\<not> (\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>)"
proof -
  from every_color [OF woc \<alpha> \<alpha>\<beta> \<beta>\<Lambda>] obtain c where c: "c \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> \<omega>"
    and all: "\<forall>H \<in> [\<Lambda>]\<^sup>\<beta>. \<forall>n\<in>\<omega>. \<exists>a \<in> [H]\<^sup>\<alpha>. c`a = n" ..
  show "\<not> (\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>)"
  proof
    assume "\<Lambda> \<rightarrow> [\<beta>]\<^sup>\<alpha>\<^bsub>\<omega>\<^esub>"
    from bspec [OF this [unfolded square_arrow_def] c]
    obtain H n where "H \<in> [\<Lambda>]\<^sup>\<beta>" "n \<in> \<omega>" "\<forall>a \<in> [H]\<^sup>\<alpha>. c`a \<noteq> n" by blast
    with all show False by blast
  qed
  show "\<not> (\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>)"
  proof
    assume arrow: "\<Lambda> \<rightarrow> (\<beta>)\<^sup>\<alpha>"
    let ?p = "\<lambda>a\<in>[\<Lambda>]\<^sup>\<alpha>. c`a mod 2"
    have "?p \<in> [\<Lambda>]\<^sup>\<alpha> \<rightarrow> 2"
    proof (rule lam_type)
      fix a
      have "c`a mod 2 < 2" by (rule mod_less_divisor) simp_all
      then show "c`a mod 2 \<in> 2" by (rule ltD)
    qed
    from bspec [OF arrow [unfolded arrow_def] this]
    obtain H i where H: "H \<in> [\<Lambda>]\<^sup>\<beta>" and hom: "\<forall>a \<in> [H]\<^sup>\<alpha>. ?p`a = i" by blast
    have sub: "a \<in> [\<Lambda>]\<^sup>\<alpha>" if "a \<in> [H]\<^sup>\<alpha>" for a using H that by (auto simp: subsets_of_type_def)
    from bspec [OF bspec [OF all H] nat_0I] obtain a where a: "a \<in> [H]\<^sup>\<alpha>" and ca: "c`a = 0" ..
    from bspec [OF bspec [OF all H], of 1] obtain a' where a': "a' \<in> [H]\<^sup>\<alpha>" and ca': "c`a' = 1" by auto
    have "?p`a = 0" using sub [OF a] ca by simp
    moreover have "?p`a' = 1" using sub [OF a'] ca' by simp
    ultimately show False using hom a a' by auto
  qed
qed

text \<open>The last remark in the statement of Theorem B: the parity of \<open>c\<close> is a coloring with two colors in
  which every infinite set changes color if a suitable finite initial segment is deleted.\<close>

theorem Theorem_B_parity:
  assumes woc: "WOC" and \<Lambda>: "Ord(\<Lambda>)"
  shows "\<exists>p \<in> infinite_subsets(\<Lambda>) \<rightarrow> 2. \<forall>a \<in> infinite_subsets(\<Lambda>). \<exists>j\<in>\<omega>. p`(S^j (a)) \<noteq> p`a"
proof -
  let ?I = "infinite_subsets(\<Lambda>)"
  interpret ordinal_sets \<Lambda> using \<Lambda> by unfold_locales
  from Theorem_B_coloring [OF woc \<Lambda>] obtain c where c: "c \<in> ?I \<rightarrow> \<omega>"
    and words: "\<forall>a \<in> ?I. \<forall>n\<in>\<omega>. \<forall>s \<in> n \<rightarrow> \<omega>. \<forall>k\<in>\<omega>. \<exists>j\<in>\<omega>. k \<le> j \<and> (\<forall>i\<in>n. c`(S^(j #+ i) (a)) = s`i)"
    by (elim bexE conjE)
  let ?p = "\<lambda>a\<in>?I. c`a mod 2"
  have p: "?p \<in> ?I \<rightarrow> 2"
  proof (rule lam_type)
    fix a
    have "c`a mod 2 < 2" by (rule mod_less_divisor) simp_all
    then show "c`a mod 2 \<in> 2" by (rule ltD)
  qed
  have reach: "\<exists>j\<in>\<omega>. ?p`(S^j (a)) = n mod 2" if a: "a \<in> ?I" and n: "n \<in> \<omega>" for a n
  proof -
    let ?s = "\<lambda>i\<in>1. n"
    have s: "?s \<in> 1 \<rightarrow> \<omega>" using n by (rule lam_type)
    have one: "1 \<in> \<omega>" by simp
    from bspec [OF bspec [OF bspec [OF bspec [OF words a] one] s] nat_0I]
    obtain j where j: "j \<in> \<omega>" and "\<forall>i\<in>1. c`(S^(j #+ i) (a)) = ?s`i" by blast
    then have "c`(S^j (a)) = n" by simp
    then have "?p`(S^j (a)) = n mod 2" using iter_in [OF j a] by simp
    then show ?thesis using j ..
  qed
  have "\<exists>j\<in>\<omega>. ?p`(S^j (a)) \<noteq> ?p`a" if a: "a \<in> ?I" for a
  proof (cases "?p`a = 0")
    case True
    from reach [OF a, of 1] obtain j where "j \<in> \<omega>" "?p`(S^j (a)) = 1 mod 2" by auto
    then show ?thesis using True by (intro bexI [of _ j]) simp_all
  next
    case False
    from reach [OF a nat_0I] obtain j where j: "j \<in> \<omega>" and "?p`(S^j (a)) = 0 mod 2" ..
    from this(2) have p0: "?p`(S^j (a)) = 0" by (rule trans) simp
    have "?p`(S^j (a)) \<noteq> ?p`a"
    proof
      assume "?p`(S^j (a)) = ?p`a"
      from trans [OF sym [OF this] p0] False show False by contradiction
    qed
    then show ?thesis using j ..
  qed
  with p show ?thesis by blast
qed

section \<open>The case \<Lambda> = \<beta> = \<alpha> = \<omega>\<close>

text \<open>For \<open>\<omega>\<close> the general definitions agree with those in Lemma_3_1.thy, so \<open>main_theorem\<close> in
  WOC_Main_Theorem.thy is the case \<open>\<Lambda> = \<beta> = \<alpha> = \<omega>\<close> of Theorem B.\<close>

lemma type_le_omega: assumes x: "x \<subseteq> \<omega>" shows "order_type(x) \<le> \<omega>"
proof -
  interpret ordinal_sets \<omega> by unfold_locales simp
  from collapse [OF x] obtain h where h: "h \<in> bij(x, order_type(x))"
    and pres: "\<forall>y\<in>x. \<forall>z\<in>x. y \<in> z \<longleftrightarrow> h`y \<in> h`z" ..
  have "\<not> \<omega> < order_type(x)"
  proof
    assume less: "\<omega> < order_type(x)"
    then have "\<omega> \<in> order_type(x)" by (rule ltD)
    with bij_is_surj [OF h] obtain z where z: "z \<in> x" and hz: "h`z = \<omega>" unfolding surj_def by blast
    have sub: "\<omega> \<subseteq> order_type(x)" using leI [OF less] by (rule le_imp_subset)
    let ?g = "\<lambda>n\<in>\<omega>. converse(h)`n"
    have inv: "converse(h)`n \<in> x" "h`(converse(h)`n) = n" if "n \<in> \<omega>" for n
    proof -
      have n: "n \<in> order_type(x)" using sub that by blast
      show "converse(h)`n \<in> x" using bij_is_fun [OF bij_converse_bij [OF h]] n by (rule apply_type)
      show "h`(converse(h)`n) = n" using h n by (rule right_inverse_bij)
    qed
    have "?g \<in> inj(\<omega>, z)" unfolding inj_def
    proof (intro CollectI ballI impI)
      show "?g \<in> \<omega> \<rightarrow> z"
      proof (rule lam_type)
        fix n assume n: "n \<in> \<omega>"
        have "h`(converse(h)`n) \<in> h`z" unfolding inv(2) [OF n] hz by (rule n)
        then show "converse(h)`n \<in> z" using pres inv(1) [OF n] z by blast
      qed
      fix m n assume m: "m \<in> \<omega>" and n: "n \<in> \<omega>" and "?g`m = ?g`n"
      then have "h`(converse(h)`m) = h`(converse(h)`n)" by simp
      then show "m = n" unfolding inv(2) [OF m] inv(2) [OF n] .
    qed
    then have "\<omega> \<lesssim> z" by (rule inj_imp_lepoll)
    moreover have "Finite(z)" using x z by (blast intro: nat_into_Finite)
    ultimately have "Finite(\<omega>)" by (rule lepoll_Finite)
    with nat_not_Finite show False ..
  qed
  then show ?thesis using Ord_type [OF x] by (simp add: not_lt_iff_le)
qed

lemma infinite_subsets_omega: assumes a: "a \<subseteq> \<omega>" shows "infinite_subsets(a) = [a]\<^sup>\<omega>"
proof -
  interpret ordinal_sets \<omega> by unfold_locales simp
  have "\<not> Finite(x) \<longleftrightarrow> order_type(x) = \<omega>" if "x \<subseteq> a" for x
  proof -
    have x: "x \<subseteq> \<omega>" using that a by blast
    show ?thesis unfolding infinite_iff_type [OF x] using type_le_omega [OF x] by (auto intro: le_anti_sym)
  qed
  then show ?thesis unfolding infinite_subsets_def subsets_of_type_def by auto
qed

lemma arrow_omega: "omega_arrow \<longleftrightarrow> \<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>"
proof -
  have "infinite_subsets(H) = [H]\<^sup>\<omega>" if "H \<in> [\<omega>]\<^sup>\<omega>" for H
    using that by (intro infinite_subsets_omega) (simp add: subsets_of_type_def)
  then show ?thesis unfolding omega_arrow_def arrow_def by (simp add: infinite_subsets_omega)
qed

end
