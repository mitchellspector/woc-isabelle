theory Ground_Ranks
  imports Stage5_Start
begin

section \<open>Ranks computed on the ground model's functions\<close>

text \<open>The proofs of Lemmas 5.1 and 5.2 adapt the corresponding
  arguments from Corollary_5_6.  Only the ground model's ordinal-valued
  functions belong to the domain of the relation.  Only its subsets
  of the index ordinal occur in the rank invariant.  Well-foundedness
  on those unbounded subsets is an explicit input.\<close>

definition gless :: "[i,i,i] \<Rightarrow> i"
  where "gless(U,k,A) \<equiv>
    {p \<in> U \<times> U. \<exists>j\<in>k. \<forall>i\<in>A. j \<le> i \<longrightarrow> fst(p)`i < snd(p)`i}"

definition grank :: "[i,i,i,i] \<Rightarrow> i"
  where "grank(U,k,A,f) \<equiv> rk(gless(U,k,A),f)"

definition gsets :: "[i,i,i,i] \<Rightarrow> i"
  where "gsets(P,U,k,f) \<equiv>
    {A \<in> P. unbounded_in(k,A) \<and> grank(U,k,A,f) = grank(U,k,k,f)}"

lemma glessI:
  "g \<in> U \<Longrightarrow> f \<in> U \<Longrightarrow> j \<in> \<kappa> \<Longrightarrow> (\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> g`i < f`i) \<Longrightarrow> \<langle>g,f\<rangle> \<in> gless(U,\<kappa>,A)"
  unfolding gless_def by simp blast

lemma glessD:
  assumes "\<langle>g,f\<rangle> \<in> gless(U,\<kappa>,A)"
  shows "g \<in> U" "f \<in> U" "\<exists>j\<in>\<kappa>. \<forall>i\<in>A. j \<le> i \<longrightarrow> g`i < f`i"
  using assms by (simp_all add: gless_def)


locale ground_rank_setup = inner N for N :: "i \<Rightarrow> o" +
  fixes \<kappa> \<theta> U P :: i
  assumes lim: "Limit(\<kappa>)"
    and Ord_\<theta>: "Ord(\<theta>)"
    and \<theta>0: "0 \<in> \<theta>"
    and space: "U = {f\<in>\<kappa> \<rightarrow> \<theta>. N(f)}"
    and power: "P = {A\<in>Pow(\<kappa>). N(A)}"
    and wf_in: "\<And>A. A \<in> P \<Longrightarrow> unbounded_in(\<kappa>,A) \<Longrightarrow> wf(gless(U,\<kappa>,A))"
begin

lemma Ord_\<kappa>: "Ord(\<kappa>)"
  using lim by (rule Limit_is_Ord)

lemma max_in: assumes "j \<in> \<kappa>" "k \<in> \<kappa>" shows "j \<union> k \<in> \<kappa>" "j \<le> j \<union> k" "k \<le> j \<union> k"
proof -
  have o: "Ord(j)" "Ord(k)" using Ord_in_Ord [OF Ord_\<kappa>] assms by blast+
  show "j \<union> k \<in> \<kappa>" using ltI [OF assms(1) Ord_\<kappa>] ltI [OF assms(2) Ord_\<kappa>] by (rule ltD [OF Un_least_lt])
  show "j \<le> j \<union> k" using o by (rule Un_upper1_le)
  show "k \<le> j \<union> k" using o by (rule Un_upper2_le)
qed


abbreviation good :: "i \<Rightarrow> o"
  where "good(A) \<equiv> N(A) \<and> unbounded_in(\<kappa>,A)"

lemma ground_fun: "f \<in> U \<Longrightarrow> f \<in> \<kappa> \<rightarrow> \<theta>" "f \<in> U \<Longrightarrow> N(f)"
  unfolding space by blast+

lemma wf_gless: "good(A) \<Longrightarrow> wf(gless(U,\<kappa>,A))"
  by (rule wf_in) (unfold power unbounded_in_def, blast+)

lemma Ord_grank: "good(A) \<Longrightarrow> Ord(grank(U,\<kappa>,A,f))"
  unfolding grank_def by (rule Ord_rk [OF wf_gless])

lemma grank_less:
  "good(A) \<Longrightarrow> \<langle>g,f\<rangle> \<in> gless(U,\<kappa>,A) \<Longrightarrow> grank(U,\<kappa>,A,g) < grank(U,\<kappa>,A,f)"
  unfolding grank_def by (rule rk_less [OF wf_gless])

lemma unbounded_Un: "good(A) \<Longrightarrow> good(B) \<Longrightarrow> good(A \<union> B)"
  unfolding unbounded_in_def by (blast intro: N_Un)

text \<open>The rank depends only on the values of \<open>f\<close> at the large members of \<open>A\<close>, \<dots>\<close>

lemma grank_agree:
  assumes f: "f \<in> U" and g: "g \<in> U" and A: "good(A)"
    and j: "j \<in> \<kappa>" and same: "\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> f`i = g`i"
  shows "grank(U,\<kappa>,A,f) = grank(U,\<kappa>,A,g)"
proof -
  have *: "\<langle>h,g'\<rangle> \<in> gless(U,\<kappa>,A)"
    if h: "\<langle>h,f'\<rangle> \<in> gless(U,\<kappa>,A)" and g': "g' \<in> U"
      and same': "\<And>i. i \<in> A \<Longrightarrow> j \<le> i \<Longrightarrow> f'`i = g'`i" for h f' g'
  proof -
    from glessD(3) [OF h] obtain k where k: "k \<in> \<kappa>" and l: "\<forall>i\<in>A. k \<le> i \<longrightarrow> h`i < f'`i" ..
    show ?thesis
    proof (rule glessI [OF glessD(1) [OF h] g' max_in(1) [OF j k]])
      fix i assume i: "i \<in> A" and le: "j \<union> k \<le> i"
      have ji: "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      then have "h`i < f'`i" using l i by blast
      then show "h`i < g'`i" unfolding same' [OF i ji] .
    qed
  qed
  have "gless(U,\<kappa>,A)-``{f} = gless(U,\<kappa>,A)-``{g}"
  proof (rule equalityI; rule subsetI)
    fix h assume "h \<in> gless(U,\<kappa>,A)-``{f}"
    then have "\<langle>h,f\<rangle> \<in> gless(U,\<kappa>,A)" by blast
    from * [OF this g same] show "h \<in> gless(U,\<kappa>,A)-``{g}" by blast
  next
    fix h assume "h \<in> gless(U,\<kappa>,A)-``{g}"
    then have "\<langle>h,g\<rangle> \<in> gless(U,\<kappa>,A)" by blast
    from * [OF this f same [symmetric]] show "h \<in> gless(U,\<kappa>,A)-``{f}" by blast
  qed
  then show ?thesis unfolding grank_def
    by (simp add: rk_eq [OF wf_gless [OF A], of f] rk_eq [OF wf_gless [OF A], of g])
qed

text \<open>\<dots> and changing \<open>A\<close> by a bounded set has no effect.\<close>

lemma gless_tail:
  assumes j: "j \<in> \<kappa>" and A: "A \<subseteq> \<kappa>" and B: "B \<subseteq> \<kappa>" and same: "\<And>i. i \<in> \<kappa> \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> A \<longleftrightarrow> i \<in> B"
  shows "gless(U,\<kappa>,A) = gless(U,\<kappa>,B)"
proof -
  have *: "\<langle>g,f\<rangle> \<in> gless(U,\<kappa>,B')"
    if gf: "\<langle>g,f\<rangle> \<in> gless(U,\<kappa>,A')" and B': "B' \<subseteq> \<kappa>"
      and sub: "\<And>i. i \<in> B' \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> A'" for g f A' B'
  proof -
    from glessD(3) [OF gf] obtain k where k: "k \<in> \<kappa>" and l: "\<forall>i\<in>A'. k \<le> i \<longrightarrow> g`i < f`i" ..
    show ?thesis
    proof (rule glessI [OF glessD(1,2) [OF gf] max_in(1) [OF j k]])
      fix i assume i: "i \<in> B'" and le: "j \<union> k \<le> i"
      have "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      with i have "i \<in> A'" by (rule sub)
      moreover have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      ultimately show "g`i < f`i" using l by blast
    qed
  qed
  have rel: "gless(U,\<kappa>,C) \<subseteq> U \<times> U" for C unfolding gless_def by blast
  show ?thesis
  proof (rule equalityI; rule subsetI)
    fix p assume p: "p \<in> gless(U,\<kappa>,A)"
    then obtain g f where e: "p = \<langle>g,f\<rangle>" using rel by blast
    show "p \<in> gless(U,\<kappa>,B)" using p unfolding e
      by (rule *) (use B same in blast)+
  next
    fix p assume p: "p \<in> gless(U,\<kappa>,B)"
    then obtain g f where e: "p = \<langle>g,f\<rangle>" using rel by blast
    show "p \<in> gless(U,\<kappa>,A)" using p unfolding e
      by (rule *) (use A same in blast)+
  qed
qed

text \<open>Lemma 5.1. The minimum of two ordinals is their intersection.\<close>

lemma grank_mono:
  assumes A: "good(A)" and B: "good(B)" and AB: "A \<subseteq> B"
  shows "grank(U,\<kappa>,B,f) \<le> grank(U,\<kappa>,A,f)"
  unfolding grank_def
proof (rule rk_mono [OF wf_gless [OF A]])
  show "gless(U,\<kappa>,B) \<subseteq> gless(U,\<kappa>,A)" unfolding gless_def using AB by blast
qed

lemma grank_Un_ge:
  assumes A: "good(A)" and B: "good(B)" and dis: "A \<inter> B = 0" and \<alpha>: "Ord(\<alpha>)"
  shows "\<forall>f \<in> U. \<alpha> \<le> grank(U,\<kappa>,A,f) \<longrightarrow> \<alpha> \<le> grank(U,\<kappa>,B,f) \<longrightarrow> \<alpha> \<le> grank(U,\<kappa>,A \<union> B,f)"
  using \<alpha>
proof (induct \<alpha> rule: trans_induct)
  case (step \<alpha>)
  note AB = unbounded_Un [OF A B]
  show ?case
  proof (intro ballI impI)
    fix f assume f: "f \<in> U" and fA: "\<alpha> \<le> grank(U,\<kappa>,A,f)" and fB: "\<alpha> \<le> grank(U,\<kappa>,B,f)"
    show "\<alpha> \<le> grank(U,\<kappa>,A \<union> B,f)"
    proof (rule all_lt_imp_le [OF Ord_grank [OF AB] step(1)])
      fix \<beta> assume \<beta>: "\<beta> < \<alpha>"
      from \<beta> fA have "\<beta> < grank(U,\<kappa>,A,f)" by (rule lt_trans2)
      from rk_above [OF wf_gless [OF A] this [unfolded grank_def]]
      obtain g where g: "\<langle>g,f\<rangle> \<in> gless(U,\<kappa>,A)" and g\<beta>: "\<beta> \<le> grank(U,\<kappa>,A,g)"
        unfolding grank_def by blast
      from \<beta> fB have "\<beta> < grank(U,\<kappa>,B,f)" by (rule lt_trans2)
      from rk_above [OF wf_gless [OF B] this [unfolded grank_def]]
      obtain h where h: "\<langle>h,f\<rangle> \<in> gless(U,\<kappa>,B)" and h\<beta>: "\<beta> \<le> grank(U,\<kappa>,B,h)"
        unfolding grank_def by blast
      note gt = glessD(1) [OF g] and ht = glessD(1) [OF h]
      txt \<open>\<open>k\<close> is \<open>g\<close> on \<open>A\<close>, \<open>h\<close> on \<open>B\<close>, and zero elsewhere.\<close>
      let ?k = "\<lambda>i\<in>\<kappa>. if i \<in> A then g`i else if i \<in> B then h`i else 0"
      have kt: "?k \<in> U"
      proof -
        have type: "?k \<in> \<kappa> \<rightarrow> \<theta>"
          using apply_type [OF ground_fun(1) [OF gt]] apply_type [OF ground_fun(1) [OF ht]] \<theta>0
          by (intro lam_type) simp
        have member: "N(?k)"
          by (rule N_by, intro closure FN_const [OF N_Ord [OF Ord_\<kappa>]]
            FN_const [OF conjunct1 [OF A]] FN_const [OF conjunct1 [OF B]]
            FN_const [OF ground_fun(2) [OF gt]] FN_const [OF ground_fun(2) [OF ht]])
        show ?thesis using type member unfolding space by blast
      qed
      have subA: "A \<subseteq> \<kappa>" and subB: "B \<subseteq> \<kappa>" using A B unfolding unbounded_in_def by blast+
      have j0: "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
      have kA: "?k`i = g`i" if "i \<in> A" for i using that subA by (simp add: subsetD)
      have kB: "?k`i = h`i" if i: "i \<in> B" for i
      proof -
        have "i \<notin> A" using i dis by blast
        then show ?thesis using i subB by (simp add: subsetD)
      qed
      have "\<beta> \<le> grank(U,\<kappa>,A,?k)" using g\<beta> grank_agree [OF kt gt A j0 kA] by simp
      moreover have "\<beta> \<le> grank(U,\<kappa>,B,?k)" using h\<beta> grank_agree [OF kt ht B j0 kB] by simp
      ultimately have "\<beta> \<le> grank(U,\<kappa>,A \<union> B,?k)" using step(2) [OF ltD [OF \<beta>]] kt by blast
      also have "grank(U,\<kappa>,A \<union> B,?k) < grank(U,\<kappa>,A \<union> B,f)"
      proof (rule grank_less [OF AB])
        from glessD(3) [OF g] obtain a where a: "a \<in> \<kappa>" and la: "\<forall>i\<in>A. a \<le> i \<longrightarrow> g`i < f`i" ..
        from glessD(3) [OF h] obtain b where b: "b \<in> \<kappa>" and lb: "\<forall>i\<in>B. b \<le> i \<longrightarrow> h`i < f`i" ..
        show "\<langle>?k,f\<rangle> \<in> gless(U,\<kappa>,A \<union> B)"
        proof (rule glessI [OF kt f max_in(1) [OF a b]])
          fix i assume i: "i \<in> A \<union> B" and le: "a \<union> b \<le> i"
          have ai: "a \<le> i" using max_in(2) [OF a b] le by (rule le_trans)
          have bi: "b \<le> i" using max_in(3) [OF a b] le by (rule le_trans)
          from i show "?k`i < f`i"
          proof
            assume "i \<in> A" then show ?thesis unfolding kA [OF \<open>i \<in> A\<close>] using la ai by blast
          next
            assume "i \<in> B" then show ?thesis unfolding kB [OF \<open>i \<in> B\<close>] using lb bi by blast
          qed
        qed
      qed
      finally show "\<beta> < grank(U,\<kappa>,A \<union> B,f)" .
    qed
  qed
qed

lemma ground_minimum:
  assumes A: "good(A)" and B: "good(B)" and dis: "A \<inter> B = 0" and f: "f \<in> U"
  shows "grank(U,\<kappa>,A \<union> B,f) = grank(U,\<kappa>,A,f) \<inter> grank(U,\<kappa>,B,f)"
proof -
  let ?a = "grank(U,\<kappa>,A,f)" and ?b = "grank(U,\<kappa>,B,f)" and ?c = "grank(U,\<kappa>,A \<union> B,f)"
  note AB = unbounded_Un [OF A B]
  have o: "Ord(?a)" "Ord(?b)" "Ord(?c)" by (rule Ord_grank [OF A], rule Ord_grank [OF B], rule Ord_grank [OF AB])
  have ca: "?c \<le> ?a" by (rule grank_mono [OF A AB]) blast
  have cb: "?c \<le> ?b" by (rule grank_mono [OF B AB]) blast
  have ge: "?a \<le> ?c" if "?a \<le> ?b" using grank_Un_ge [OF A B dis o(1)] f that o(1) by simp
  have ge': "?b \<le> ?c" if "?b \<le> ?a" using grank_Un_ge [OF A B dis o(2)] f that o(2) by simp
  from o(1,2) show ?thesis
  proof (rule Ord_linear_le)
    assume ab: "?a \<le> ?b"
    have "?c = ?a" using ca ge [OF ab] by (rule le_anti_sym)
    moreover have "?a \<inter> ?b = ?a" using le_imp_subset [OF ab] by blast
    ultimately show ?thesis by simp
  next
    assume ba: "?b \<le> ?a"
    have "?c = ?b" using cb ge' [OF ba] by (rule le_anti_sym)
    moreover have "?a \<inter> ?b = ?b" using le_imp_subset [OF ba] by blast
    ultimately show ?thesis by simp
  qed
qed

text \<open>Lemma 5.2. If \<open>f\<close> and \<open>g\<close> have the same rank and \<open>E\<^sub>f = E\<^sub>g\<close>, they agree on an unbounded set.\<close>

lemma separation:
  assumes f: "f \<in> U" and g: "g \<in> U"
    and rk: "grank(U,\<kappa>,\<kappa>,f) = grank(U,\<kappa>,\<kappa>,g)"
    and E: "gsets(P,U,\<kappa>,f) = gsets(P,U,\<kappa>,g)"
  shows "unbounded_in(\<kappa>, {i\<in>\<kappa>. f`i = g`i})"
proof (rule ccontr)
  assume "\<not> unbounded_in(\<kappa>, {i\<in>\<kappa>. f`i = g`i})"
  then obtain j where j: "j \<in> \<kappa>" and none: "\<forall>i\<in>{i\<in>\<kappa>. f`i = g`i}. \<not> j \<le> i"
    unfolding unbounded_in_def by blast
  let ?A = "{i\<in>\<kappa>. f`i < g`i}" and ?B = "{i\<in>\<kappa>. g`i < f`i}"
  have nA: "N(?A)" and nB: "N(?B)"
    by (rule N_by, intro closure FN_const [OF N_Ord [OF Ord_\<kappa>]]
      FN_const [OF ground_fun(2) [OF f]] FN_const [OF ground_fun(2) [OF g]])+
  have pA: "?A \<in> P" and pB: "?B \<in> P" unfolding power using nA nB by blast+
  have split: "i \<in> ?A \<or> i \<in> ?B" if i: "i \<in> \<kappa>" and ji: "j \<le> i" for i
  proof -
    have o: "Ord(f`i)" "Ord(g`i)" using Ord_in_Ord [OF Ord_\<theta>] apply_type [OF ground_fun(1) [OF f] i] apply_type [OF ground_fun(1) [OF g] i] by blast+
    have "f`i \<noteq> g`i" using none i ji by blast
    with o i show ?thesis by (blast elim: Ord_linear_lt)
  qed
  have fgA: "\<langle>f,g\<rangle> \<in> gless(U,\<kappa>,?A)" using f g j by (rule glessI) blast
  have gfB: "\<langle>g,f\<rangle> \<in> gless(U,\<kappa>,?B)" using g f j by (rule glessI) blast
  txt \<open>If \<open>A\<close> is bounded, \<open>B\<close> contains a tail of \<open>\<kappa>\<close>, and conversely.\<close>
  have tail: "unbounded_in(\<kappa>,D) \<and> gless(U,\<kappa>,D) = gless(U,\<kappa>,\<kappa>)"
    if D: "D \<subseteq> \<kappa>" and nC: "\<not> unbounded_in(\<kappa>,C)" and C: "C \<subseteq> \<kappa>"
      and CD: "\<And>i. i \<in> \<kappa> \<Longrightarrow> j \<le> i \<Longrightarrow> i \<in> C \<or> i \<in> D" for C D
  proof -
    from nC C obtain k where k: "k \<in> \<kappa>" and noC: "\<forall>i\<in>C. \<not> k \<le> i" unfolding unbounded_in_def by blast
    have inD: "i \<in> D" if i: "i \<in> \<kappa>" and le: "j \<union> k \<le> i" for i
    proof -
      have "j \<le> i" using max_in(2) [OF j k] le by (rule le_trans)
      moreover have "k \<le> i" using max_in(3) [OF j k] le by (rule le_trans)
      ultimately show ?thesis using CD [OF i] noC by blast
    qed
    have "unbounded_in(\<kappa>,D)" unfolding unbounded_in_def
    proof (intro conjI ballI D)
      fix m assume m: "m \<in> \<kappa>"
      note jk = max_in(1) [OF j k]
      have "m \<union> (j \<union> k) \<in> D" using max_in(1,3) [OF m jk] by (rule inD)
      then show "\<exists>i\<in>D. m \<le> i" using max_in(2) [OF m jk] by blast
    qed
    moreover have "gless(U,\<kappa>,D) = gless(U,\<kappa>,\<kappa>)"
      by (rule gless_tail [OF max_in(1) [OF j k] D subset_refl]) (use inD in blast)
    ultimately show ?thesis ..
  qed
  show False
  proof (cases "unbounded_in(\<kappa>,?A)")
    case False
    then have B: "unbounded_in(\<kappa>,?B)" and e: "gless(U,\<kappa>,?B) = gless(U,\<kappa>,\<kappa>)"
      using tail [of ?B ?A] split by blast+
    from grank_less [OF conjI [OF nB B] gfB] show False unfolding grank_def e using rk by (auto simp: grank_def)
  next
    case A: True
    show False
    proof (cases "unbounded_in(\<kappa>,?B)")
      case False
      then have e: "gless(U,\<kappa>,?A) = gless(U,\<kappa>,\<kappa>)" using tail [of ?A ?B] split by blast
      from grank_less [OF conjI [OF nA A] fgA] show False unfolding grank_def e using rk by (auto simp: grank_def)
    next
      case B: True
      have dis: "?A \<inter> ?B = 0" by (blast elim: lt_asym)
      have "gless(U,\<kappa>,?A \<union> ?B) = gless(U,\<kappa>,\<kappa>)"
        by (rule gless_tail [OF j]) (use split in blast)+
      then have m: "grank(U,\<kappa>,\<kappa>,f) = grank(U,\<kappa>,?A,f) \<inter> grank(U,\<kappa>,?B,f)"
        using ground_minimum [OF conjI [OF nA A] conjI [OF nB B] dis f] by (simp add: grank_def)
      have oA: "Ord(grank(U,\<kappa>,?A,f))" and oB: "Ord(grank(U,\<kappa>,?B,f))"
        by (rule Ord_grank [OF conjI [OF nA A]], rule Ord_grank [OF conjI [OF nB B]])
      from oA oB show False
      proof (rule Ord_linear_le)
        assume "grank(U,\<kappa>,?A,f) \<le> grank(U,\<kappa>,?B,f)"
        then have full: "grank(U,\<kappa>,?A,f) = grank(U,\<kappa>,\<kappa>,f)" unfolding m by (blast dest: le_imp_subset)
        then have "?A \<in> gsets(P,U,\<kappa>,f)" using A pA by (simp add: gsets_def)
        then have "grank(U,\<kappa>,?A,g) = grank(U,\<kappa>,\<kappa>,g)" unfolding E by (simp add: gsets_def)
        then have "grank(U,\<kappa>,?A,f) = grank(U,\<kappa>,?A,g)" using full rk by simp
        then show False using grank_less [OF conjI [OF nA A] fgA] by (simp add: lt_not_refl)
      next
        assume "grank(U,\<kappa>,?B,f) \<le> grank(U,\<kappa>,?A,f)"
        then have full: "grank(U,\<kappa>,?B,f) = grank(U,\<kappa>,\<kappa>,f)" unfolding m by (blast dest: le_imp_subset)
        then have "?B \<in> gsets(P,U,\<kappa>,f)" using B pB by (simp add: gsets_def)
        then have "grank(U,\<kappa>,?B,g) = grank(U,\<kappa>,\<kappa>,g)" unfolding E by (simp add: gsets_def)
        then have "grank(U,\<kappa>,?B,f) = grank(U,\<kappa>,?B,g)" using full rk by simp
        then show False using grank_less [OF conjI [OF nB B] gfB] by (simp add: lt_not_refl)
      qed
    qed
  qed
qed

end

context inner
begin

theorem ground_rank_separation:
  assumes lim: "Limit(k)" and t: "Ord(t)" and zero: "0 \<in> t"
    and u: "U = {f\<in>k \<rightarrow> t. N(f)}"
    and p: "P = {A\<in>Pow(k). N(A)}"
    and w: "\<And>A. A \<in> P \<Longrightarrow> unbounded_in(k,A) \<Longrightarrow> wf(gless(U,k,A))"
    and f: "f \<in> U" and g: "g \<in> U"
    and r: "grank(U,k,k,f) = grank(U,k,k,g)"
    and e: "gsets(P,U,k,f) = gsets(P,U,k,g)"
  shows "unbounded_in(k,{i\<in>k. f`i = g`i})"
proof -
  interpret ranks: ground_rank_setup N k t U P
    by unfold_locales (rule lim, rule t, rule zero, rule u, rule p, rule w, assumption+)
  show ?thesis by (rule ranks.separation [OF f g r e])
qed

end
end
