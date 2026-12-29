theory Adjoining_a_Set
  imports Inner_Model_Formulas
begin

text \<open>
  The inner models \<open>L(B)\<close> and \<open>M(X)\<close> of Section 6 of Mitchell Spector, "The Incompatibility of Infinite-Exponent
  Partition Relations with Well-Ordered Choice" (Hexagon 2612.06433).

  \<open>L(B)\<close> is the union of the levels \<open>L\<^sub>\<beta>(B)\<close>, where \<open>L\<^sub>0(B)\<close> is the transitive closure of \<open>{B}\<close>. For an inner model \<open>M\<close>
  and a set \<open>X\<close>, the class \<open>M(X)\<close> is the union of \<open>L(M\<^sub>\<alpha> \<union> {X})\<close> over the ordinals \<open>\<alpha>\<close>, where \<open>M\<^sub>\<alpha>\<close> is the set of
  members of \<open>M\<close> of rank less than \<open>\<alpha>\<close>. It is shown that \<open>L(B)\<close> is the least inner model that has \<open>B\<close> as an element,
  and that \<open>M(X)\<close> is the least inner model that includes \<open>M\<close> and has \<open>X\<close> as an element.
\<close>

section \<open>A criterion for inner models\<close>

lemma transitive_pair: assumes Y: "Transset(Y)" and p: "\<langle>a,b\<rangle> \<in> Y" shows "a \<in> Y" "b \<in> Y"
proof -
  have "{a,b} \<in> \<langle>a,b\<rangle>" unfolding Pair_def by simp
  with Y p have ab: "{a,b} \<in> Y" unfolding Transset_def by blast
  show "a \<in> Y" by (rule subsetD [OF bspec [OF Y [unfolded Transset_def] ab]]) simp
  show "b \<in> Y" by (rule subsetD [OF bspec [OF Y [unfolded Transset_def] ab]]) simp
qed

lemma pair_in_set: assumes Y: "Transset(Y)" and c: "c \<in> Y" shows "pair(##Y,a,b,c) \<longleftrightarrow> c = \<langle>a,b\<rangle>"
proof -
  interpret M_trans "##Y"
  proof
    show "\<And>y x. y \<in> x \<Longrightarrow> (##Y)(x) \<Longrightarrow> (##Y)(y)" using Y unfolding Transset_def by auto
    show "\<exists>x. (##Y)(x)" using c by auto
  qed
  show ?thesis using c by simp
qed

text \<open>Each of the Goedel operations is given by a formula: for a transitive set \<open>Y\<close> with \<open>x,y \<in> Y\<close>, membership of \<open>z \<in> Y\<close> in
  the value of the operation at \<open>(x,y)\<close> is expressed by a formula in the structure \<open>(Y,\<in>)\<close>, uniformly in \<open>Y\<close>. The rest
  \<open>l\<close> of the list of parameters is not used by the formula.\<close>

definition definable_from :: "[i,i,i] \<Rightarrow> o"
  where "definable_from(x,y,R) \<equiv> \<exists>p\<in>formula. \<forall>Y. Transset(Y) \<and> x \<in> Y \<and> y \<in> Y \<longrightarrow>
    (\<forall>z\<in>Y. \<forall>l\<in>list(Y). sats(Y, p, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R)"

lemma definable_from_I:
  assumes "p \<in> formula"
    and "\<And>Y z l. Transset(Y) \<Longrightarrow> x \<in> Y \<Longrightarrow> y \<in> Y \<Longrightarrow> z \<in> Y \<Longrightarrow> l \<in> list(Y) \<Longrightarrow> sats(Y, p, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R"
  shows "definable_from(x,y,R)"
  unfolding definable_from_def using assms by blast

lemma goedel_formulas:
  "definable_from(x,y,{x,y})" "definable_from(x,y,x \<times> y)" "definable_from(x,y,eps_on(x,y))" "definable_from(x,y,x - y)"
  "definable_from(x,y,x \<inter> y)" "definable_from(x,y,\<Union>(x))" "definable_from(x,y,domain(x))"
  "definable_from(x,y,converse(x))" "definable_from(x,y,swap_last(x))" "definable_from(x,y,rotate(x))"
proof -
  have el: "s \<in> Y" if "Transset(Y)" "x \<in> Y" "s \<in> x" for s Y using that unfolding Transset_def by blast
  let ?s = "Exists(Exists(Exists(Exists(Exists(Exists(And(Member(2,7), And(pair_fm(5,3,1),
      And(pair_fm(1,4,2), And(pair_fm(5,4,0), pair_fm(0,3,6)))))))))))"
    and ?r = "Exists(Exists(Exists(Exists(Exists(Exists(And(Member(2,7), And(pair_fm(4,3,1),
      And(pair_fm(1,5,2), And(pair_fm(5,4,0), pair_fm(0,3,6)))))))))))"
  show "definable_from(x,y,{x,y})"
    by (rule definable_from_I [of "Or(Equal(0,1), Equal(0,2))"]) auto
  show "definable_from(x,y,x - y)"
    by (rule definable_from_I [of "And(Member(0,1), Neg(Member(0,2)))"]) auto
  show "definable_from(x,y,x \<inter> y)"
    by (rule definable_from_I [of "And(Member(0,1), Member(0,2))"]) auto
  show "definable_from(x,y,\<Union>(x))"
  proof (rule definable_from_I [of "Exists(And(Member(0,2), Member(1,0)))"])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    then show "sats(Y, Exists(And(Member(0,2), Member(1,0))), Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> \<Union>(x)"
      using el [OF Y(1,2)] by auto
  qed simp
  show "definable_from(x,y,x \<times> y)"
  proof (rule definable_from_I [of "Exists(Exists(And(And(Member(1,3), Member(0,4)), pair_fm(1,0,2))))"])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    show "sats(Y, Exists(Exists(And(And(Member(1,3), Member(0,4)), pair_fm(1,0,2)))), Cons(z,Cons(x,Cons(y,l))))
        \<longleftrightarrow> z \<in> x \<times> y"
      using Y by (auto simp: pair_in_set dest: transitive_pair)
  qed simp
  show "definable_from(x,y,eps_on(x,y))"
  proof (rule definable_from_I [of "Exists(Exists(And(And(And(Member(1,3), Member(0,4)), Member(1,0)), pair_fm(1,0,2))))"])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    show "sats(Y, Exists(Exists(And(And(And(Member(1,3), Member(0,4)), Member(1,0)), pair_fm(1,0,2)))),
        Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> eps_on(x,y)"
      using Y unfolding eps_on_def by (auto simp: pair_in_set dest: transitive_pair)
  qed simp
  show "definable_from(x,y,domain(x))"
  proof (rule definable_from_I [of "Exists(Exists(And(Member(0,3), pair_fm(2,1,0))))"])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    show "sats(Y, Exists(Exists(And(Member(0,3), pair_fm(2,1,0)))), Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> domain(x)"
      using Y el [OF Y(1,2)] by (auto simp: pair_in_set domain_iff dest: transitive_pair)
  qed simp
  show "definable_from(x,y,converse(x))"
  proof (rule definable_from_I [of "Exists(Exists(Exists(And(Member(0,4), And(pair_fm(2,1,0), pair_fm(1,2,3))))))"])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    show "sats(Y, Exists(Exists(Exists(And(Member(0,4), And(pair_fm(2,1,0), pair_fm(1,2,3)))))), Cons(z,Cons(x,Cons(y,l))))
        \<longleftrightarrow> z \<in> converse(x)"
      using Y el [OF Y(1,2)] by (auto simp: pair_in_set converse_def dest: transitive_pair)
  qed simp
  show "definable_from(x,y,swap_last(x))"
  proof (rule definable_from_I [of ?s])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    have eq: "z \<in> swap_last(x) \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> x \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)"
      unfolding swap_last_def by (auto simp: Replace_iff)
    have q: "sats(Y, ?s, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> (\<exists>u\<in>Y. \<exists>v\<in>Y. \<exists>w\<in>Y. \<exists>s\<in>Y. \<exists>p\<in>Y. \<exists>q\<in>Y.
        s \<in> x \<and> p = \<langle>u,w\<rangle> \<and> s = \<langle>p,v\<rangle> \<and> q = \<langle>u,v\<rangle> \<and> z = \<langle>q,w\<rangle>)" (is "_ \<longleftrightarrow> ?Q")
      using Y by (simp add: pair_in_set)
    have r: "?Q \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> x \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)" (is "_ \<longleftrightarrow> ?R")
    proof
      assume ?Q then show ?R by blast
    next
      assume ?R
      then obtain u v w where t: "\<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> x" and z: "z = \<langle>\<langle>u,v\<rangle>,w\<rangle>" by blast
      note pY = transitive_pair [OF Y(1)]
      note s = el [OF Y(1,2) t]
      note 1 = pY [OF s] and 2 = pY [OF Y(4) [unfolded z]]
      show ?Q using pY [OF 2(1)] 2 s 1(1) t z by blast
    qed
    show "sats(Y, ?s, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> swap_last(x)" unfolding eq using q r by (rule iff_trans)
  qed simp
  show "definable_from(x,y,rotate(x))"
  proof (rule definable_from_I [of ?r])
    fix Y z l assume Y: "Transset(Y)" "x \<in> Y" "y \<in> Y" "z \<in> Y" "l \<in> list(Y)"
    have eq: "z \<in> rotate(x) \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> x \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)"
      unfolding rotate_def by (auto simp: Replace_iff)
    have q: "sats(Y, ?r, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> (\<exists>u\<in>Y. \<exists>v\<in>Y. \<exists>w\<in>Y. \<exists>s\<in>Y. \<exists>p\<in>Y. \<exists>q\<in>Y.
        s \<in> x \<and> p = \<langle>v,w\<rangle> \<and> s = \<langle>p,u\<rangle> \<and> q = \<langle>u,v\<rangle> \<and> z = \<langle>q,w\<rangle>)" (is "_ \<longleftrightarrow> ?Q")
      using Y by (simp add: pair_in_set)
    have r: "?Q \<longleftrightarrow> (\<exists>u v w. \<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> x \<and> z = \<langle>\<langle>u,v\<rangle>,w\<rangle>)" (is "_ \<longleftrightarrow> ?R")
    proof
      assume ?Q then show ?R by blast
    next
      assume ?R
      then obtain u v w where t: "\<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> x" and z: "z = \<langle>\<langle>u,v\<rangle>,w\<rangle>" by blast
      note pY = transitive_pair [OF Y(1)]
      note s = el [OF Y(1,2) t]
      note 1 = pY [OF s] and 2 = pY [OF Y(4) [unfolded z]]
      show ?Q using pY [OF 2(1)] 2 s 1(1) t z by blast
    qed
    show "sats(Y, ?r, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> rotate(x)" unfolding eq using q r by (rule iff_trans)
  qed simp
qed

text \<open>A transitive class \<open>N\<close> is closed under the Goedel operations if it contains the pair of any two of its members and
  has the property used next.\<close>

lemma goedel_values:
  assumes tr: "\<And>x y. N(x) \<Longrightarrow> y \<in> x \<Longrightarrow> N(y)" and dbl: "\<And>x y. N(x) \<Longrightarrow> N(y) \<Longrightarrow> N({x,y})"
    and x: "N(x)" and y: "N(y)"
  shows "z \<in> x \<times> y \<Longrightarrow> N(z)" "z \<in> eps_on(x,y) \<Longrightarrow> N(z)" "z \<in> x - y \<Longrightarrow> N(z)" "z \<in> x \<inter> y \<Longrightarrow> N(z)" "z \<in> \<Union>(x) \<Longrightarrow> N(z)"
    "z \<in> domain(x) \<Longrightarrow> N(z)" "z \<in> converse(x) \<Longrightarrow> N(z)" "z \<in> swap_last(x) \<Longrightarrow> N(z)" "z \<in> rotate(x) \<Longrightarrow> N(z)"
proof -
  have pr: "N(\<langle>x,y\<rangle>)" if "N(x)" "N(y)" for x y
    unfolding Pair_def using that by (intro dbl)
  have prD: "N(a)" "N(b)" if "N(\<langle>a,b\<rangle>)" for a b
  proof -
    have "{a,b} \<in> \<langle>a,b\<rangle>" unfolding Pair_def by simp
    from tr [OF that this] have ab: "N({a,b})" .
    show "N(a)" by (rule tr [OF ab]) simp
    show "N(b)" by (rule tr [OF ab]) simp
  qed
  show "z \<in> x \<times> y \<Longrightarrow> N(z)" using pr tr [OF x] tr [OF y] by blast
  show "z \<in> eps_on(x,y) \<Longrightarrow> N(z)" using pr tr [OF x] tr [OF y] unfolding eps_on_def by blast
  show "z \<in> x - y \<Longrightarrow> N(z)" "z \<in> x \<inter> y \<Longrightarrow> N(z)" using tr [OF x] by blast+
  show "z \<in> \<Union>(x) \<Longrightarrow> N(z)" using tr [OF tr [OF x]] by blast
  show "z \<in> domain(x) \<Longrightarrow> N(z)" using prD tr [OF x] by blast
  show "z \<in> converse(x) \<Longrightarrow> N(z)" using pr prD tr [OF x] by blast
  show "N(z)" if "z \<in> swap_last(x)"
  proof -
    from that obtain u v w where s: "\<langle>\<langle>u,w\<rangle>,v\<rangle> \<in> x" and z: "z = \<langle>\<langle>u,v\<rangle>,w\<rangle>"
      unfolding swap_last_def by (auto simp: Replace_iff)
    note 1 = tr [OF x s]
    note 2 = prD(1) [OF 1]
    show ?thesis unfolding z using prD(1) [OF 2] prD(2) [OF 1] prD(2) [OF 2] by (intro pr)
  qed
  show "N(z)" if "z \<in> rotate(x)"
  proof -
    from that obtain u v w where s: "\<langle>\<langle>v,w\<rangle>,u\<rangle> \<in> x" and z: "z = \<langle>\<langle>u,v\<rangle>,w\<rangle>"
      unfolding rotate_def by (auto simp: Replace_iff)
    note 1 = tr [OF x s]
    note 2 = prD(1) [OF 1]
    show ?thesis unfolding z using prD(2) [OF 1] prD(1) [OF 2] prD(2) [OF 2] by (intro pr)
  qed
qed

text \<open>A transitive class \<open>N\<close> is an inner model if every set of members of \<open>N\<close> is included in a transitive set
  \<open>Y \<in> N\<close> all of whose definable subsets are in \<open>N\<close>.\<close>

theorem inner_model_I:
  assumes tr: "\<And>x y. N(x) \<Longrightarrow> y \<in> x \<Longrightarrow> N(y)"
    and lev: "\<And>S. (\<And>x. x \<in> S \<Longrightarrow> N(x)) \<Longrightarrow> \<exists>Y. N(Y) \<and> Transset(Y) \<and> S \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). N(Z))"
  shows "inner_model(N)"
proof -
  have def: "N(R)" if d: "definable_from(x,y,R)" and x: "N(x)" and y: "N(y)" and R: "\<And>z. z \<in> R \<Longrightarrow> N(z)" for R x y
  proof -
    from d obtain p where p: "p \<in> formula" "\<forall>Y. Transset(Y) \<and> x \<in> Y \<and> y \<in> Y \<longrightarrow>
        (\<forall>z\<in>Y. \<forall>l\<in>list(Y). sats(Y, p, Cons(z,Cons(x,Cons(y,l)))) \<longleftrightarrow> z \<in> R)" unfolding definable_from_def by blast
    have "N(z)" if "z \<in> {x,y} \<union> R" for z using that R x y by blast
    from lev [OF this] obtain Y where Y: "N(Y)" "Transset(Y)" "{x,y} \<union> R \<subseteq> Y" "\<forall>Z\<in>DPow'(Y). N(Z)" by blast
    then have xy: "x \<in> Y" "y \<in> Y" by blast+
    have "sats(Y, p, [z,x,y]) \<longleftrightarrow> z \<in> R" if "z \<in> Y" for z using p(2) Y(2) xy that list.Nil by blast
    then have "R = {z\<in>Y. sats(Y, p, Cons(z,[x,y]))}" using Y(3) by blast
    moreover have "R \<in> Pow(Y)" using Y(3) by blast
    moreover have "[x,y] \<in> list(Y)" using xy by simp
    ultimately have "R \<in> DPow'(Y)" using p(1) unfolding DPow'_def by blast
    with Y(4) show ?thesis ..
  qed
  have dbl: "N({x,y})" if "N(x)" "N(y)" for x y
    using goedel_formulas(1) that by (rule def) (use that in blast)
  have "transitive_class(N)" unfolding transitive_class_def using tr by blast
  moreover have "almost_universal(N)" unfolding almost_universal_def
  proof (intro allI impI)
    fix A assume "\<forall>x\<in>A. N(x)"
    then have "\<And>x. x \<in> A \<Longrightarrow> N(x)" by blast
    from lev [OF this] show "\<exists>Y. N(Y) \<and> A \<subseteq> Y" by blast
  qed
  moreover have "Goedel_closed(N)" unfolding Goedel_closed_def
  proof (intro allI impI, elim conjE)
    fix x y assume xy: "N(x)" "N(y)"
    note v = goedel_values [of N, OF tr dbl xy]
    show "N({x,y}) \<and> N(x \<times> y) \<and> N(eps_on(x,y)) \<and> N(x - y) \<and> N(x \<inter> y) \<and>
        N(\<Union>(x)) \<and> N(domain(x)) \<and> N(converse(x)) \<and> N(swap_last(x)) \<and> N(rotate(x))"
    proof (intro conjI)
      show "N({x,y})" using xy by (rule dbl)
      show "N(x \<times> y)" using goedel_formulas(2) xy v(1) by (rule def)
      show "N(eps_on(x,y))" using goedel_formulas(3) xy v(2) by (rule def)
      show "N(x - y)" using goedel_formulas(4) xy v(3) by (rule def)
      show "N(x \<inter> y)" using goedel_formulas(5) xy v(4) by (rule def)
      show "N(\<Union>(x))" using goedel_formulas(6) xy v(5) by (rule def)
      show "N(domain(x))" using goedel_formulas(7) xy v(6) by (rule def)
      show "N(converse(x))" using goedel_formulas(8) xy v(7) by (rule def)
      show "N(swap_last(x))" using goedel_formulas(9) xy v(8) by (rule def)
      show "N(rotate(x))" using goedel_formulas(10) xy v(9) by (rule def)
    qed
  qed
  ultimately show ?thesis unfolding inner_model_def by blast
qed

section \<open>The levels of \<open>L(B)\<close>\<close>

text \<open>\<open>DPow(A)\<close> is the set of all subsets of \<open>A\<close> that are definable over \<open>A\<close> with parameters in \<open>A\<close>. It is defined
  in Isabelle's library and used there to define L. \<open>eclose({B})\<close> is the transitive closure of \<open>{B}\<close>.\<close>

definition Lev :: "[i,i] \<Rightarrow> i"
  where "Lev(B,\<beta>) \<equiv> transrec(\<beta>, \<lambda>x f. eclose({B}) \<union> (\<Union>y\<in>x. DPow(f`y)))"

definition L_from :: "[i,i] \<Rightarrow> o"
  where "L_from(B,x) \<equiv> \<exists>\<beta>. Ord(\<beta>) \<and> x \<in> Lev(B,\<beta>)"

lemma Lev_eq: "Lev(B,\<beta>) = eclose({B}) \<union> (\<Union>y\<in>\<beta>. DPow(Lev(B,y)))"
  unfolding Lev_def by (subst transrec) simp

lemma Lev_Transset: "Transset(Lev(B,\<beta>))"
proof (rule eps_induct [where P = "\<lambda>\<beta>. Transset(Lev(B,\<beta>))"])
  fix \<beta> assume h: "\<forall>y\<in>\<beta>. Transset(Lev(B,y))"
  have e: "Transset(eclose({B}))" by (rule Transset_eclose)
  have d: "Transset(DPow(Lev(B,y)))" if "y \<in> \<beta>" for y by (rule Transset_DPow [OF bspec [OF h that]])
  show "Transset(Lev(B,\<beta>))" unfolding Lev_eq [of B \<beta>] using e d unfolding Transset_def by blast
qed

lemma Lev_DPow: "DPow'(Lev(B,\<beta>)) = DPow(Lev(B,\<beta>))"
  by (rule DPow_eq_DPow' [OF Lev_Transset, symmetric])

lemma Lev_eq': "Lev(B,\<beta>) = eclose({B}) \<union> (\<Union>y\<in>\<beta>. DPow'(Lev(B,y)))"
  unfolding Lev_DPow by (rule Lev_eq)

lemma DPow_Lev: "y \<in> \<beta> \<Longrightarrow> DPow(Lev(B,y)) \<subseteq> Lev(B,\<beta>)"
  unfolding Lev_eq [of B \<beta>] by blast

lemma Lev_mono: "y \<in> \<beta> \<Longrightarrow> Lev(B,y) \<subseteq> Lev(B,\<beta>)"
  using Transset_subset_DPow [OF Lev_Transset] DPow_Lev by blast

lemma Lev_in: assumes y: "y \<in> \<beta>" shows "Lev(B,y) \<in> Lev(B,\<beta>)"
proof -
  have "Lev(B,y) - 0 \<in> DPow(Lev(B,y))" by (rule Compl_in_DPow [OF empty_in_DPow])
  then show ?thesis using DPow_Lev [OF y] by auto
qed

lemma base_in_Lev: "B \<in> Lev(B,\<beta>)"
  unfolding Lev_eq [of B \<beta>] by (blast intro: arg_in_eclose_sing)

text \<open>The usual description: the first level, successor levels, and unions at limits\<close>

lemma Lev_0: "Lev(B,0) = eclose({B})"
  unfolding Lev_eq [of B 0] by simp

lemma Lev_succ: "Lev(B,succ(\<beta>)) = DPow(Lev(B,\<beta>))"
proof (intro equalityI subsetI)
  have t: "Lev(B,\<beta>) \<subseteq> DPow(Lev(B,\<beta>))" by (rule Transset_subset_DPow [OF Lev_Transset])
  fix x assume "x \<in> Lev(B,succ(\<beta>))"
  then have "x \<in> eclose({B}) \<or> x \<in> DPow(Lev(B,\<beta>)) \<or> (\<exists>y\<in>\<beta>. x \<in> DPow(Lev(B,y)))"
    unfolding Lev_eq [of B "succ(\<beta>)"] by blast
  then have "x \<in> Lev(B,\<beta>) \<or> x \<in> DPow(Lev(B,\<beta>))" unfolding Lev_eq [of B \<beta>] by blast
  with t show "x \<in> DPow(Lev(B,\<beta>))" by blast
next
  have b: "\<beta> \<in> succ(\<beta>)" by simp
  show "x \<in> Lev(B,succ(\<beta>))" if "x \<in> DPow(Lev(B,\<beta>))" for x using DPow_Lev [OF b] that by (rule subsetD)
qed

lemma Lev_Limit: assumes \<beta>: "Limit(\<beta>)" shows "Lev(B,\<beta>) = (\<Union>\<alpha>\<in>\<beta>. Lev(B,\<alpha>))"
proof (intro equalityI subsetI)
  fix x assume "x \<in> Lev(B,\<beta>)"
  then have "x \<in> Lev(B,0) \<or> (\<exists>y\<in>\<beta>. x \<in> Lev(B,succ(y)))" unfolding Lev_eq [of B \<beta>] Lev_0 Lev_succ by blast
  moreover have "0 \<in> \<beta>" using Limit_has_0 [OF \<beta>] by (rule ltD)
  moreover have "succ(y) \<in> \<beta>" if "y \<in> \<beta>" for y
    using Limit_has_succ [OF \<beta> ltI [OF that Limit_is_Ord [OF \<beta>]]] by (rule ltD)
  ultimately show "x \<in> (\<Union>\<alpha>\<in>\<beta>. Lev(B,\<alpha>))" by blast
next
  fix x assume "x \<in> (\<Union>\<alpha>\<in>\<beta>. Lev(B,\<alpha>))" then show "x \<in> Lev(B,\<beta>)" using Lev_mono by blast
qed

section \<open>\<open>L(B)\<close> is an inner model\<close>

lemma L_from_base: "L_from(B,B)"
  unfolding L_from_def using base_in_Lev Ord_0 by blast

lemma L_from_mem: "L_from(B,x) \<Longrightarrow> y \<in> x \<Longrightarrow> L_from(B,y)"
  unfolding L_from_def using Lev_Transset unfolding Transset_def by blast

lemma L_from_level:
  assumes A: "\<And>x. x \<in> A \<Longrightarrow> L_from(B,x)"
  shows "\<exists>Y. L_from(B,Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). L_from(B,Z))"
proof -
  let ?b = "\<lambda>x. \<mu> \<beta>. x \<in> Lev(B,\<beta>)"
  let ?\<beta> = "\<Union>x\<in>A. succ(?b(x))"
  have b: "Ord(?b(x))" for x by (rule Ord_Least)
  then have \<beta>: "Ord(?\<beta>)" "Ord(succ(?\<beta>))" by (auto intro: Ord_UN)
  have "x \<in> Lev(B,?\<beta>)" if x: "x \<in> A" for x
  proof -
    from A [OF x] obtain \<beta> where "Ord(\<beta>)" "x \<in> Lev(B,\<beta>)" unfolding L_from_def by blast
    then have 1: "x \<in> Lev(B,?b(x))" by (rule LeastI [rotated])
    have "?b(x) \<in> ?\<beta>" using x by (rule UN_I) simp
    from subsetD [OF Lev_mono [OF this] 1] show ?thesis .
  qed
  then have "A \<subseteq> Lev(B,?\<beta>)" by blast
  moreover have s: "?\<beta> \<in> succ(?\<beta>)" by simp
  have "L_from(B,Lev(B,?\<beta>))" unfolding L_from_def using Lev_in [OF s] \<beta>(2) by blast
  moreover have "\<forall>Z\<in>DPow'(Lev(B,?\<beta>)). L_from(B,Z)"
    unfolding Lev_DPow L_from_def using DPow_Lev [OF s] \<beta>(2) by blast
  ultimately show ?thesis using Lev_Transset by blast
qed

theorem L_from_inner_model: "inner_model(L_from(B))"
  using L_from_mem L_from_level by (rule inner_model_I)

context inner
begin

lemma FN_Lev [closure]: assumes b: "FN(N,B)" and a: "FN(N,A)" shows "FN(N, \<lambda>e. Lev(B(e),A(e)))"
proof (rule FN_app2 [of "\<lambda>x e. Lev(e,x)", OF _ a b])
  show "FN(N, \<lambda>d. Lev(snd(d),fst(d)))"
  proof (rule eps_recursion [of "\<lambda>x f e. eclose({e}) \<union> (\<Union>y\<in>x. DPow'(f`y))" "\<lambda>x e. Lev(e,x)"])
    show "FN(N, \<lambda>d. eclose({snd(snd(d))}) \<union> (\<Union>y\<in>fst(d). DPow'(fst(snd(d))`y)))" by (intro closure)
    fix x e :: i
    show "Lev(e,x) = eclose({e}) \<union> (\<Union>y\<in>x. DPow'((\<lambda>y\<in>x. Lev(e,y))`y))" by (subst Lev_eq') simp
  qed
qed

lemma L_from_in: assumes B: "N(B)" and x: "L_from(B,x)" shows "N(x)"
proof -
  from x obtain \<beta> where \<beta>: "Ord(\<beta>)" "x \<in> Lev(B,\<beta>)" unfolding L_from_def by blast
  have "N(Lev(B,\<beta>))" by (rule N_by, intro closure FN_const [OF B] FN_const [OF N_Ord [OF \<beta>(1)]])
  with \<beta>(2) show ?thesis by (rule mem_N)
qed

end

theorem L_from_least: assumes "inner_model(N)" "N(B)" "L_from(B,x)" shows "N(x)"
proof -
  interpret inner N using assms(1) by unfold_locales
  from assms(2,3) show ?thesis by (rule L_from_in)
qed

section \<open>The class \<open>M(X)\<close>\<close>

definition Seg :: "[i \<Rightarrow> o, i] \<Rightarrow> i"
  where "Seg(M,\<alpha>) \<equiv> {x \<in> Vset(\<alpha>). M(x)}"

definition Adjoin :: "[i \<Rightarrow> o, i, i] \<Rightarrow> o"
  where "Adjoin(M,X,x) \<equiv> \<exists>\<alpha>. Ord(\<alpha>) \<and> L_from(Seg(M,\<alpha>) \<union> {X}, x)"

lemma Seg_iff: assumes "Ord(\<alpha>)" shows "x \<in> Seg(M,\<alpha>) \<longleftrightarrow> M(x) \<and> rank(x) \<in> \<alpha>"
  unfolding Seg_def using assms by (auto simp: Vset_rank_iff rank_of_Ord lt_def)

context inner
begin

lemma N_Seg: assumes \<alpha>: "Ord(\<alpha>)" shows "N(Seg(N,\<alpha>))"
proof -
  have "\<And>x. x \<in> Seg(N,\<alpha>) \<Longrightarrow> N(x)" unfolding Seg_def by blast
  from cover_N [OF this] obtain Y where Y: "N(Y)" "Seg(N,\<alpha>) \<subseteq> Y" by blast
  have "Seg(N,\<alpha>) = {x\<in>Y. rank(x) \<in> \<alpha>}" using Y(2) Seg_iff [OF \<alpha>, of _ N] mem_N [OF _ Y(1)] by blast
  moreover have "N({x\<in>Y. rank(x) \<in> \<alpha>})" by (rule N_by, intro closure FN_const [OF Y(1)] FN_const [OF N_Ord [OF \<alpha>]])
  ultimately show ?thesis by simp
qed

end

lemma Seg_Transset: assumes M: "transitive_class(M)" shows "Transset(Seg(M,\<alpha>))"
  using M Transset_Vset [of \<alpha>] unfolding Seg_def transitive_class_def Transset_def by blast

lemma Adjoin_directed:
  assumes M: "inner_model(M)" and \<alpha>: "Ord(\<alpha>)" "Ord(\<alpha>')" "\<alpha> \<subseteq> \<alpha>'" and x: "L_from(Seg(M,\<alpha>) \<union> {X}, x)"
  shows "L_from(Seg(M,\<alpha>') \<union> {X}, x)"
proof (cases "\<alpha> = \<alpha>'")
  case True then show ?thesis using x by simp
next
  case False
  interpret inner M using M by unfold_locales
  let ?B = "Seg(M,\<alpha>') \<union> {X}"
  interpret L: inner "L_from(?B)" by unfold_locales (rule L_from_inner_model)
  have "\<alpha>' \<notin> \<alpha>" using \<alpha>(3) mem_not_refl [of \<alpha>'] by blast
  with False have a: "\<alpha> \<in> \<alpha>'" using Ord_linear [OF \<alpha>(1,2)] by blast
  have "Seg(M,\<alpha>) \<in> Pow(Vset(\<alpha>))" unfolding Seg_def by blast
  with a have "Seg(M,\<alpha>) \<in> (\<Union>j\<in>\<alpha>'. Pow(Vset(j)))" by (rule UN_I)
  then have "Seg(M,\<alpha>) \<in> Vset(\<alpha>')" unfolding Vset [of \<alpha>', symmetric] .
  then have "Seg(M,\<alpha>) \<in> ?B" using N_Seg [OF \<alpha>(1)] unfolding Seg_def [of M \<alpha>'] by blast
  then have 1: "L_from(?B, Seg(M,\<alpha>))" using L_from_base by (rule L.mem_N)
  have 2: "L_from(?B, X)" by (rule L.mem_N [OF _ L_from_base]) blast
  have "L_from(?B, Seg(M,\<alpha>) \<union> {X})" by (rule L.N_by, intro closure L.FN_const [OF 1] L.FN_const [OF 2])
  from L_from_inner_model this x show ?thesis by (rule L_from_least)
qed

text \<open>\<open>M(X)\<close> is an inner model.\<close>

theorem Adjoin_inner_model: assumes M: "inner_model(M)" shows "inner_model(Adjoin(M,X))"
proof (rule inner_model_I)
  show "Adjoin(M,X,y)" if "Adjoin(M,X,x)" "y \<in> x" for x y
    using that L_from_mem unfolding Adjoin_def by blast
next
  fix A assume A: "\<And>x. x \<in> A \<Longrightarrow> Adjoin(M,X,x)"
  let ?a = "\<lambda>x. \<mu> \<alpha>. L_from(Seg(M,\<alpha>) \<union> {X}, x)"
  let ?\<alpha> = "\<Union>x\<in>A. ?a(x)"
  have a: "Ord(?a(x))" for x by (rule Ord_Least)
  then have \<alpha>: "Ord(?\<alpha>)" by (auto intro: Ord_UN)
  have "L_from(Seg(M,?\<alpha>) \<union> {X}, x)" if x: "x \<in> A" for x
  proof (rule Adjoin_directed [OF M a \<alpha>])
    show "?a(x) \<subseteq> ?\<alpha>" using x by blast
    from A [OF x] obtain \<beta> where "Ord(\<beta>)" "L_from(Seg(M,\<beta>) \<union> {X}, x)" unfolding Adjoin_def by blast
    then show "L_from(Seg(M,?a(x)) \<union> {X}, x)" by (rule LeastI [rotated])
  qed
  from L_from_level [OF this] obtain Y where
    Y: "L_from(Seg(M,?\<alpha>) \<union> {X}, Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). L_from(Seg(M,?\<alpha>) \<union> {X}, Z))" ..
  have up: "Adjoin(M,X,z)" if "L_from(Seg(M,?\<alpha>) \<union> {X}, z)" for z
    unfolding Adjoin_def using \<alpha> that by (intro exI conjI)
  show "\<exists>Y. Adjoin(M,X,Y) \<and> Transset(Y) \<and> A \<subseteq> Y \<and> (\<forall>Z\<in>DPow'(Y). Adjoin(M,X,Z))"
    using Y by (intro exI conjI ballI) (elim conjE, (assumption | erule up | (rule up, erule bspec, assumption)))+
qed

text \<open>It includes \<open>M\<close> and has \<open>X\<close> as an element.\<close>

theorem Adjoin_extends: assumes x: "M(x)" shows "Adjoin(M,X,x)"
proof -
  have o: "Ord(succ(rank(x)))" by simp
  have "x \<in> Seg(M,succ(rank(x)))" unfolding Seg_iff [OF o] using x by simp
  then have "x \<in> Seg(M,succ(rank(x))) \<union> {X}" by (rule UnI1)
  with L_from_base have "L_from(Seg(M,succ(rank(x))) \<union> {X}, x)" by (rule L_from_mem)
  with o show ?thesis unfolding Adjoin_def by blast
qed

theorem Adjoin_new: "Adjoin(M,X,X)"
proof -
  have "X \<in> Seg(M,0) \<union> {X}" by blast
  with L_from_base have "L_from(Seg(M,0) \<union> {X}, X)" by (rule L_from_mem)
  with Ord_0 show ?thesis unfolding Adjoin_def by blast
qed

text \<open>It is the least such inner model.\<close>

theorem Adjoin_least:
  assumes M: "inner_model(M)" and N: "inner_model(N)" "\<And>x. M(x) \<Longrightarrow> N(x)" "N(X)" and x: "Adjoin(M,X,x)"
  shows "N(x)"
proof -
  interpret M: inner M using M by unfold_locales
  interpret inner N using N(1) by unfold_locales
  from x obtain \<alpha> where \<alpha>: "Ord(\<alpha>)" and x: "L_from(Seg(M,\<alpha>) \<union> {X}, x)" unfolding Adjoin_def by blast
  have S: "N(Seg(M,\<alpha>))" using M.N_Seg [OF \<alpha>] by (rule N(2))
  have "N(Seg(M,\<alpha>) \<union> {X})" by (rule N_by, intro closure FN_const [OF S] FN_const [OF N(3)])
  from L_from_least [OF N(1) this x] show ?thesis .
qed

end
