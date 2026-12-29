theory Uniform_Algebra
  imports Finite_Conditions
begin

text \<open>
  The complete Boolean algebra of Theorem D.

  Let \<open>V\<close> be an inner model, \<open>\<eta> > 0\<close> an ordinal and \<open>H\<close> the class HOD of \<open>V\<close>. The algebra is generated in \<open>H\<close> by the tests
  \<open>g(i) \<in> g(j)\<close> for \<open>i,j < \<omega>\<close>. Its elements are described by terms. A term is either a test or the statement that all terms
  in a given set of terms are false. A term \<open>t\<close> has a value \<open>ev(Y,t)\<close> for every nonempty transitive \<open>Y \<subseteq> V_\<eta>\<close>, which is a
  regular open subset of the forcing notion \<open>Fn(Y)\<close>. Two terms are identified if they have the same value for all these
  \<open>Y\<close>. This relation is definable in \<open>V\<close> from \<open>\<eta>\<close>, and so its restriction to a set of terms in \<open>H\<close> is in \<open>H\<close>.

  In the paper the algebra is a subalgebra of the algebra of all ordinal definable elements of the product of the
  regular open algebras of the forcing notions \<open>Fn(Y)\<close>. The values here are the coordinates of these elements.
\<close>

section \<open>Boolean algebras\<close>

definition is_partial_order :: "[i,i] \<Rightarrow> o"
  where "is_partial_order(C,leq) \<equiv> leq \<subseteq> C \<times> C \<and> (\<forall>x\<in>C. \<langle>x,x\<rangle> \<in> leq) \<and>
    (\<forall>x\<in>C. \<forall>y\<in>C. \<langle>x,y\<rangle> \<in> leq \<and> \<langle>y,x\<rangle> \<in> leq \<longrightarrow> x = y) \<and>
    (\<forall>x\<in>C. \<forall>y\<in>C. \<forall>z\<in>C. \<langle>x,y\<rangle> \<in> leq \<and> \<langle>y,z\<rangle> \<in> leq \<longrightarrow> \<langle>x,z\<rangle> \<in> leq)"

definition is_sup :: "[i,i,i,i] \<Rightarrow> o"
  where "is_sup(C,leq,A,x) \<equiv> x \<in> C \<and> (\<forall>a\<in>A. \<langle>a,x\<rangle> \<in> leq) \<and> (\<forall>y\<in>C. (\<forall>a\<in>A. \<langle>a,y\<rangle> \<in> leq) \<longrightarrow> \<langle>x,y\<rangle> \<in> leq)"

definition is_inf :: "[i,i,i,i] \<Rightarrow> o"
  where "is_inf(C,leq,A,x) \<equiv> x \<in> C \<and> (\<forall>a\<in>A. \<langle>x,a\<rangle> \<in> leq) \<and> (\<forall>y\<in>C. (\<forall>a\<in>A. \<langle>y,a\<rangle> \<in> leq) \<longrightarrow> \<langle>y,x\<rangle> \<in> leq)"

definition complement_of :: "[i,i,i,i,i,i] \<Rightarrow> o"
  where "complement_of(C,leq,bot,top,x,y) \<equiv> y \<in> C \<and> is_inf(C,leq,{x,y},bot) \<and> is_sup(C,leq,{x,y},top)"

text \<open>A Boolean algebra is a distributive lattice with a least element, a greatest element and complements.\<close>

definition Boolean_algebra :: "[i,i,i,i] \<Rightarrow> o"
  where "Boolean_algebra(C,leq,bot,top) \<equiv> is_partial_order(C,leq) \<and> bot \<in> C \<and> top \<in> C \<and> bot \<noteq> top \<and>
    (\<forall>x\<in>C. \<langle>bot,x\<rangle> \<in> leq \<and> \<langle>x,top\<rangle> \<in> leq) \<and>
    (\<forall>x\<in>C. \<forall>y\<in>C. (\<exists>z. is_sup(C,leq,{x,y},z)) \<and> (\<exists>z. is_inf(C,leq,{x,y},z))) \<and>
    (\<forall>x\<in>C. \<forall>y\<in>C. \<forall>z\<in>C. \<forall>s t u v. is_sup(C,leq,{y,z},s) \<and> is_inf(C,leq,{x,s},t) \<and> is_inf(C,leq,{x,y},u) \<and> is_inf(C,leq,{x,z},v)
      \<longrightarrow> is_sup(C,leq,{u,v},t)) \<and>
    (\<forall>x\<in>C. \<exists>y. complement_of(C,leq,bot,top,x,y))"

text \<open>Completeness and countable generation in the sense of a class \<open>M\<close>\<close>

definition complete_in :: "[i \<Rightarrow> o,i,i] \<Rightarrow> o"
  where "complete_in(M,C,leq) \<equiv> \<forall>A. M(A) \<and> A \<subseteq> C \<longrightarrow> (\<exists>x. is_sup(C,leq,A,x))"

definition countable_in :: "[i \<Rightarrow> o,i] \<Rightarrow> o"
  where "countable_in(M,A) \<equiv> \<exists>f. M(f) \<and> f \<in> inj(A,nat)"

definition countably_generated_in :: "[i \<Rightarrow> o,i,i,i,i] \<Rightarrow> o"
  where "countably_generated_in(M,C,leq,bot,top) \<equiv> \<exists>E. M(E) \<and> E \<subseteq> C \<and> countable_in(M,E) \<and>
    (\<forall>B. M(B) \<and> E \<subseteq> B \<and> B \<subseteq> C \<and> (\<forall>x\<in>B. \<forall>y. complement_of(C,leq,bot,top,x,y) \<longrightarrow> y \<in> B) \<and>
      (\<forall>A x. M(A) \<and> A \<subseteq> B \<and> is_sup(C,leq,A,x) \<longrightarrow> x \<in> B) \<longrightarrow> B = C)"

section \<open>Regular open sets\<close>

lemma none_none: "p \<in> none_below(P,leq,none_below(P,leq,A)) \<longleftrightarrow> p \<in> P \<and> (\<forall>q\<in>P. \<langle>q,p\<rangle> \<in> leq \<longrightarrow> (\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> r \<in> A))"
  unfolding none_below_def by blast

lemma none_anti: "A \<subseteq> B \<Longrightarrow> none_below(P,leq,B) \<subseteq> none_below(P,leq,A)"
  unfolding none_below_def by blast

lemma none_Un: "none_below(P,leq,A \<union> B) = none_below(P,leq,A) \<inter> none_below(P,leq,B)"
  unfolding none_below_def by blast

definition regular_open :: "[i,i,i] \<Rightarrow> o"
  where "regular_open(P,leq,A) \<equiv> open_set(P,leq,A) \<and> none_below(P,leq,none_below(P,leq,A)) = A"

lemma open_none_none: assumes P: "forcing_notion(P,leq,top)" and A: "open_set(P,leq,A)"
  shows "A \<subseteq> none_below(P,leq,none_below(P,leq,A))"
proof
  fix p assume p: "p \<in> A"
  have pP: "p \<in> P" using A p by (rule open_D(2))
  show "p \<in> none_below(P,leq,none_below(P,leq,A))" unfolding none_none
  proof (intro conjI ballI impI)
    fix q assume q: "q \<in> P" "\<langle>q,p\<rangle> \<in> leq"
    have "q \<in> A" using A p q by (rule open_D(1))
    then show "\<exists>r\<in>P. \<langle>r,q\<rangle> \<in> leq \<and> r \<in> A" using q(1) forcing_notionD(2) [OF P q(1)] by blast
  qed (rule pP)
qed

lemma regular_none: assumes P: "forcing_notion(P,leq,top)" and A: "open_set(P,leq,A)"
  shows "regular_open(P,leq,none_below(P,leq,A))"
  unfolding regular_open_def
proof (intro conjI equalityI)
  show o: "open_set(P,leq,none_below(P,leq,A))" by (rule open_none_below [OF P])
  show "none_below(P,leq,A) \<subseteq> none_below(P,leq,none_below(P,leq,none_below(P,leq,A)))" by (rule open_none_none [OF P o])
  show "none_below(P,leq,none_below(P,leq,none_below(P,leq,A))) \<subseteq> none_below(P,leq,A)"
    by (rule none_anti [OF open_none_none [OF P A]])
qed

lemma regular_open_D: "regular_open(P,leq,A) \<Longrightarrow> open_set(P,leq,A)" "regular_open(P,leq,A) \<Longrightarrow> none_below(P,leq,none_below(P,leq,A)) = A"
  unfolding regular_open_def by blast+

section \<open>The values of the tests and of the terms\<close>

text \<open>\<open>test_set(Y,i,j)\<close> is the set of all \<open>p\<close> with \<open>p(i) \<in> p(j)\<close>.\<close>

definition test_set :: "[i,i,i] \<Rightarrow> i"
  where "test_set(Y,i,j) \<equiv> {p\<in>Fn(Y). \<exists>x\<in>Y. \<exists>y\<in>Y. \<langle>i,x\<rangle> \<in> p \<and> \<langle>j,y\<rangle> \<in> p \<and> x \<in> y}"

text \<open>The term \<open>\<langle>0,\<langle>i,j\<rangle>\<rangle>\<close> is the test \<open>g(i) \<in> g(j)\<close>. The term \<open>\<langle>1,A\<rangle>\<close> says that all members of \<open>A\<close> are false.\<close>

definition ev :: "[i,i] \<Rightarrow> i"
  where "ev(Y) \<equiv> Vrecursor(\<lambda>f t. none_below(Fn(Y),Fn_order(Y),
    if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t)))) else (\<Union>u\<in>snd(t). f`u)))"

lemma snd_mem_rank: assumes "u \<in> snd(t)" shows "rank(u) < rank(t)"
proof -
  from assms obtain a b where t: "t = \<langle>a,b\<rangle>" using pair_or_not [of t] by auto
  have "rank(u) < rank(b)" using assms t rank_lt [of u b] by simp
  then show ?thesis unfolding t using rank_pair2 [of b a] by (rule lt_trans)
qed

lemma ev_eq: "ev(Y,t) = none_below(Fn(Y),Fn_order(Y),
    if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t)))) else (\<Union>u\<in>snd(t). ev(Y,u)))"
proof -
  let ?f = "\<lambda>x\<in>Vset(rank(t)). ev(Y,x)"
  have "ev(Y,t) = none_below(Fn(Y),Fn_order(Y),
      if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t)))) else (\<Union>u\<in>snd(t). ?f`u))"
    by (rule def_Vrecursor [OF ev_def])
  moreover have "(\<Union>u\<in>snd(t). ?f`u) = (\<Union>u\<in>snd(t). ev(Y,u))"
    by (rule UN_cong [OF refl]) (simp add: snd_mem_rank)
  ultimately show ?thesis by simp
qed

lemma ev_test: "ev(Y,\<langle>0,\<langle>i,j\<rangle>\<rangle>) = none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),test_set(Y,i,j)))"
  by (subst ev_eq) simp

lemma ev_neg: "ev(Y,\<langle>1,A\<rangle>) = none_below(Fn(Y),Fn_order(Y),\<Union>u\<in>A. ev(Y,u))"
  by (subst ev_eq) simp

lemma ev_open: "open_set(Fn(Y),Fn_order(Y),ev(Y,t))"
  by (subst ev_eq) (rule open_none_below [OF Fn_notion])

lemma ev_regular: "regular_open(Fn(Y),Fn_order(Y),ev(Y,t))"
proof (subst ev_eq, rule regular_none [OF Fn_notion])
  show "open_set(Fn(Y),Fn_order(Y),if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t))))
      else (\<Union>u\<in>snd(t). ev(Y,u)))"
    using open_none_below [OF Fn_notion] open_UN [OF ev_open] by simp
qed

context amenable
begin

lemma FN_test_set [closure]: "FNK(N,K,Y) \<Longrightarrow> FNK(N,K,F) \<Longrightarrow> FNK(N,K,J) \<Longrightarrow> FNK(N,K, \<lambda>e. test_set(Y(e),F(e),J(e)))"
  by (rule FN_app3 [of test_set], unfold test_set_def, intro closure)

lemma FN_ev [closure]: assumes y: "FNK(N,K,Y)" and t: "FNK(N,K,T)" shows "FNK(N,K, \<lambda>e. ev(Y(e),T(e)))"
proof (rule FN_app2 [of "\<lambda>t Y. ev(Y,t)", OF _ t y])
  show "FNK(N,K, \<lambda>d. ev(snd(d),fst(d)))"
  proof (rule rank_recursion [of "\<lambda>t f Y. none_below(Fn(Y),Fn_order(Y),
      if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t)))) else (\<Union>u\<in>snd(t). f`u))"
      "\<lambda>t Y. snd(t)" "\<lambda>t Y. ev(Y,t)"])
    show "FNK(N,K, \<lambda>d. none_below(Fn(snd(snd(d))),Fn_order(snd(snd(d))),
      if fst(fst(d)) = 0 then none_below(Fn(snd(snd(d))),Fn_order(snd(snd(d))),test_set(snd(snd(d)),fst(snd(fst(d))),snd(snd(fst(d)))))
      else (\<Union>u\<in>snd(fst(d)). fst(snd(d))`u)))" by (intro closure)
    show "FNK(N,K, \<lambda>d. snd(fst(d)))" by (intro closure)
    show "rank(u) < rank(t)" if "u \<in> snd(t)" for u t using that by (rule snd_mem_rank)
    show "ev(Y,t) = none_below(Fn(Y),Fn_order(Y),if fst(t) = 0 then none_below(Fn(Y),Fn_order(Y),test_set(Y,fst(snd(t)),snd(snd(t))))
      else (\<Union>u\<in>snd(t). (\<lambda>u\<in>snd(t). ev(Y,u))`u))" for t Y by (subst ev_eq) simp
  qed
qed

end

section \<open>The levels of the class of terms\<close>

definition Terms :: "[i \<Rightarrow> o,i] \<Rightarrow> i"
  where "Terms(M,\<xi>) \<equiv> transrec(\<xi>, \<lambda>x f. {0} \<times> (nat \<times> nat) \<union> (\<Union>y\<in>x. {\<langle>1,A\<rangle>. A \<in> {A\<in>Pow(f`y). M(A)}}))"

lemma Terms_eq: "Terms(M,\<xi>) = {0} \<times> (nat \<times> nat) \<union> (\<Union>\<alpha>\<in>\<xi>. {\<langle>1,A\<rangle>. A \<in> {A\<in>Pow(Terms(M,\<alpha>)). M(A)}})"
  unfolding Terms_def by (subst transrec) simp

lemma Terms_test: "i \<in> nat \<Longrightarrow> j \<in> nat \<Longrightarrow> \<langle>0,\<langle>i,j\<rangle>\<rangle> \<in> Terms(M,\<xi>)"
  by (subst Terms_eq) blast

lemma Terms_neg: "A \<subseteq> Terms(M,\<alpha>) \<Longrightarrow> M(A) \<Longrightarrow> \<alpha> \<in> \<xi> \<Longrightarrow> \<langle>1,A\<rangle> \<in> Terms(M,\<xi>)"
  by (subst Terms_eq) blast

lemma Terms_cases:
  assumes "t \<in> Terms(M,\<xi>)"
  shows "(\<exists>i\<in>nat. \<exists>j\<in>nat. t = \<langle>0,\<langle>i,j\<rangle>\<rangle>) \<or> (\<exists>\<alpha>\<in>\<xi>. \<exists>A. A \<subseteq> Terms(M,\<alpha>) \<and> M(A) \<and> t = \<langle>1,A\<rangle>)"
  using assms by (subst (asm) Terms_eq) blast

lemma Terms_mono: assumes "\<alpha> \<subseteq> \<xi>" shows "Terms(M,\<alpha>) \<subseteq> Terms(M,\<xi>)"
proof
  fix t assume "t \<in> Terms(M,\<alpha>)"
  from Terms_cases [OF this] show "t \<in> Terms(M,\<xi>)"
  proof
    assume "\<exists>i\<in>nat. \<exists>j\<in>nat. t = \<langle>0,\<langle>i,j\<rangle>\<rangle>" then show ?thesis using Terms_test [of _ _ M \<xi>] by blast
  next
    assume "\<exists>\<beta>\<in>\<alpha>. \<exists>A. A \<subseteq> Terms(M,\<beta>) \<and> M(A) \<and> t = \<langle>1,A\<rangle>"
    then obtain \<beta> A where a: "\<beta> \<in> \<alpha>" "A \<subseteq> Terms(M,\<beta>)" "M(A)" "t = \<langle>1,A\<rangle>" by blast
    show ?thesis unfolding a(4) using a(2,3) subsetD [OF assms a(1)] by (rule Terms_neg)
  qed
qed

lemma (in inner) Terms_N: assumes \<xi>: "Ord(\<xi>)" shows "N(Terms(N,\<xi>))"
proof -
  have "FN(N, \<lambda>d. Terms(N,fst(d)))"
  proof (rule eps_recursion [of "\<lambda>x f e. {0} \<times> (nat \<times> nat) \<union> (\<Union>y\<in>x. {\<langle>1,A\<rangle>. A \<in> {A\<in>Pow(f`y). N(A)}})" "\<lambda>x e. Terms(N,x)"])
    show "FN(N, \<lambda>d. {0} \<times> (nat \<times> nat) \<union> (\<Union>y\<in>fst(d). {\<langle>1,A\<rangle>. A \<in> {A\<in>Pow(fst(snd(d))`y). N(A)}}))" by (intro closure)
    show "Terms(N,x) = {0} \<times> (nat \<times> nat) \<union> (\<Union>y\<in>x. {\<langle>1,A\<rangle>. A \<in> {A\<in>Pow((\<lambda>y\<in>x. Terms(N,y))`y). N(A)}})" for x
      by (subst Terms_eq) simp
  qed
  from FN_N [OF this N_pair [OF N_Ord [OF \<xi>] N_0]] show ?thesis by simp
qed

section \<open>The algebra\<close>

locale uniform = ground V for V +
  fixes \<eta> assumes \<eta>: "Ord(\<eta>)" "0 \<in> \<eta>"
begin

interpretation O: amenable V "OD_in(V)" by (rule OD_amenable)
interpretation H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)

text \<open>The set of all nonempty transitive \<open>Y \<subseteq> V_\<eta>\<close>, in the sense of \<open>V\<close>\<close>

definition Grounds :: i
  where "Grounds \<equiv> {Y\<in>{Y\<in>Pow(Seg(V,\<eta>)). V(Y)}. Y \<noteq> 0 \<and> Transset(Y)}"

lemma GroundsD: "Y \<in> Grounds \<Longrightarrow> V(Y)" "Y \<in> Grounds \<Longrightarrow> Y \<subseteq> Seg(V,\<eta>)" "Y \<in> Grounds \<Longrightarrow> Y \<noteq> 0" "Y \<in> Grounds \<Longrightarrow> Transset(Y)"
  unfolding Grounds_def by blast+

lemma Grounds_1: "{0} \<in> Grounds"
proof -
  have "0 \<in> Seg(V,\<eta>)" unfolding Seg_iff [OF \<eta>(1)] using N_0 \<eta>(2) by simp
  moreover have "V({0})" by (rule N_by, intro closure)
  ultimately show ?thesis unfolding Grounds_def Transset_def by blast
qed

lemma Grounds_OD: "OD_in(V,Grounds)"
  unfolding Grounds_def by (rule O.N_by, intro closure O.FN_const [OF OD_Ord [OF \<eta>(1)]])

lemma Grounds_V: "V(Grounds)"
  by (rule OD_V [OF Grounds_OD])

text \<open>Two terms are identified if they have the same value for every \<open>Y\<close>.\<close>

definition same :: "[i,i] \<Rightarrow> o"
  where "same(s,t) \<equiv> \<forall>Y\<in>Grounds. ev(Y,s) = ev(Y,t)"

text \<open>Every term is identified with a term in one fixed level.\<close>

lemma stable_level: "\<exists>\<zeta>. Ord(\<zeta>) \<and> (\<forall>\<xi>. Ord(\<xi>) \<longrightarrow> (\<forall>t\<in>Terms(HOD_in(V),\<xi>). \<exists>s\<in>Terms(HOD_in(V),\<zeta>). same(t,s)))"
proof -
  let ?H = "HOD_in(V)"
  let ?P = "\<Union>Y\<in>Grounds. Fn(Y)"
  let ?F = "\<lambda>t. {z \<in> Grounds \<times> ?P. snd(z) \<in> ev(fst(z),t)}"
  let ?m = "\<lambda>s. \<mu> \<xi>. \<exists>t\<in>Terms(?H,\<xi>). ?F(t) = s"
  let ?\<zeta> = "\<Union>s\<in>Pow(Grounds \<times> ?P). ?m(s)"
  have eq: "same(t,s)" if e: "?F(t) = ?F(s)" for t s
    unfolding same_def
  proof
    fix Y assume Y: "Y \<in> Grounds"
    have m: "p \<in> ev(Y,u) \<longleftrightarrow> \<langle>Y,p\<rangle> \<in> ?F(u)" for p u using Y open_D(2) [OF ev_open, of p Y u] by auto
    show "ev(Y,t) = ev(Y,s)"
    proof (rule equality_iffI)
      fix p
      have "p \<in> ev(Y,t) \<longleftrightarrow> \<langle>Y,p\<rangle> \<in> ?F(t)" by (rule m)
      also have "\<dots> \<longleftrightarrow> \<langle>Y,p\<rangle> \<in> ?F(s)" unfolding e ..
      also have "\<dots> \<longleftrightarrow> p \<in> ev(Y,s)" by (rule iff_sym [OF m])
      finally show "p \<in> ev(Y,t) \<longleftrightarrow> p \<in> ev(Y,s)" .
    qed
  qed
  have o: "Ord(?m(s))" for s by (rule Ord_Least)
  then have o\<zeta>: "Ord(?\<zeta>)" by (auto intro: Ord_UN)
  have "\<exists>s\<in>Terms(?H,?\<zeta>). same(t,s)" if \<xi>: "Ord(\<xi>)" and t: "t \<in> Terms(?H,\<xi>)" for \<xi> t
  proof -
    let ?s = "?F(t)"
    have "\<exists>t'\<in>Terms(?H,\<xi>). ?F(t') = ?s" using t by blast
    then have "\<exists>t'\<in>Terms(?H,?m(?s)). ?F(t') = ?s" using \<xi> by (rule LeastI)
    then obtain t' where t': "t' \<in> Terms(?H,?m(?s))" "?F(t') = ?s" by blast
    have "?s \<in> Pow(Grounds \<times> ?P)" by blast
    then have "?m(?s) \<subseteq> ?\<zeta>" by blast
    from subsetD [OF Terms_mono [OF this] t'(1)] have "t' \<in> Terms(?H,?\<zeta>)" .
    moreover have "same(t,t')" using t'(2) by (intro eq) simp
    ultimately show ?thesis by blast
  qed
  then show ?thesis using o\<zeta> by blast
qed

definition level :: i
  where "level \<equiv> \<mu> \<zeta>. \<forall>\<xi>. Ord(\<xi>) \<longrightarrow> (\<forall>t\<in>Terms(HOD_in(V),\<xi>). \<exists>s\<in>Terms(HOD_in(V),\<zeta>). same(t,s))"

lemma level: "Ord(level)" "Ord(\<xi>) \<Longrightarrow> t \<in> Terms(HOD_in(V),\<xi>) \<Longrightarrow> \<exists>s\<in>Terms(HOD_in(V),level). same(t,s)"
proof -
  show "Ord(level)" unfolding level_def by (rule Ord_Least)
  from stable_level obtain \<zeta> where \<zeta>: "Ord(\<zeta>)" "\<forall>\<xi>. Ord(\<xi>) \<longrightarrow> (\<forall>t\<in>Terms(HOD_in(V),\<xi>). \<exists>s\<in>Terms(HOD_in(V),\<zeta>). same(t,s))" by blast
  have "\<forall>\<xi>. Ord(\<xi>) \<longrightarrow> (\<forall>t\<in>Terms(HOD_in(V),\<xi>). \<exists>s\<in>Terms(HOD_in(V),level). same(t,s))"
    unfolding level_def using \<zeta>(2,1) by (rule LeastI)
  then show "Ord(\<xi>) \<Longrightarrow> t \<in> Terms(HOD_in(V),\<xi>) \<Longrightarrow> \<exists>s\<in>Terms(HOD_in(V),level). same(t,s)" by blast
qed

text \<open>The set of terms, and the algebra \<open>C\<close> of their classes\<close>

definition Tm :: i
  where "Tm \<equiv> Terms(HOD_in(V),level)"

definition cls :: "i \<Rightarrow> i"
  where "cls(t) \<equiv> {s\<in>Tm. same(t,s)}"

definition C :: i
  where "C \<equiv> {cls(t). t \<in> Tm}"

text \<open>The value of a class at \<open>Y\<close>\<close>

definition value :: "[i,i] \<Rightarrow> i"
  where "value(Y,b) \<equiv> \<Union>t\<in>b. ev(Y,t)"

text \<open>\<open>neg(A)\<close> says that all members of \<open>A\<close> are false. The other operations are expressed by this one.\<close>

definition neg :: "i \<Rightarrow> i"
  where "neg(A) \<equiv> cls(\<langle>1,\<Union>(A)\<rangle>)"

definition C_leq :: i
  where "C_leq \<equiv> {d\<in>C \<times> C. \<forall>Y\<in>Grounds. value(Y,fst(d)) \<subseteq> value(Y,snd(d))}"

lemma same_refl: "same(t,t)" and same_sym: "same(s,t) \<Longrightarrow> same(t,s)" and same_trans: "same(s,t) \<Longrightarrow> same(t,u) \<Longrightarrow> same(s,u)"
  unfolding same_def by simp_all

lemma Tm_H: "HOD_in(V,Tm)"
  unfolding Tm_def by (rule H.Terms_N [OF level(1)])

lemma term_in_Tm: "Ord(\<xi>) \<Longrightarrow> t \<in> Terms(HOD_in(V),\<xi>) \<Longrightarrow> \<exists>s\<in>Tm. same(t,s)"
  unfolding Tm_def by (rule level(2))

lemma cls_eq: assumes "same(s,t)" shows "cls(s) = cls(t)"
  unfolding cls_def using same_trans [OF same_sym [OF assms]] same_trans [OF assms] by blast

lemma cls_self: "t \<in> Tm \<Longrightarrow> t \<in> cls(t)"
  unfolding cls_def using same_refl by blast

lemma C_I: "t \<in> Tm \<Longrightarrow> cls(t) \<in> C"
  unfolding C_def by blast

lemma C_D: assumes b: "b \<in> C" and t: "t \<in> b" shows "t \<in> Tm" "b = cls(t)"
proof -
  from b obtain s where s: "s \<in> Tm" "b = cls(s)" unfolding C_def by blast
  from t show "t \<in> Tm" unfolding s(2) cls_def by blast
  from t have "same(s,t)" unfolding s(2) cls_def by blast
  then show "b = cls(t)" unfolding s(2) by (rule cls_eq)
qed

lemma C_nonempty: "b \<in> C \<Longrightarrow> \<exists>t\<in>Tm. t \<in> b \<and> b = cls(t)"
  unfolding C_def using cls_self by blast

lemma value_cls: assumes t: "t \<in> Tm" and Y: "Y \<in> Grounds" shows "value(Y,cls(t)) = ev(Y,t)"
proof (intro equalityI)
  show "value(Y,cls(t)) \<subseteq> ev(Y,t)" unfolding value_def cls_def same_def using Y by auto
  show "ev(Y,t) \<subseteq> value(Y,cls(t))" unfolding value_def using cls_self [OF t] by blast
qed

lemma value_mem: assumes b: "b \<in> C" "t \<in> b" and Y: "Y \<in> Grounds" shows "value(Y,b) = ev(Y,t)"
  using value_cls [OF C_D(1) [OF b] Y] unfolding C_D(2) [OF b, symmetric] .

lemma value_open: "open_set(Fn(Y),Fn_order(Y),value(Y,b))"
  unfolding value_def by (rule open_UN [OF ev_open])

lemma value_regular: assumes b: "b \<in> C" and Y: "Y \<in> Grounds" shows "regular_open(Fn(Y),Fn_order(Y),value(Y,b))"
proof -
  from C_nonempty [OF b] obtain t where "t \<in> b" by blast
  from value_mem [OF b this Y] show ?thesis using ev_regular by simp
qed

text \<open>An element of \<open>C\<close> is determined by its values.\<close>

lemma C_eqI: assumes b: "b \<in> C" and c: "c \<in> C" and e: "\<And>Y. Y \<in> Grounds \<Longrightarrow> value(Y,b) = value(Y,c)" shows "b = c"
proof -
  from C_nonempty [OF b] obtain s where s: "s \<in> b" "b = cls(s)" by blast
  from C_nonempty [OF c] obtain t where t: "t \<in> c" "c = cls(t)" by blast
  have "same(s,t)" unfolding same_def using value_mem [OF b s(1)] value_mem [OF c t(1)] e by simp
  then show ?thesis unfolding s(2) t(2) by (rule cls_eq)
qed

lemma Union_C: "A \<subseteq> C \<Longrightarrow> \<Union>(A) \<subseteq> Tm"
  using C_D(1) by blast

lemma neg_term: assumes A: "HOD_in(V,A)" "A \<subseteq> C" shows "\<exists>s\<in>Tm. same(\<langle>1,\<Union>(A)\<rangle>,s)"
proof (rule term_in_Tm [OF Ord_succ [OF level(1)]], rule Terms_neg)
  show "\<Union>(A) \<subseteq> Terms(HOD_in(V),level)" using Union_C [OF A(2)] unfolding Tm_def .
  show "HOD_in(V,\<Union>(A))" by (rule H.N_by, intro closure H.FN_const [OF A(1)])
qed simp

lemma neg_C: assumes A: "HOD_in(V,A)" "A \<subseteq> C" shows "neg(A) \<in> C"
proof -
  from neg_term [OF A] obtain s where s: "s \<in> Tm" "same(\<langle>1,\<Union>(A)\<rangle>,s)" by blast
  show ?thesis unfolding neg_def cls_eq [OF s(2)] by (rule C_I [OF s(1)])
qed

lemma value_neg: assumes A: "HOD_in(V,A)" "A \<subseteq> C" and Y: "Y \<in> Grounds"
  shows "value(Y,neg(A)) = none_below(Fn(Y),Fn_order(Y),\<Union>b\<in>A. value(Y,b))"
proof -
  from neg_term [OF A] obtain s where s: "s \<in> Tm" "same(\<langle>1,\<Union>(A)\<rangle>,s)" by blast
  have "value(Y,neg(A)) = ev(Y,s)" unfolding neg_def cls_eq [OF s(2)] using s(1) Y by (rule value_cls)
  also have "\<dots> = ev(Y,\<langle>1,\<Union>(A)\<rangle>)" using s(2) Y unfolding same_def by simp
  also have "\<dots> = none_below(Fn(Y),Fn_order(Y),\<Union>u\<in>\<Union>(A). ev(Y,u))" by (rule ev_neg)
  also have "(\<Union>u\<in>\<Union>(A). ev(Y,u)) = (\<Union>b\<in>A. value(Y,b))" unfolding value_def by blast
  finally show ?thesis .
qed

subsection \<open>The algebra is in \<open>H\<close>\<close>

lemma FN_value_V [closure]: "FNK(V,OD_in(V),Y) \<Longrightarrow> FNK(V,OD_in(V),B) \<Longrightarrow> FNK(V,OD_in(V), \<lambda>e. value(Y(e),B(e)))"
  by (rule O.FN_app2 [of value], unfold value_def, intro closure)

lemma SEP_same_V: "SEP(OD_in(V), \<lambda>d. same(fst(d),snd(d)))"
  unfolding same_def by (intro closure O.FN_const [OF Grounds_OD])

lemma SEP_same [closure]: "FN(HOD_in(V),A) \<Longrightarrow> FN(HOD_in(V),B) \<Longrightarrow> SEP(HOD_in(V), \<lambda>e. same(A(e),B(e)))"
  by (rule H.SEP_app2 [of same, OF SEP_HOD [OF SEP_same_V]])

lemma FN_cls [closure]: "FN(HOD_in(V),A) \<Longrightarrow> FN(HOD_in(V), \<lambda>e. cls(A(e)))"
  by (rule H.FN_app1 [of cls], unfold cls_def, intro closure H.FN_const [OF Tm_H])

lemma FN_neg [closure]: "FN(HOD_in(V),A) \<Longrightarrow> FN(HOD_in(V), \<lambda>e. neg(A(e)))"
  unfolding neg_def by (intro closure)

lemma C_H: "HOD_in(V,C)"
  unfolding C_def by (rule H.N_by, intro closure H.FN_const [OF Tm_H])

lemma C_leq_H: "HOD_in(V,C_leq)"
  unfolding C_leq_def
proof (rule H.SEP_D)
  show "SEP(HOD_in(V), \<lambda>d. \<forall>Y\<in>Grounds. value(Y,fst(d)) \<subseteq> value(Y,snd(d)))"
    by (rule SEP_HOD, intro closure O.FN_const [OF Grounds_OD])
  show "HOD_in(V,C \<times> C)" by (rule H.N_by, intro closure H.FN_const [OF C_H])
qed

lemma C_mem_H: "b \<in> C \<Longrightarrow> HOD_in(V,b)"
  by (rule HOD_mem [OF C_H])

lemma single_H: "b \<in> C \<Longrightarrow> HOD_in(V,{b})" and double_H: "b \<in> C \<Longrightarrow> c \<in> C \<Longrightarrow> HOD_in(V,{b,c})"
  by (rule H.N_by, intro closure H.FN_const C_mem_H, assumption+)+

subsection \<open>Greatest and least element, joins and meets\<close>

definition C_top :: i where "C_top \<equiv> neg(0)"

definition C_bot :: i where "C_bot \<equiv> neg({C_top})"

definition C_sup :: "i \<Rightarrow> i" where "C_sup(A) \<equiv> neg({neg(A)})"

definition C_inf :: "[i,i] \<Rightarrow> i" where "C_inf(b,c) \<equiv> neg({neg({b}),neg({c})})"

lemma C_closed:
  "C_top \<in> C" "C_bot \<in> C" "HOD_in(V,A) \<Longrightarrow> A \<subseteq> C \<Longrightarrow> C_sup(A) \<in> C" "b \<in> C \<Longrightarrow> neg({b}) \<in> C" "b \<in> C \<Longrightarrow> c \<in> C \<Longrightarrow> C_inf(b,c) \<in> C"
proof -
  show t: "C_top \<in> C" unfolding C_top_def by (rule neg_C [OF H.N_0]) blast
  show n: "neg({b}) \<in> C" if "b \<in> C" for b using that by (intro neg_C [OF single_H]) blast+
  show "C_bot \<in> C" unfolding C_bot_def by (rule n [OF t])
  show "HOD_in(V,A) \<Longrightarrow> A \<subseteq> C \<Longrightarrow> C_sup(A) \<in> C" unfolding C_sup_def by (rule n [OF neg_C])
  show "C_inf(b,c) \<in> C" if "b \<in> C" "c \<in> C" for b c
    unfolding C_inf_def by (rule neg_C [OF double_H [OF n [OF that(1)] n [OF that(2)]]]) (use n that in blast)
qed

lemma value_ops:
  assumes Y: "Y \<in> Grounds"
  shows "value(Y,C_top) = Fn(Y)" "value(Y,C_bot) = 0"
    "HOD_in(V,A) \<Longrightarrow> A \<subseteq> C \<Longrightarrow> value(Y,C_sup(A)) = none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),\<Union>b\<in>A. value(Y,b)))"
    "b \<in> C \<Longrightarrow> value(Y,neg({b})) = none_below(Fn(Y),Fn_order(Y),value(Y,b))"
    "b \<in> C \<Longrightarrow> c \<in> C \<Longrightarrow> value(Y,C_inf(b,c)) = value(Y,b) \<inter> value(Y,c)"
proof -
  show t: "value(Y,C_top) = Fn(Y)"
    unfolding C_top_def by (subst value_neg [OF H.N_0 _ Y]) (simp_all add: none_below_def)
  show n: "value(Y,neg({b})) = none_below(Fn(Y),Fn_order(Y),value(Y,b))" if b: "b \<in> C" for b
    using value_neg [OF single_H [OF b] _ Y] b by simp
  show "value(Y,C_bot) = 0" unfolding C_bot_def n [OF C_closed(1)] t
    unfolding none_below_def using forcing_notionD(2) [OF Fn_notion] by blast
  show "value(Y,C_sup(A)) = none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),\<Union>b\<in>A. value(Y,b)))"
    if A: "HOD_in(V,A)" "A \<subseteq> C" for A
    unfolding C_sup_def n [OF neg_C [OF A]] value_neg [OF A Y] ..
  show "value(Y,C_inf(b,c)) = value(Y,b) \<inter> value(Y,c)" if b: "b \<in> C" and c: "c \<in> C" for b c
  proof -
    note nb = C_closed(4) [OF b] and nc = C_closed(4) [OF c]
    have "value(Y,C_inf(b,c)) = none_below(Fn(Y),Fn_order(Y),\<Union>d\<in>{neg({b}),neg({c})}. value(Y,d))"
      unfolding C_inf_def by (rule value_neg [OF double_H [OF nb nc] _ Y]) (use nb nc in blast)
    also have "(\<Union>d\<in>{neg({b}),neg({c})}. value(Y,d)) = none_below(Fn(Y),Fn_order(Y),value(Y,b)) \<union> none_below(Fn(Y),Fn_order(Y),value(Y,c))"
      using n [OF b] n [OF c] by simp
    also have "none_below(Fn(Y),Fn_order(Y),\<dots>) = value(Y,b) \<inter> value(Y,c)"
      unfolding none_Un regular_open_D(2) [OF value_regular [OF b Y]] regular_open_D(2) [OF value_regular [OF c Y]] ..
    finally show ?thesis .
  qed
qed

subsection \<open>The order\<close>

lemma C_leq_iff: "\<langle>b,c\<rangle> \<in> C_leq \<longleftrightarrow> b \<in> C \<and> c \<in> C \<and> (\<forall>Y\<in>Grounds. value(Y,b) \<subseteq> value(Y,c))"
  unfolding C_leq_def by auto

lemma C_leq_order: "is_partial_order(C,C_leq)"
  unfolding is_partial_order_def
proof (intro conjI ballI impI)
  show "C_leq \<subseteq> C \<times> C" unfolding C_leq_def by blast
  show "\<langle>b,b\<rangle> \<in> C_leq" if "b \<in> C" for b unfolding C_leq_iff using that by blast
  show "b = c" if "b \<in> C" "c \<in> C" "\<langle>b,c\<rangle> \<in> C_leq \<and> \<langle>c,b\<rangle> \<in> C_leq" for b c
    using that(1,2) by (rule C_eqI) (use that(3) in \<open>unfold C_leq_iff, blast\<close>)
  show "\<langle>b,d\<rangle> \<in> C_leq" if "b \<in> C" "c \<in> C" "d \<in> C" "\<langle>b,c\<rangle> \<in> C_leq \<and> \<langle>c,d\<rangle> \<in> C_leq" for b c d
    using that unfolding C_leq_iff by blast
qed

lemma C_sup: assumes A: "HOD_in(V,A)" "A \<subseteq> C" shows "is_sup(C,C_leq,A,C_sup(A))"
  unfolding is_sup_def
proof (intro conjI ballI impI)
  note s = C_closed(3) [OF A]
  show "C_sup(A) \<in> C" by (rule s)
  have o: "open_set(Fn(Y),Fn_order(Y),\<Union>b\<in>A. value(Y,b))" for Y by (rule open_UN [OF value_open])
  show "\<langle>a,C_sup(A)\<rangle> \<in> C_leq" if a: "a \<in> A" for a unfolding C_leq_iff
  proof (intro conjI ballI)
    fix Y assume Y: "Y \<in> Grounds"
    show "value(Y,a) \<subseteq> value(Y,C_sup(A))" unfolding value_ops(3) [OF Y A]
      using open_none_none [OF Fn_notion o] a by blast
  qed (use a A s in blast)+
  show "\<langle>C_sup(A),c\<rangle> \<in> C_leq" if c: "c \<in> C" "\<forall>a\<in>A. \<langle>a,c\<rangle> \<in> C_leq" for c unfolding C_leq_iff
  proof (intro conjI ballI)
    fix Y assume Y: "Y \<in> Grounds"
    have "(\<Union>b\<in>A. value(Y,b)) \<subseteq> value(Y,c)" using c(2) Y unfolding C_leq_iff by blast
    then have "none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),\<Union>b\<in>A. value(Y,b))) \<subseteq>
        none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),value(Y,c)))" by (intro none_anti)
    then show "value(Y,C_sup(A)) \<subseteq> value(Y,c)"
      unfolding value_ops(3) [OF Y A] regular_open_D(2) [OF value_regular [OF c(1) Y]] .
  qed (use c s in blast)+
qed

lemma C_inf: assumes b: "b \<in> C" and c: "c \<in> C" shows "is_inf(C,C_leq,{b,c},C_inf(b,c))"
  unfolding is_inf_def
proof (intro conjI ballI impI)
  note i = C_closed(5) [OF b c]
  show "C_inf(b,c) \<in> C" by (rule i)
  show "\<langle>C_inf(b,c),a\<rangle> \<in> C_leq" if "a \<in> {b,c}" for a unfolding C_leq_iff using that b c i value_ops(5) [OF _ b c] by auto
  show "\<langle>d,C_inf(b,c)\<rangle> \<in> C_leq" if "d \<in> C" "\<forall>a\<in>{b,c}. \<langle>d,a\<rangle> \<in> C_leq" for d
    using that i value_ops(5) [OF _ b c] unfolding C_leq_iff by auto
qed

lemma C_antisym: "\<langle>x,y\<rangle> \<in> C_leq \<Longrightarrow> \<langle>y,x\<rangle> \<in> C_leq \<Longrightarrow> x = y"
  by (rule C_eqI) (unfold C_leq_iff, blast+)

lemma sup_unique: assumes x: "is_sup(C,C_leq,A,x)" and y: "is_sup(C,C_leq,A,y)" shows "x = y"
proof (rule C_antisym)
  show "\<langle>x,y\<rangle> \<in> C_leq" using x y unfolding is_sup_def by blast
  show "\<langle>y,x\<rangle> \<in> C_leq" using x y unfolding is_sup_def by blast
qed

lemma inf_unique: assumes x: "is_inf(C,C_leq,A,x)" and y: "is_inf(C,C_leq,A,y)" shows "x = y"
proof (rule C_antisym)
  show "\<langle>x,y\<rangle> \<in> C_leq" using x y unfolding is_inf_def by blast
  show "\<langle>y,x\<rangle> \<in> C_leq" using x y unfolding is_inf_def by blast
qed

theorem C_complete: "complete_in(HOD_in(V),C,C_leq)"
  unfolding complete_in_def using C_sup by blast

lemma C_complement: assumes x: "x \<in> C" shows "complement_of(C,C_leq,C_bot,C_top,x,neg({x}))"
proof -
  note P = Fn_notion
  let ?y = "neg({x})"
  note y = C_closed(4) [OF x]
  note v = value_ops(4) [OF _ x]
  have i: "C_inf(x,?y) = C_bot"
  proof (rule C_eqI [OF C_closed(5) [OF x y] C_closed(2)])
    fix Y assume Y: "Y \<in> Grounds"
    show "value(Y,C_inf(x,?y)) = value(Y,C_bot)" unfolding value_ops(5) [OF Y x y] value_ops(2) [OF Y] v [OF Y]
      unfolding none_below_def using forcing_notionD(2) [OF P] by blast
  qed
  have s: "C_sup({x,?y}) = C_top"
  proof (rule C_eqI [OF C_closed(3) [OF double_H [OF x y]] C_closed(1)])
    show "{x,?y} \<subseteq> C" using x y by blast
    fix Y assume Y: "Y \<in> Grounds"
    have "value(Y,C_sup({x,?y})) = none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),value(Y,x) \<union> none_below(Fn(Y),Fn_order(Y),value(Y,x))))"
      using value_ops(3) [OF Y double_H [OF x y]] x y v [OF Y] by simp
    also have "\<dots> = Fn(Y)" unfolding none_Un
      by (unfold none_below_def, use forcing_notionD(2) [OF P] in blast)
    also have "\<dots> = value(Y,C_top)" by (rule value_ops(1) [OF Y, symmetric])
    finally show "value(Y,C_sup({x,?y})) = value(Y,C_top)" .
  qed
  show ?thesis unfolding complement_of_def
    using y C_inf [OF x y] C_sup [OF double_H [OF x y]] x y unfolding i s by blast
qed

theorem C_Boolean: "Boolean_algebra(C,C_leq,C_bot,C_top)"
  unfolding Boolean_algebra_def
proof (intro conjI ballI allI impI)
  note P = Fn_notion
  show "is_partial_order(C,C_leq)" by (rule C_leq_order)
  show "C_bot \<in> C" "C_top \<in> C" by (rule C_closed)+
  show "C_bot \<noteq> C_top"
  proof
    assume "C_bot = C_top"
    then have "Fn({0}) = 0" using value_ops(1,2) [OF Grounds_1] by simp
    then show False using Fn_0 [of "{0}"] by simp
  qed
  show "\<langle>C_bot,x\<rangle> \<in> C_leq" if "x \<in> C" for x unfolding C_leq_iff using that C_closed(2) value_ops(2) by auto
  show "\<langle>x,C_top\<rangle> \<in> C_leq" if "x \<in> C" for x unfolding C_leq_iff
    using that C_closed(1) value_ops(1) value_open [unfolded open_set_def] by auto
  show "\<exists>z. is_sup(C,C_leq,{x,y},z)" if "x \<in> C" "y \<in> C" for x y using C_sup [OF double_H [OF that]] that by blast
  show "\<exists>z. is_inf(C,C_leq,{x,y},z)" if "x \<in> C" "y \<in> C" for x y using C_inf [OF that] by blast
  fix x assume x: "x \<in> C"
  show "\<exists>y. complement_of(C,C_leq,C_bot,C_top,x,y)" using C_complement [OF x] by blast
  fix y z s t u v
  assume y: "y \<in> C" and z: "z \<in> C"
    and h: "is_sup(C,C_leq,{y,z},s) \<and> is_inf(C,C_leq,{x,s},t) \<and> is_inf(C,C_leq,{x,y},u) \<and> is_inf(C,C_leq,{x,z},v)"
  have yz: "HOD_in(V,{y,z})" "{y,z} \<subseteq> C" using double_H [OF y z] y z by blast+
  have s: "s = C_sup({y,z})" using h C_sup [OF yz] by (blast intro: sup_unique)
  have sC: "s \<in> C" unfolding s by (rule C_closed(3) [OF yz])
  have t: "t = C_inf(x,s)" using h C_inf [OF x sC] by (blast intro: inf_unique)
  have u: "u = C_inf(x,y)" using h C_inf [OF x y] by (blast intro: inf_unique)
  have v: "v = C_inf(x,z)" using h C_inf [OF x z] by (blast intro: inf_unique)
  have uC: "u \<in> C" "v \<in> C" "t \<in> C" unfolding u v t by (intro C_closed(5) x y z sC)+
  have uv: "HOD_in(V,{u,v})" "{u,v} \<subseteq> C" using double_H [OF uC(1,2)] uC by blast+
  have "t = C_sup({u,v})"
  proof (rule C_eqI [OF uC(3) C_closed(3) [OF uv]])
    fix Y assume Y: "Y \<in> Grounds"
    let ?n = "none_below(Fn(Y),Fn_order(Y))"
    let ?a = "value(Y,x)" and ?b = "value(Y,y)" and ?c = "value(Y,z)"
    have r: "?n(?n(?a)) = ?a" by (rule regular_open_D(2) [OF value_regular [OF x Y]])
    have o: "open_set(Fn(Y),Fn_order(Y),?a)" by (rule value_open)
    have vs: "value(Y,s) = ?n(?n(?b \<union> ?c))" unfolding s using value_ops(3) [OF Y yz] by simp
    have "value(Y,t) = ?a \<inter> ?n(?n(?b \<union> ?c))"
      using value_ops(5) [OF Y x sC] unfolding t [symmetric] vs .
    also have "\<dots> = ?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c)))"
    proof (intro equalityI Int_greatest)
      show "?a \<inter> ?n(?n(?b \<union> ?c)) \<subseteq> ?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c)))"
      proof
        fix p assume "p \<in> ?a \<inter> ?n(?n(?b \<union> ?c))"
        then have p: "p \<in> ?a" "p \<in> ?n(?n(?b \<union> ?c))" by blast+
        from p(2) have pF: "p \<in> Fn(Y)" and pd: "\<forall>q\<in>Fn(Y). \<langle>q,p\<rangle> \<in> Fn_order(Y) \<longrightarrow> (\<exists>r\<in>Fn(Y). \<langle>r,q\<rangle> \<in> Fn_order(Y) \<and> r \<in> ?b \<union> ?c)"
          unfolding none_none by blast+
        show "p \<in> ?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c)))" unfolding none_none
        proof (intro conjI ballI impI)
          show "p \<in> Fn(Y)" by (rule pF)
          fix q assume q: "q \<in> Fn(Y)" "\<langle>q,p\<rangle> \<in> Fn_order(Y)"
          then obtain r where r: "r \<in> Fn(Y)" "\<langle>r,q\<rangle> \<in> Fn_order(Y)" "r \<in> ?b \<union> ?c" using pd by blast
          have "\<langle>r,p\<rangle> \<in> Fn_order(Y)" using forcing_notionD(4) [OF P r(1) q(1) pF r(2) q(2)] .
          then have "r \<in> ?a" by (rule open_D(1) [OF o p(1) r(1)])
          then show "\<exists>r\<in>Fn(Y). \<langle>r,q\<rangle> \<in> Fn_order(Y) \<and> r \<in> (?a \<inter> ?b) \<union> (?a \<inter> ?c)" using r by blast
        qed
      qed
      have "?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c))) \<subseteq> ?n(?n(?a))" by (intro none_anti) blast
      then show "?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c))) \<subseteq> ?a" unfolding r .
      show "?n(?n((?a \<inter> ?b) \<union> (?a \<inter> ?c))) \<subseteq> ?n(?n(?b \<union> ?c))" by (intro none_anti) blast
    qed
    also have "\<dots> = value(Y,C_sup({u,v}))"
      unfolding value_ops(3) [OF Y uv] using value_ops(5) [OF Y x y] value_ops(5) [OF Y x z] by (simp add: u v)
    finally show "value(Y,t) = value(Y,C_sup({u,v}))" .
  qed
  then show "is_sup(C,C_leq,{u,v},t)" using C_sup [OF uv] by simp
qed

subsection \<open>The algebra is countably generated\<close>

lemma pi_cls: "i \<in> nat \<Longrightarrow> j \<in> nat \<Longrightarrow> \<langle>0,\<langle>i,j\<rangle>\<rangle> \<in> Tm"
  unfolding Tm_def by (rule Terms_test)

text \<open>The generator \<open>g(i) \<in> g(j)\<close>\<close>

definition gtest :: "[i,i] \<Rightarrow> i"
  where "gtest(i,j) \<equiv> cls(\<langle>0,\<langle>i,j\<rangle>\<rangle>)"

lemma gtest_C: "i \<in> nat \<Longrightarrow> j \<in> nat \<Longrightarrow> gtest(i,j) \<in> C"
  unfolding gtest_def by (rule C_I [OF pi_cls])

lemma value_gtest: assumes ij: "i \<in> nat" "j \<in> nat" and Y: "Y \<in> Grounds"
  shows "value(Y,gtest(i,j)) = none_below(Fn(Y),Fn_order(Y),none_below(Fn(Y),Fn_order(Y),test_set(Y,i,j)))"
  unfolding gtest_def value_cls [OF pi_cls [OF ij] Y] by (rule ev_test)

lemma FN_gtest [closure]: "FN(HOD_in(V),A) \<Longrightarrow> FN(HOD_in(V),B) \<Longrightarrow> FN(HOD_in(V), \<lambda>e. gtest(A(e),B(e)))"
  unfolding gtest_def by (intro closure)

theorem C_generated: "countably_generated_in(HOD_in(V),C,C_leq,C_bot,C_top)"
  unfolding countably_generated_in_def
proof (intro exI conjI allI impI)
  let ?H = "HOD_in(V)"
  let ?E = "{gtest(fst(z),snd(z)). z \<in> nat \<times> nat}"
  show "?H(?E)" by (rule H.N_by, intro closure)
  show EC: "?E \<subseteq> C" using gtest_C by auto
  show "countable_in(?H,?E)" unfolding countable_in_def
  proof -
    from H.pairs_countable obtain c where c: "?H(c)" "c \<in> inj(nat \<times> nat,nat)" by blast
    have "?H(nat \<times> nat)" by (rule H.N_by, intro closure)
    moreover have "FN(?H, \<lambda>z. gtest(fst(z),snd(z)))" by (intro closure)
    ultimately show "\<exists>f. ?H(f) \<and> f \<in> inj(?E,nat)" using c by (intro H.countable_image)
  qed
  fix B assume h: "?H(B) \<and> ?E \<subseteq> B \<and> B \<subseteq> C \<and> (\<forall>x\<in>B. \<forall>y. complement_of(C,C_leq,C_bot,C_top,x,y) \<longrightarrow> y \<in> B) \<and>
      (\<forall>A x. ?H(A) \<and> A \<subseteq> B \<and> is_sup(C,C_leq,A,x) \<longrightarrow> x \<in> B)"
  then have B: "?E \<subseteq> B" "B \<subseteq> C" and Bc: "\<And>x y. x \<in> B \<Longrightarrow> complement_of(C,C_leq,C_bot,C_top,x,y) \<Longrightarrow> y \<in> B"
    and Bs: "\<And>A x. ?H(A) \<Longrightarrow> A \<subseteq> B \<Longrightarrow> is_sup(C,C_leq,A,x) \<Longrightarrow> x \<in> B" by blast+
  have all: "\<forall>t\<in>Terms(?H,\<xi>). t \<in> Tm \<longrightarrow> cls(t) \<in> B" if "Ord(\<xi>)" for \<xi> using that
  proof (induct \<xi> rule: trans_induct)
    case (step \<xi>)
    show ?case
    proof (intro ballI impI)
      fix t assume t: "t \<in> Terms(?H,\<xi>)" and tT: "t \<in> Tm"
      from Terms_cases [OF t] show "cls(t) \<in> B"
      proof
        assume "\<exists>i\<in>nat. \<exists>j\<in>nat. t = \<langle>0,\<langle>i,j\<rangle>\<rangle>"
        then obtain i j where ij: "i \<in> nat" "j \<in> nat" "t = \<langle>0,\<langle>i,j\<rangle>\<rangle>" by blast
        have "gtest(i,j) \<in> ?E" by (rule RepFun_eqI [of _ _ "\<langle>i,j\<rangle>"]) (use ij in simp_all)
        then show ?thesis using B(1) unfolding ij(3) gtest_def by blast
      next
        assume "\<exists>\<alpha>\<in>\<xi>. \<exists>A. A \<subseteq> Terms(?H,\<alpha>) \<and> ?H(A) \<and> t = \<langle>1,A\<rangle>"
        then obtain \<alpha> A where A: "\<alpha> \<in> \<xi>" "A \<subseteq> Terms(?H,\<alpha>)" "?H(A)" "t = \<langle>1,A\<rangle>" by blast
        have AT: "A \<subseteq> Tm"
        proof -
          from tT have "t \<in> Terms(?H,level)" unfolding Tm_def .
          from Terms_cases [OF this] obtain \<beta> where "\<beta> \<in> level" "A \<subseteq> Terms(?H,\<beta>)" unfolding A(4) by auto
          moreover have "\<beta> \<subseteq> level" using level(1) \<open>\<beta> \<in> level\<close> unfolding Ord_def Transset_def by blast
          ultimately show ?thesis unfolding Tm_def using Terms_mono [of \<beta> level ?H] by (blast intro: subset_trans)
        qed
        let ?A = "{cls(u). u \<in> A}"
        have A2: "?H(?A)" by (rule H.N_by, intro closure H.FN_const [OF A(3)])
        have AB: "?A \<subseteq> B" using step(2) [OF A(1)] A(2) AT by blast
        have AC: "?A \<subseteq> C" using AB B(2) by blast
        let ?s = "C_sup(?A)"
        have sB: "?s \<in> B" using A2 AB C_sup [OF A2 AC] by (rule Bs)
        have sC: "?s \<in> C" using sB B(2) by blast
        have nB: "neg({?s}) \<in> B" using sB C_complement [OF sC] by (rule Bc)
        have "cls(t) = neg({?s})"
        proof (rule C_eqI [OF C_I [OF tT] C_closed(4) [OF sC]])
          fix Y assume Y: "Y \<in> Grounds"
          let ?n = "none_below(Fn(Y),Fn_order(Y))"
          let ?U = "\<Union>u\<in>A. ev(Y,u)"
          have U: "(\<Union>b\<in>?A. value(Y,b)) = ?U"
          proof -
            have "(\<Union>b\<in>?A. value(Y,b)) = (\<Union>u\<in>A. value(Y,cls(u)))" by blast
            also have "\<dots> = ?U" using AT by (intro UN_cong refl value_cls [OF _ Y]) blast
            finally show ?thesis .
          qed
          have "value(Y,cls(t)) = ev(Y,t)" by (rule value_cls [OF tT Y])
          also have "\<dots> = ?n(?U)" unfolding A(4) by (rule ev_neg)
          also have "\<dots> = ?n(?n(?n(?U)))"
            by (rule regular_open_D(2) [OF regular_none [OF Fn_notion open_UN [OF ev_open]], symmetric])
          also have "\<dots> = value(Y,neg({?s}))" unfolding value_ops(4) [OF Y sC] value_ops(3) [OF Y A2 AC] U ..
          finally show "value(Y,cls(t)) = value(Y,neg({?s}))" .
        qed
        then show ?thesis using nB by simp
      qed
    qed
  qed
  show "B = C"
  proof (rule equalityI [OF B(2)], rule subsetI)
    fix c assume "c \<in> C"
    then obtain t where "t \<in> Tm" "c = cls(t)" unfolding C_def by blast
    then show "c \<in> B" using all [OF level(1)] unfolding Tm_def by blast
  qed
qed

end

end
