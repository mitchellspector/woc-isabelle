theory Ground_Omega
  imports Stage5_Start
begin

section \<open>The first uncountable ordinal of the ground model\<close>

text \<open>The test for countability looks for an actual injection belonging
  to the ground. An ambient upper bound makes the least ordinal exist,
  even when the outer universe has new countable sequences.\<close>

definition omega1_in :: "(i \<Rightarrow> o) \<Rightarrow> i"
  where "omega1_in(V) \<equiv> \<mu> a. \<not> (\<exists>g. V(g) \<and> g \<in> inj(a,nat))"

lemma csucc_nat_inj_iff:
  assumes a: "Ord(a)"
  shows "a < csucc(nat) \<longleftrightarrow> (\<exists>g. g \<in> inj(a,nat))"
proof -
  have "a < csucc(nat) \<longleftrightarrow> |a| \<le> nat" by (rule lt_csucc_iff [OF a Card_nat])
  also have "\<dots> \<longleftrightarrow> a \<lesssim> nat"
  proof
    assume "|a| \<le> nat"
    then have "|a| \<lesssim> nat" by (rule le_imp_lepoll)
    moreover have "a \<lesssim> |a|" using Ord_cardinal_eqpoll [OF a] by (blast intro: eqpoll_sym eqpoll_imp_lepoll)
    ultimately show "a \<lesssim> nat" by (blast intro: lepoll_trans)
  next
    assume "a \<lesssim> nat"
    then show "|a| \<le> nat" by (rule lepoll_cardinal_le [OF _ Ord_nat])
  qed
  also have "\<dots> \<longleftrightarrow> (\<exists>g. g \<in> inj(a,nat))" unfolding lepoll_def ..
  finally show ?thesis .
qed

lemma csucc_nat_no_inj: "\<not> (\<exists>g. V(g) \<and> g \<in> inj(csucc(nat),nat))"
  using csucc_nat_inj_iff [OF Card_is_Ord [OF Card_csucc [OF Ord_nat]]] by blast

lemma omega1_universe: "omega1_in(\<lambda>x. True) = csucc(nat)"
  unfolding omega1_in_def
proof (rule Least_equality [where P="\<lambda>a. \<not> (\<exists>g. True \<and> g \<in> inj(a,nat))", OF csucc_nat_no_inj Card_is_Ord [OF Card_csucc [OF Ord_nat]]])
  fix a assume a: "a < csucc(nat)"
  show "\<not> \<not> (\<exists>g. True \<and> g \<in> inj(a,nat))" using csucc_nat_inj_iff [OF lt_Ord [OF a]] a by blast
qed

context ground
begin

lemma omega1_Ord: "Ord(omega1_in(V))" unfolding omega1_in_def by (rule Ord_Least)

lemma omega1_no_inj: "\<not> (\<exists>g. V(g) \<and> g \<in> inj(omega1_in(V),nat))"
  unfolding omega1_in_def
  by (rule LeastI [where P="\<lambda>a. \<not> (\<exists>g. V(g) \<and> g \<in> inj(a,nat))", OF csucc_nat_no_inj Card_is_Ord [OF Card_csucc [OF Ord_nat]]])

lemma omega1_inj_iff:
  assumes a: "Ord(a)"
  shows "a \<in> omega1_in(V) \<longleftrightarrow> (\<exists>g. V(g) \<and> g \<in> inj(a,nat))"
proof
  assume h: "a \<in> omega1_in(V)"
  show "\<exists>g. V(g) \<and> g \<in> inj(a,nat)"
  proof (rule ccontr)
    assume "\<not> (\<exists>g. V(g) \<and> g \<in> inj(a,nat))"
    then have "omega1_in(V) \<le> a" unfolding omega1_in_def by (rule Least_le [OF _ a])
    then show False using ltI [OF h omega1_Ord] by (blast dest: le_imp_not_lt)
  qed
next
  assume "\<exists>g. V(g) \<and> g \<in> inj(a,nat)"
  then obtain g where vg: "V(g)" and g: "g \<in> inj(a,nat)" by blast
  show "a \<in> omega1_in(V)"
  proof (rule ccontr)
    assume "a \<notin> omega1_in(V)"
    then have "\<not> a < omega1_in(V)" by (blast dest: ltD)
    then have "omega1_in(V) \<le> a" by (rule not_lt_imp_le [OF _ a omega1_Ord])
    then have "restrict(g,omega1_in(V)) \<in> inj(omega1_in(V),nat)"
      by (rule restrict_inj [OF g le_imp_subset])
    moreover have "V(restrict(g,omega1_in(V)))"
      by (rule N_by, intro closure FN_const [OF vg] FN_const [OF N_Ord [OF omega1_Ord]])
    ultimately show False using omega1_no_inj by blast
  qed
qed

lemma omega1_nat_mem: "nat \<in> omega1_in(V)"
proof -
  have "V(id(nat))" unfolding id_def by (rule N_by, intro closure)
  then show ?thesis using omega1_inj_iff [OF Ord_nat] id_inj [of nat] by blast
qed

lemma omega1_nat: "nat \<le> omega1_in(V)"
  by (rule leI [OF ltI [OF omega1_nat_mem omega1_Ord]])

lemma omega1_Limit: "Limit(omega1_in(V))"
proof (rule increasing_LimitI)
  show "0 < omega1_in(V)" by (rule lt_trans2 [OF Limit_has_0 [OF Limit_nat] omega1_nat])
  show "\<forall>a\<in>omega1_in(V). \<exists>b\<in>omega1_in(V). a < b"
  proof
    fix a assume h: "a \<in> omega1_in(V)"
    have a: "Ord(a)" by (rule Ord_in_Ord [OF omega1_Ord h])
    from h omega1_inj_iff [OF a] obtain g where vg: "V(g)" and g: "g \<in> inj(a,nat)" by blast
    let ?f = "\<lambda>x\<in>succ(a). if x = a then 0 else succ(g`x)"
    have vf: "V(?f)" by (rule N_by, intro closure FN_const [OF vg] FN_const [OF N_Ord [OF a]])
    have f: "?f \<in> inj(succ(a),nat)" unfolding inj_def
    proof (intro CollectI ballI impI)
      show "?f \<in> succ(a) \<rightarrow> nat" by (intro lam_type) (auto intro: apply_type [OF inj_is_fun [OF g]])
      fix x y assume x: "x \<in> succ(a)" and y: "y \<in> succ(a)" and eq: "?f`x = ?f`y"
      show "x = y" using x y eq by (cases "x=a"; cases "y=a") (auto intro: inj_apply_equality [OF g])
    qed
    have "succ(a) \<in> omega1_in(V)" using f vf omega1_inj_iff [OF Ord_succ [OF a]] by blast
    then show "\<exists>b\<in>omega1_in(V). a < b" using le_refl [OF a] by blast
  qed
qed

text \<open>Make the sets of possible injections into a single ground-model
  family.  Only at this point do we appeal to well-ordered choice.\<close>

lemma omega1_choice:
  assumes w: "WOC_in(V)" and vf: "V(f)" and f: "f \<in> nat \<rightarrow> omega1_in(V)"
  shows "\<exists>e. V(e) \<and> (\<forall>n\<in>nat. e`n \<in> inj(f`n,nat))"
proof -
  let ?A = "\<lambda>n\<in>nat. {g\<in>inj(f`n,nat). V(g)}"
  have inj: "g \<in> inj(a,nat) \<longleftrightarrow> g \<in> a \<rightarrow> nat \<and>
    (\<forall>x\<in>a. \<forall>y\<in>a. g`x = g`y \<longrightarrow> x = y)" for g a unfolding inj_def by blast
  have va: "V(?A)"
  proof (rule N_by, rule FN_Lambda [OF FN_nat], rule FN_set [of "\<lambda>g d. g \<in> inj(f`fst(d),nat)"])
    show "SEP(V,\<lambda>d. fst(d) \<in> inj(f`fst(snd(d)),nat))"
      unfolding inj by (intro closure FN_const [OF vf])
    show "x \<in> {g\<in>inj(f`fst(d),nat). V(g)} \<longleftrightarrow> V(x) \<and> x \<in> inj(f`fst(d),nat)" for x d by blast
  qed
  have ne: "\<forall>n\<in>nat. ?A`n \<noteq> 0"
  proof
    fix n assume n: "n \<in> nat"
    have a: "f`n \<in> omega1_in(V)" by (rule apply_type [OF f n])
    have o: "Ord(f`n)" by (rule Ord_in_Ord [OF omega1_Ord a])
    show "?A`n \<noteq> 0" unfolding beta [OF n] using omega1_inj_iff [OF o] a by blast
  qed
  from w Ord_nat va ne obtain e where ve: "V(e)" and e: "\<forall>n\<in>nat. e`n \<in> ?A`n" unfolding WOC_in_def by blast
  have "e`n \<in> inj(f`n,nat)" if "n \<in> nat" for n using bspec [OF e that] that by simp
  with ve show ?thesis by blast
qed

text \<open>Adapt the union argument of Opus's bounded_in_omega1. The index
  of first occurrence and both injections must belong to the ground.\<close>

lemma omega1_bounded:
  assumes w: "WOC_in(V)" and vf: "V(f)" and f: "f \<in> nat \<rightarrow> omega1_in(V)"
  shows "\<exists>k\<in>omega1_in(V). \<forall>n\<in>nat. f`n \<le> k"
proof -
  have fo: "Ord(f`n)" if "n \<in> nat" for n by (rule Ord_in_Ord [OF omega1_Ord apply_type [OF f that]])
  from omega1_choice [OF w vf f] obtain e where ve: "V(e)" and e: "\<forall>n\<in>nat. e`n \<in> inj(f`n,nat)" by blast
  let ?k = "\<Union>n\<in>\<omega>. f`n"
  have ko: "Ord(?k)" using fo by (rule Ord_UN)
  have up: "\<forall>n\<in>\<omega>. f`n \<le> ?k"
  proof
    fix n assume n: "n \<in> \<omega>"
    show "f`n \<le> ?k" using n ko fo by (intro subset_imp_le) blast+
  qed
  txt \<open>An injection of the union into \<open>\<omega> \<times> \<omega>\<close>\<close>
  let ?N = "\<lambda>a. \<mu> n. n \<in> \<omega> \<and> a \<in> f`n"
  have N: "?N(a) \<in> \<omega> \<and> a \<in> f`?N(a)" if "a \<in> ?k" for a
  proof -
    from that obtain n where n: "n \<in> \<omega> \<and> a \<in> f`n" by blast
    then have "Ord(n)" by (blast intro: nat_into_Ord)
    with n show ?thesis by (rule LeastI [where P = "\<lambda>n. n \<in> \<omega> \<and> a \<in> f`n"])
  qed
  let ?h = "\<lambda>a\<in>?k. \<langle>?N(a), (e`?N(a))`a\<rangle>"
  have eN: "e`?N(a) \<in> inj(f`?N(a), \<omega>)" if "a \<in> ?k" for a using e N [OF that] by blast
  have h: "?h \<in> inj(?k, \<omega> \<times> \<omega>)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> ?k \<rightarrow> \<omega> \<times> \<omega>"
    proof (rule lam_type)
      fix a assume a: "a \<in> ?k"
      show "\<langle>?N(a), (e`?N(a))`a\<rangle> \<in> \<omega> \<times> \<omega>"
        using N [OF a] apply_type [OF inj_is_fun [OF eN [OF a]]] by blast
    qed
    fix a c assume a: "a \<in> ?k" and c: "c \<in> ?k" and same: "?h`a = ?h`c"
    then have NN: "?N(a) = ?N(c)" and vv: "(e`?N(a))`a = (e`?N(c))`c" by simp_all
    have "(e`?N(c))`a = (e`?N(c))`c" using vv unfolding NN .
    moreover have "a \<in> f`?N(c)" using N [OF a] unfolding NN by blast
    moreover have "c \<in> f`?N(c)" using N [OF c] by blast
    ultimately show "a = c" using eN [OF c] by (blast intro: inj_apply_equality)
  qed
  have vk: "V(?k)" by (rule N_Ord [OF ko])
  have vh: "V(?h)" by (rule N_by, intro closure FN_const [OF vf] FN_const [OF ve] FN_const [OF vk])
  let ?j = "\<lambda>a\<in>?k. nat_pairing`(?h`a)"
  have vj: "V(?j)" by (rule N_by, intro closure FN_const [OF nat_pairing_K] FN_const [OF vh] FN_const [OF vk])
  have j: "?j \<in> inj(?k,nat)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?j \<in> ?k \<rightarrow> nat"
      by (intro lam_type apply_type [OF inj_is_fun [OF nat_pairing_inj]] apply_type [OF inj_is_fun [OF h]])
    fix a c assume a: "a \<in> ?k" and c: "c \<in> ?k" and eq: "?j`a = ?j`c"
    have "nat_pairing`(?h`a) = nat_pairing`(?h`c)" using eq unfolding beta [OF a] beta [OF c] .
    then have "?h`a = ?h`c" using apply_type [OF inj_is_fun [OF h] a] apply_type [OF inj_is_fun [OF h] c]
      by (rule inj_apply_equality [OF nat_pairing_inj])
    then show "a = c" using a c by (rule inj_apply_equality [OF h])
  qed
  have "?k \<in> omega1_in(V)" using omega1_inj_iff [OF ko] vj j by blast
  with up show ?thesis by blast
qed

end

end
