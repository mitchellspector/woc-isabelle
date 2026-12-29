theory Ground_Projections
  imports Stage5_Start
begin

section \<open>Coding the ordered projections of an ordinal sequence\<close>

text \<open>Here we cover subsets of the rank segment directly. The index of
  first occurrence comes from the given ordinal sequence. The relation
  is strict and restricted to the square of its field.\<close>

definition GList :: "[i,i] \<Rightarrow> i"
  where "GList(a,h) \<equiv> \<langle>{h`i. i\<in>a},
    rvimage({h`i. i\<in>a}, \<lambda>z\<in>{h`i. i\<in>a}. \<mu> i. i\<in>a \<and> h`i=z, Memrel(a))\<rangle>"

lemma GList_field: "fst(GList(a,h)) = {h`i. i\<in>a}" unfolding GList_def by simp

lemma GList_wo:
  assumes a: "Ord(a)"
  shows "well_ord(fst(GList(a,h)),snd(GList(a,h)))"
proof -
  let ?W = "{h`i. i\<in>a}" and ?l = "\<lambda>z\<in>{h`i. i\<in>a}. \<mu> i. i\<in>a \<and> h`i=z"
  have least: "?l`z \<in> a \<and> h`(?l`z) = z" if z: "z \<in> ?W" for z
  proof -
    from z obtain i where i: "i \<in> a \<and> h`i=z" by blast
    then have "Ord(i)" using Ord_in_Ord [OF a] by blast
    with i have "(\<mu> i. i\<in>a \<and> h`i=z) \<in> a \<and> h`(\<mu> i. i\<in>a \<and> h`i=z) = z"
      by (rule LeastI [where P = "\<lambda>i. i\<in>a \<and> h`i=z"])
    then show ?thesis using z by simp
  qed
  have "?l \<in> inj(?W,a)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?l \<in> ?W \<rightarrow> a" using least by (intro lam_type) simp
    fix z y assume z: "z \<in> ?W" and y: "y \<in> ?W" and e: "?l`z = ?l`y"
    from least [OF z] least [OF y] show "z = y" unfolding e by simp
  qed
  then show ?thesis unfolding GList_def fst_conv snd_conv using well_ord_Memrel [OF a] by (rule well_ord_rvimage)
qed

lemma GList_low:
  assumes l: "Limit(d)" and s: "\<And>i. i\<in>a \<Longrightarrow> h`i \<in> B" and b: "B \<in> Vset(d)"
  shows "GList(a,h) \<in> Vset(d)"
proof -
  have sub: "Y \<in> Vset(d)" if "Y \<subseteq> Z" "Z \<in> Vset(d)" for Y Z
    using that Pow_in_VLimit [OF that(2) l Transset_0] Transset_Vset [of d] unfolding Transset_def by blast
  let ?W = "{h`i. i\<in>a}"
  have w: "?W \<in> Vset(d)" by (rule sub [OF _ b]) (use s in blast)
  have p: "?W \<times> ?W \<in> Vset(d)" by (rule prod_in_VLimit [OF w w l Transset_0])
  show ?thesis unfolding GList_def
    by (rule Pair_in_VLimit [OF w sub [OF rvimage_type p] l])
qed

definition GProj :: "[i,i,i] \<Rightarrow> i"
  where "GProj(g,i,z) \<equiv> {x\<in>z. rank(x) < g ++ i}"

definition GCode :: "[i,i,i,i] \<Rightarrow> i"
  where "GCode(g,k,a,h) \<equiv> \<lambda>i\<in>k. GList(a,\<lambda>j\<in>a. GProj(g,i,h`j))"

definition GPos :: "[i,i] \<Rightarrow> i"
  where "GPos(k,q) \<equiv> \<lambda>i\<in>k. ordermap(fst(q`i),snd(q`i))"

definition GFun :: "[i,i,i,i] \<Rightarrow> i"
  where "GFun(g,k,s,z) \<equiv> \<lambda>i\<in>k. s`i`GProj(g,i,z)"

context inner
begin

lemma FN_GList [closure]:
  assumes a: "FN(N,A)" and h: "FN(N,H)"
  shows "FN(N,\<lambda>e. GList(A(e),H(e)))"
  unfolding GList_def by (intro closure FN_app1 [OF a] FN_app1 [OF h])

lemma FN_GProj [closure]:
  assumes g: "FN(N,G)" and i: "FN(N,I)" and z: "FN(N,Z)"
  shows "FN(N,\<lambda>e. GProj(G(e),I(e),Z(e)))"
  unfolding GProj_def by (intro closure FN_app1 [OF g] FN_app1 [OF i] FN_app1 [OF z])

lemma FN_GFun [closure]:
  assumes g: "FN(N,G)" and k: "FN(N,KK)" and s: "FN(N,SS)" and z: "FN(N,Z)"
  shows "FN(N,\<lambda>e. GFun(G(e),KK(e),SS(e),Z(e)))"
  unfolding GFun_def by (intro closure FN_app1 [OF g] FN_app1 [OF k] FN_app1 [OF s] FN_app1 [OF z])

lemma GPos_N:
  assumes k: "N(k)" and q: "N(q)" and w: "\<And>i. i\<in>k \<Longrightarrow> well_ord(fst(q`i),snd(q`i))"
  shows "N(GPos(k,q))"
proof -
  let ?A = "\<lambda>i. if i\<in>k then fst(q`i) else 0" and ?R = "\<lambda>i. if i\<in>k then snd(q`i) else 0"
  have f: "FN(N,?A)" "FN(N,?R)" by (intro closure FN_const [OF k] FN_const [OF q])+
  have "well_ord(?A(i),?R(i))" for i using w by (cases "i\<in>k") (simp_all add: well_ord_0)
  then have o: "FN(N, \<lambda>i. ordermap(?A(i),?R(i)))" by (intro FN_ordermap f)
  have "GPos(k,q) = (\<lambda>i\<in>k. ordermap(?A(i),?R(i)))" unfolding GPos_def by (rule lam_cong [OF refl]) simp
  moreover have "N(\<lambda>i\<in>k. ordermap(?A(i),?R(i)))"
    by (rule N_by, rule FN_Lambda [OF FN_const [OF k] FN_app1 [OF o FN_fst_0]])
  ultimately show ?thesis by simp
qed

end

locale ground_segment = ground V for V :: "i\<Rightarrow>o" +
  fixes k g :: i
  assumes kl: "Limit(k)" and kg: "k \<le> g"
begin

abbreviation deltaG :: i where "deltaG \<equiv> g ++ k"
abbreviation XG :: i where "XG \<equiv> Seg(V,succ(deltaG))"

lemma ko: "Ord(k)" by (rule Limit_is_Ord [OF kl])
lemma go: "Ord(g)" by (rule le_Ord2 [OF kg])
lemma dl: "Limit(deltaG)" by (rule oadd_LimitI [OF go kl])
lemma kd: "k < deltaG" by (rule lt_trans1 [OF kg oadd_lt_self [OF go Limit_has_0 [OF kl]]])
lemma V_X: "V(XG)" by (rule N_Seg) (simp add: ko go)
lemma X_iff: "z \<in> XG \<longleftrightarrow> V(z) \<and> z \<subseteq> Vset(deltaG)" unfolding Seg_def Vset_succ by blast
lemma V_low: "z \<in> Vset(deltaG) \<Longrightarrow> V(z) \<Longrightarrow> z \<in> XG"
  unfolding X_iff using Transset_Vset [of deltaG] unfolding Transset_def by blast

lemma GCode_X:
  assumes a: "Ord(a)" and h: "V(h)"
  shows "GCode(g,k,a,h) \<in> XG"
proof -
  have v: "V(GCode(g,k,a,h))" unfolding GCode_def
    by (rule N_by, intro closure FN_const [OF N_Ord [OF ko]] FN_const [OF N_Ord [OF go]]
        FN_const [OF N_Ord [OF a]] FN_const [OF h])
  have low: "\<langle>i,GList(a,\<lambda>j\<in>a. GProj(g,i,h`j))\<rangle> \<in> Vset(deltaG)" if i: "i \<in> k" for i
  proof -
    have ik: "i < k" using i ko by (rule ltI)
    have iv: "i \<in> Vset(deltaG)" by (rule VsetI) (simp add: rank_of_Ord lt_Ord [OF ik] lt_trans [OF ik kd])
    have step: "g ++ i < deltaG" by (rule oadd_lt_mono2 [OF ik])
    have lev: "Vset(g ++ i) \<in> Vset(deltaG)" by (rule VsetI) (simp add: rank_Vset lt_Ord [OF step] step)
    have pow: "Pow(Vset(g ++ i)) \<in> Vset(deltaG)" by (rule Pow_in_VLimit [OF lev dl Transset_0])
    show ?thesis by (rule Pair_in_VLimit [OF iv GList_low [OF dl _ pow] dl]) (auto simp: GProj_def intro: VsetI)
  qed
  show ?thesis unfolding X_iff GCode_def using v [unfolded GCode_def] low by (auto elim: lamE)
qed

lemma projection_separates:
  assumes x: "x\<in>XG" and y: "y\<in>XG" and eq: "unbounded_in(k,{i\<in>k. GProj(g,i,x)=GProj(g,i,y)})"
  shows "x=y"
proof -
  have sub: "x \<subseteq> Vset(deltaG)" "y \<subseteq> Vset(deltaG)" using x y unfolding X_iff by blast+
  have seen: "\<exists>j\<in>k. rank(z) < g ++ j" if zz: "z\<in>Vset(deltaG)" for z
  proof -
    obtain b where b: "b < deltaG" "z\<in>Vset(b)" by (rule Limit_VfromE [OF zz dl]) blast
    have zb: "rank(z) < b" by (rule VsetD [OF lt_Ord [OF b(1)] b(2)])
    from lt_oadd_disj [OF b(1)] show ?thesis
    proof
      assume "b < g"
      then have "rank(z) < g ++ 0" using lt_trans [OF zb] go by simp
      then show ?thesis using ltD [OF Limit_has_0 [OF kl]] by blast
    next
      assume "\<exists>j\<in>k. b = g ++ j" then show ?thesis using zb by blast
    qed
  qed
  show "x=y"
  proof (rule equality_iffI)
    fix z
    show "z\<in>x \<longleftrightarrow> z\<in>y"
    proof (cases "z\<in>Vset(deltaG)")
      case True
      from seen [OF True] obtain j where j: "j\<in>k" "rank(z) < g ++ j" by blast
      from eq j(1) obtain i where i: "GProj(g,i,x)=GProj(g,i,y)" "j \<le> i" unfolding unbounded_in_def by blast
      have "rank(z) < g ++ i" by (rule lt_trans2 [OF j(2) oadd_le_mono [OF le_refl [OF go] i(2)]])
      moreover have "z \<in> GProj(g,i,x) \<longleftrightarrow> z \<in> GProj(g,i,y)" unfolding i(1) ..
      ultimately show ?thesis unfolding GProj_def by simp
    next
      case False then show ?thesis using sub by blast
    qed
  qed
qed

end
end
