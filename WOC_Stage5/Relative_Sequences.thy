theory Relative_Sequences
  imports Stage5_Start
begin

section \<open>Injections and first occurrences inside an inner model\<close>

text \<open>The ambient Hartogs number merely bounds the search for domains.
  This does not assume agreement on Hartogs numbers.  The catalogue is
  taken before well-ordered choice is applied to the family in question.\<close>

context ground
begin

lemma relative_sequences:
  assumes z: "V(Z)"
  shows "V({h\<in>svc_sequences(Z). V(h)})"
proof -
  let ?d = "jump_cardinal(Z)"
  have d: "V(?d)" by (rule N_Ord [OF Ord_jump_cardinal])
  have eq: "h \<in> inj(i,Z) \<longleftrightarrow> h \<in> i \<rightarrow> Z \<and> (\<forall>u\<in>i. \<forall>v\<in>i. h`u = h`v \<longrightarrow> u = v)"
    for h i unfolding inj_def by blast
  show ?thesis
  proof (rule N_by, rule FN_set [of "\<lambda>h e. \<exists>i\<in>?d. h \<in> inj(i,Z)"])
    show "SEP(V,\<lambda>t. \<exists>i\<in>?d. fst(t) \<in> inj(i,Z))"
      unfolding eq by (intro closure FN_const [OF d] FN_const [OF z])
    show "h \<in> {h\<in>svc_sequences(Z). V(h)} \<longleftrightarrow> V(h) \<and> (\<exists>i\<in>?d. h \<in> inj(i,Z))"
      for h unfolding svc_sequences_def by blast
  qed
qed

lemma relative_catalogue:
  assumes svc: "SVC_in(V,X)" and x: "V(X)" and b: "V(B)"
  shows "\<exists>e F. Ord(e) \<and> V(F) \<and> F \<in> surj(e \<times> X,{h\<in>svc_sequences(X \<times> B). V(h)})"
proof -
  let ?Z = "X \<times> B"
  have z: "V(?Z)" by (rule N_by, intro closure FN_const [OF x] FN_const [OF b])
  have "0 \<in> inj(0,?Z)" by (simp add: inj_def)
  then have "0 \<in> svc_sequences(?Z)" unfolding svc_sequences_iff by blast
  then have "{h\<in>svc_sequences(?Z). V(h)} \<noteq> 0" using N_0 by blast
  with svc relative_sequences [OF z] show ?thesis unfolding SVC_in_def by blast
qed

text \<open>Adapt the first-occurrence argument of image_of_ordinal_well_orderable
  to retain the ordering in V. Only the evaluations of g below t matter.\<close>

lemma relative_first_order:
  assumes t: "Ord(t)" and g: "V(g)"
  shows "V({g`i. i\<in>t})" "\<exists>r. V(r) \<and> well_ord({g`i. i\<in>t},r)"
proof -
  let ?W = "{g`i. i\<in>t}"
  let ?least = "\<lambda>w\<in>?W. \<mu> i. i \<in> t \<and> g`i = w"
  have vt: "V(t)" by (rule N_Ord [OF t])
  show vw: "V(?W)" by (rule N_by, intro closure FN_const [OF vt] FN_const [OF g])
  have vl: "V(?least)" by (rule N_by, intro closure FN_const [OF vw] FN_const [OF vt] FN_const [OF g])
  have least: "?least`w \<in> t \<and> g`(?least`w) = w" if w: "w \<in> ?W" for w
  proof -
    from w obtain i where i: "i \<in> t \<and> g`i = w" by blast
    then have "Ord(i)" using Ord_in_Ord [OF t] by blast
    with i have "(\<mu> i. i \<in> t \<and> g`i = w) \<in> t \<and> g`(\<mu> i. i \<in> t \<and> g`i = w) = w"
      by (rule LeastI [where P = "\<lambda>i. i \<in> t \<and> g`i = w"])
    then show ?thesis using w by simp
  qed
  have l: "?least \<in> inj(?W,t)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?least \<in> ?W \<rightarrow> t" using least by (intro lam_type) simp
    fix w x assume w: "w \<in> ?W" and x: "x \<in> ?W" and e: "?least`w = ?least`x"
    from least [OF w] have "g`(?least`w) = w" ..
    then have "g`(?least`x) = w" unfolding e .
    moreover from least [OF x] have "g`(?least`x) = x" ..
    ultimately show "w = x" by (rule trans [OF sym])
  qed
  have vr: "V(rvimage(?W,?least,Memrel(t)))"
    by (rule N_by, rule FN_rvimage [OF FN_const [OF vw] FN_const [OF vl]], intro closure FN_const [OF vt])
  show "\<exists>r. V(r) \<and> well_ord(?W,r)"
    using vr well_ord_rvimage [OF l well_ord_Memrel [OF t]] by blast
qed

lemma relative_hits_list:
  assumes w: "WOC_in(V)" and a: "V(A)" and r: "V(r)" and wo: "well_ord(A,r)"
    and ne: "\<And>S. S \<in> A \<Longrightarrow> S \<noteq> 0"
    and sub: "\<And>S. S \<in> A \<Longrightarrow> S \<subseteq> Z"
  shows "\<exists>h\<in>{h\<in>svc_sequences(Z). V(h)}. \<exists>i. Ord(i) \<and> h \<in> inj(i,Z) \<and>
    (\<forall>S\<in>A. \<exists>j\<in>i. h`j \<in> S)"
proof -
  let ?t = "ordertype(A,r)"
  let ?m = "ordermap(A,r)"
  let ?E = "converse(?m)"
  have t: "Ord(?t)" by (rule Ord_ordertype [OF wo])
  have m: "?m \<in> bij(A,?t)" by (rule ordermap_bij [OF wo])
  have e: "?E \<in> ?t \<rightarrow> A" by (rule bij_is_fun [OF bij_converse_bij [OF m]])
  have ve: "V(?E)"
    by (rule N_by, rule FN_converse, rule FN_ordermap [OF FN_const [OF a] FN_const [OF r] wo])
  have "\<forall>i\<in>?t. ?E`i \<noteq> 0" by (intro ballI ne apply_type [OF e])
  with w t ve obtain g where vg: "V(g)" and g: "\<forall>i\<in>?t. g`i \<in> ?E`i"
    unfolding WOC_in_def by blast
  let ?W = "{g`i. i\<in>?t}"
  have vw: "V(?W)" by (rule relative_first_order(1) [OF t vg])
  from relative_first_order(2) [OF t vg] obtain s where vs: "V(s)" and ws: "well_ord(?W,s)" by blast
  have subw: "?W \<subseteq> Z" using sub apply_type [OF e] g by blast
  let ?i = "ordertype(?W,s)"
  let ?h = "converse(ordermap(?W,s))"
  have i: "Ord(?i)" by (rule Ord_ordertype [OF ws])
  have vh: "V(?h)"
    by (rule N_by, rule FN_converse, rule FN_ordermap [OF FN_const [OF vw] FN_const [OF vs] ws])
  have b: "?h \<in> bij(?i,?W)" by (rule bij_converse_bij [OF ordermap_bij [OF ws]])
  have h: "?h \<in> inj(?i,Z)" by (rule inj_weaken_type [OF bij_is_inj [OF b] subw])
  have hs: "?h \<in> svc_sequences(Z)" unfolding svc_sequences_iff using i h by blast
  have hu: "?h \<in> {h\<in>svc_sequences(Z). V(h)}" using hs vh by blast
  have hit: "\<exists>j\<in>?i. ?h`j \<in> S" if S: "S \<in> A" for S
  proof -
    have k: "?m`S \<in> ?t" using bij_is_fun [OF m] S by (rule apply_type)
    have eq: "?E`(?m`S) = S" using m S by (rule left_inverse_bij)
    have gs: "g`(?m`S) \<in> S" using bspec [OF g k] unfolding eq .
    have "g`(?m`S) \<in> ?W" using k by blast
    then obtain j where j: "j \<in> ?i" "?h`j = g`(?m`S)" using bij_is_surj [OF b] unfolding surj_def by blast
    show ?thesis by (rule bexI [OF _ j(1)], simp only: j(2) gs)
  qed
  show ?thesis by (intro bexI [OF _ hu] exI [of _ ?i] conjI i h ballI hit)
qed

lemma relative_hits:
  assumes w: "WOC_in(V)" and a: "V(A)" and r: "V(r)" and wo: "well_ord(A,r)"
    and ne: "\<And>S. S \<in> A \<Longrightarrow> S \<noteq> 0"
    and sub: "\<And>S. S \<in> A \<Longrightarrow> S \<subseteq> Z"
  shows "\<exists>h\<in>{h\<in>svc_sequences(Z). V(h)}. \<forall>S\<in>A. \<exists>j. Ord(j) \<and> h`j \<in> S"
proof -
  from relative_hits_list [OF w a r wo ne sub] obtain h i where
    h: "h \<in> {h\<in>svc_sequences(Z). V(h)}" and i: "Ord(i)" and hit: "\<forall>S\<in>A. \<exists>j\<in>i. h`j \<in> S" by blast
  show ?thesis
  proof (intro bexI [OF _ h] ballI)
    fix S assume S: "S \<in> A"
    from bspec [OF hit S] obtain j where j: "j \<in> i" "h`j \<in> S" by blast
    show "\<exists>j. Ord(j) \<and> h`j \<in> S" using Ord_in_Ord [OF i j(1)] j(2) by blast
  qed
qed

end
end
