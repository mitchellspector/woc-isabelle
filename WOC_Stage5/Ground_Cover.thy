theory Ground_Cover
  imports Ground_Agreement Ground_Rank_Closure
begin

section \<open>An ordered cover in an inner model of the ground\<close>

text \<open>A direct version for X, with no dummy real coordinate. An ordinal
  sequence c in V is given. Only its range must be covered. N contains
  the code of the projection orders because it contains X.\<close>

context ground_segment
begin

lemma ground_projection_map:
  assumes m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)" and a: "Ord(a)" and c: "V(c)"
    and sub: "\<And>j. j\<in>a \<Longrightarrow> c`j \<in> XG"
  shows "\<exists>T h t. N(T) \<and> T \<subseteq> XG \<and> N(h) \<and> Ord(t) \<and> 0\<in>t \<and>
    {f\<in>k\<rightarrow>t. N(f)} = {f\<in>k\<rightarrow>t. V(f)} \<and> (\<forall>j\<in>a. c`j \<in> T) \<and>
    (\<forall>z\<in>T. h`z \<in> k \<rightarrow> t \<and> N(h`z)) \<and>
    (\<forall>x\<in>T. \<forall>y\<in>T. unbounded_in(k,{i\<in>k. h`x`i = h`y`i}) \<longrightarrow> x=y)"
proof -
  interpret M: inner N using m by unfold_locales
  let ?q = "GCode(g,k,a,c)" and ?s = "GPos(k,GCode(g,k,a,c))"
  let ?B = "\<lambda>i. fst(?q`i)" and ?r = "\<lambda>i. snd(?q`i)"
  let ?o = "\<lambda>i. ordertype(?B(i),?r(i))"
  let ?t = "\<Union>i\<in>k. succ(?o(i))"
  let ?T = "{z\<in>XG. \<forall>i\<in>k. GProj(g,i,z) \<in> ?B(i)}"
  let ?h = "\<lambda>z\<in>?T. GFun(g,k,?s,z)"
  have q: "N(?q)" by (rule M.mem_N [OF GCode_X [OF a c] nx])
  have wo: "well_ord(?B(i),?r(i))" if "i\<in>k" for i
    unfolding GCode_def beta [OF that] by (rule GList_wo [OF a])
  have nk: "N(k)" and ng: "N(g)" by (rule M.N_Ord [OF ko], rule M.N_Ord [OF go])
  have s: "N(?s)" by (rule M.GPos_N [OF nk q wo])
  have T: "N(?T)" by (rule M.N_by, intro M.FN_const [OF nx] M.FN_const [OF q]
    M.FN_const [OF nk] M.FN_const [OF ng] closure)
  have h: "N(?h)" by (rule M.N_by, intro M.FN_const [OF T] M.FN_const [OF s]
    M.FN_const [OF nk] M.FN_const [OF ng] closure)
  have t: "Ord(?t)" by (intro Ord_UN Ord_succ Ord_ordertype wo)
  have z: "0\<in>k" by (rule ltD [OF Limit_has_0 [OF kl]])
  have tz: "0\<in>?t" by (rule UN_I [OF z], rule ltD, rule Ord_0_lt, rule Ord_succ,
    rule Ord_ordertype [OF wo [OF z]]) simp
  have eq: "{f\<in>k\<rightarrow>?t. N(f)} = {f\<in>k\<rightarrow>?t. V(f)}"
    by (rule ground_function_agreement [OF m nv nx GCode_X [OF a c] wo])
  have cov: "c`j \<in> ?T" if j: "j\<in>a" for j
  proof (intro CollectI sub j ballI)
    fix i assume i: "i\<in>k"
    show "GProj(g,i,c`j) \<in> ?B(i)" unfolding GCode_def beta [OF i] GList_field
      by (rule RepFun_eqI [of _ _ j]) (simp_all add: j)
  qed
  have b: "?s`i \<in> bij(?B(i),?o(i))" if i: "i\<in>k" for i
    unfolding GPos_def beta [OF i] by (rule ordermap_bij [OF wo [OF i]])
  have val: "h0 = ?s`i`GProj(g,i,z)" if "z\<in>?T" "i\<in>k" "h0=?h`z`i" for h0 z i
    using that by (simp add: GFun_def)
  have mem: "GProj(g,i,z) \<in> ?B(i)" if "z\<in>?T" "i\<in>k" for z i using that by blast
  have ht: "?h`z \<in> k \<rightarrow> ?t \<and> N(?h`z)" if z: "z\<in>?T" for z
  proof
    show "?h`z \<in> k \<rightarrow> ?t" unfolding beta [OF z] GFun_def
    proof (rule lam_type)
      fix i assume i: "i\<in>k"
      have "?s`i`GProj(g,i,z) \<in> ?o(i)" by (rule apply_type [OF bij_is_fun [OF b [OF i]] mem [OF z i]])
      then show "?s`i`GProj(g,i,z) \<in> ?t" using i by blast
    qed
    show "N(?h`z)" by (rule M.N_by, rule M.FN_apply [OF M.FN_const [OF h] M.FN_const [OF M.mem_N [OF z T]]])
  qed
  have sep: "x=y" if x: "x\<in>?T" and y: "y\<in>?T" and e: "unbounded_in(k,{i\<in>k. ?h`x`i = ?h`y`i})" for x y
  proof (rule projection_separates [OF CollectD1 [OF x] CollectD1 [OF y]])
    have step: "GProj(g,i,x)=GProj(g,i,y)" if i: "i\<in>k" and eq: "?h`x`i = ?h`y`i" for i
    proof -
      have "?s`i`GProj(g,i,x) = ?s`i`GProj(g,i,y)" using eq unfolding val [OF x i refl] val [OF y i refl] .
      then show ?thesis by (rule inj_apply_equality [OF bij_is_inj [OF b [OF i]] _ mem [OF x i] mem [OF y i]])
    qed
    show "unbounded_in(k,{i\<in>k. GProj(g,i,x)=GProj(g,i,y)})" using e step unfolding unbounded_in_def by blast
  qed
  show ?thesis by (intro exI [of _ ?T] exI [of _ ?h] exI [of _ ?t] conjI T Collect_subset h t tz eq ballI cov ht impI sep)
qed

text \<open>The two models agree on the functions into the particular height t
  and on subsets of the index set. The same well-founded relation gives
  the ranks in both models. There is no comparison with outer functions.\<close>

lemma ground_subsets:
  assumes m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)"
  shows "{A\<in>Pow(k). N(A)} = {A\<in>Pow(k). V(A)}"
proof -
  interpret M: inner N using m by unfold_locales
  have "N(A)" if a: "A\<subseteq>k" and v: "V(A)" for A
  proof -
    have "A\<subseteq>Vset(deltaG)" using a ground_index_low by blast
    then have "A\<in>XG" using v unfolding X_iff by blast
    then show ?thesis by (rule M.mem_N [OF _ nx])
  qed
  then show ?thesis using nv by blast
qed

lemma ground_invariant:
  assumes m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)"
    and wf: "\<And>U A. V(U) \<Longrightarrow> V(A) \<Longrightarrow> unbounded_in(k,A) \<Longrightarrow> wf(gless(U,k,A))"
    and a: "Ord(a)" and c: "V(c)" and sub: "\<And>j. j\<in>a \<Longrightarrow> c`j \<in> XG"
  shows "\<exists>T b J. N(T) \<and> T \<subseteq> XG \<and> Ord(b) \<and> N(J) \<and> J \<in> inj(T,b \<times> Pow(Pow(k))) \<and> (\<forall>j\<in>a. c`j \<in> T)"
proof -
  interpret M: inner N using m by unfold_locales
  from ground_projection_map [OF m nv nx a c sub] obtain T h t where
    tN: "N(T)" and tx: "T \<subseteq> XG" and h: "N(h)" and t: "Ord(t)" "0\<in>t"
    and eq: "{f\<in>k\<rightarrow>t. N(f)} = {f\<in>k\<rightarrow>t. V(f)}" and cov: "\<forall>j\<in>a. c`j \<in> T"
    and ht: "\<forall>z\<in>T. h`z \<in> k \<rightarrow> t \<and> N(h`z)"
    and sep: "\<forall>x\<in>T. \<forall>y\<in>T. unbounded_in(k,{i\<in>k. h`x`i = h`y`i}) \<longrightarrow> x=y" by blast
  let ?U = "{f\<in>k\<rightarrow>t. V(f)}" and ?P = "{A\<in>Pow(k). V(A)}"
  have pe: "?P = {A\<in>Pow(k). N(A)}" by (rule ground_subsets [OF m nv nx, symmetric])
  have kn: "N(k)" by (rule M.N_Ord [OF ko])
  have pn: "N(?P)" unfolding pe by (rule M.N_by, intro closure M.FN_const [OF kn])
  have un: "N(?U)" unfolding eq [symmetric]
    by (rule M.N_by, rule M.FN_set [of "\<lambda>f e. f\<in>k\<rightarrow>t"],
        intro closure M.FN_const [OF kn] M.FN_const [OF M.N_Ord [OF t(1)]]) blast
  have wfU: "wf(gless(?U,k,A))" if "A\<in>?P" "unbounded_in(k,A)" for A
    by (rule wf [OF nv [OF un] CollectD2 [OF that(1)] that(2)])
  have kp: "k\<in>?P" using nv [OF kn] by blast
  have ub: "unbounded_in(k,k)" unfolding unbounded_in_def using Ord_in_Ord [OF ko] le_refl by blast
  let ?r = "\<lambda>z. grank(?U,k,k,h`z)" and ?e = "\<lambda>z. gsets(?P,?U,k,h`z)"
  let ?J = "\<lambda>z\<in>T. \<langle>?r(z),?e(z)\<rangle>"
  have jn: "N(?J)" by (rule M.ground_key_N [OF pn un kn tN h kp ub wfU])
  let ?b = "\<Union>z\<in>T. succ(?r(z))"
  have o: "Ord(?r(z))" for z unfolding grank_def by (rule Ord_rk [OF wfU [OF kp ub]])
  have bo: "Ord(?b)" by (intro Ord_UN Ord_succ o)
  have hu: "h`x \<in> ?U" if "x\<in>T" for x using that ht nv by blast
  have ji: "?J \<in> inj(T,?b \<times> Pow(Pow(k)))" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?J \<in> T \<rightarrow> ?b \<times> Pow(Pow(k))" by (rule lam_type, rule SigmaI) (unfold gsets_def, auto)
    fix x y assume x: "x\<in>T" and y: "y\<in>T" and "?J`x = ?J`y"
    then have e: "?r(x) = ?r(y)" "?e(x) = ?e(y)" by simp_all
    have "unbounded_in(k,{i\<in>k. h`x`i = h`y`i})"
      by (rule M.ground_rank_separation [OF kl t eq [symmetric] pe wfU hu [OF x] hu [OF y] e])
    with x y sep show "x=y" by blast
  qed
  show ?thesis by (intro exI [of _ T] exI [of _ ?b] exI [of _ ?J] conjI tN tx bo jn ji cov)
qed

text \<open>Only the second components occurring along c need be ordered.
  Their first-occurrence order is of sufficiently low rank to lie in X.\<close>

theorem ground_ordered_cover:
  assumes m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)"
    and wf: "\<And>U A. V(U) \<Longrightarrow> V(A) \<Longrightarrow> unbounded_in(k,A) \<Longrightarrow> wf(gless(U,k,A))"
    and a: "Ord(a)" and c: "V(c)" and sub: "\<And>j. j\<in>a \<Longrightarrow> c`j \<in> XG"
  shows "\<exists>C r. N(C) \<and> C \<subseteq> XG \<and> N(r) \<and> well_ord(C,r) \<and> (\<forall>j\<in>a. c`j \<in> C)"
proof -
  interpret M: inner N using m by unfold_locales
  from ground_invariant [OF m nv nx wf a c sub] obtain T b J where
    tn: "N(T)" and tx: "T \<subseteq> XG" and b: "Ord(b)" and jn: "N(J)" and ji: "J \<in> inj(T,b \<times> Pow(Pow(k)))"
    and cov: "\<forall>j\<in>a. c`j \<in> T" by blast
  let ?l = "\<lambda>i\<in>a. snd(J`(c`i))"
  let ?E = "GList(a,?l)"
  have ve: "V(?E)" by (rule N_by, intro closure FN_const [OF N_Ord [OF a]] FN_const [OF nv [OF jn]] FN_const [OF c])
  have jt: "J`z \<in> b \<times> Pow(Pow(k))" if "z\<in>T" for z by (rule apply_type [OF inj_is_fun [OF ji] that])
  have lt: "?l`i \<in> Pow(Pow(k))" if "i\<in>a" for i
    unfolding beta [OF that] by (rule snd_type [OF jt [OF bspec [OF cov that]]])
  have kv: "k\<in>Vset(deltaG)" by (rule VsetI) (simp add: rank_of_Ord ko kd)
  have v: "Pow(Pow(k))\<in>Vset(deltaG)" by (rule Pow_in_VLimit [OF Pow_in_VLimit [OF kv dl Transset_0] dl Transset_0])
  have en: "N(?E)" by (rule M.mem_N [OF V_low [OF GList_low [OF dl lt v] ve] nx])
  let ?C = "{z\<in>T. snd(J`z) \<in> fst(?E)}"
  let ?r = "rvimage(?C,J,rmult(b,Memrel(b),fst(?E),snd(?E)))"
  have cn: "N(?C)" by (rule M.N_by, intro M.FN_const [OF en] M.FN_const [OF tn] M.FN_const [OF jn] closure)
  have rn: "N(?r)" by (rule M.N_by, intro M.FN_const [OF en] M.FN_const [OF cn] M.FN_const [OF jn]
     M.FN_const [OF M.N_Ord [OF b]] closure)
  have hit: "c`i\<in>?C" if i: "i\<in>a" for i
  proof -
    have "?l`i \<in> fst(?E)" unfolding GList_field using i by blast
    then show ?thesis using bspec [OF cov i] i by simp
  qed
  let ?j = "\<lambda>z\<in>?C. J`z"
  have j: "?j \<in> inj(?C,b \<times> fst(?E))" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?j \<in> ?C \<rightarrow> b \<times> fst(?E)"
    proof (rule lam_type)
      fix z assume z: "z\<in>?C"
      from jt [OF CollectD1 [OF z]] obtain x y where eq: "J`z=\<langle>x,y\<rangle>" "x\<in>b" by blast
      with z show "J`z \<in> b \<times> fst(?E)" by auto
    qed
    fix x y assume x: "x\<in>?C" and y: "y\<in>?C" and e: "?j`x=?j`y"
    show "x=y" by (rule inj_apply_equality [OF ji _ CollectD1 [OF x] CollectD1 [OF y]]) (use e x y in simp)
  qed
  have ee: "rvimage(?C,?j,r) = rvimage(?C,J,r)" for r unfolding rvimage_def by auto
  have wo: "well_ord(?C,?r)" using well_ord_rvimage [OF j well_ord_rmult [OF well_ord_Memrel [OF b] GList_wo [OF a]]]
    unfolding ee .
  have cx: "?C \<subseteq> XG" using tx by blast
  show ?thesis by (intro exI [of _ ?C] exI [of _ ?r] conjI cn cx rn wo ballI hit)
qed

end
end
