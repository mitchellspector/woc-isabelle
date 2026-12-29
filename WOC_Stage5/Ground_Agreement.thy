theory Ground_Agreement
  imports Ground_Projections
begin

section \<open>The endpoint tags of Lemma 6.1 in a common ground\<close>

context ground_segment
begin

text \<open>As in fld_V of Lemma_6_1, membership of q in the rank segment
  bounds every element of its fields. No assumption that q is a function
  is needed for this bound.\<close>

lemma ground_field_low: assumes uX: "u \<in> XG" and v: "v \<in> fst(u`i)" shows "v \<in> Vset(deltaG)"
proof -
  have t: "y \<in> Vset(deltaG)" if "y \<in> x" "x \<in> Vset(deltaG)" for x y
    using Transset_Vset [of deltaG] that unfolding Transset_def by blast
  have uV: "u \<subseteq> Vset(deltaG)" using uX unfolding X_iff by blast
  from pair_or_not [of "u`i"] show ?thesis
  proof (elim disjE exE conjE)
    fix a b assume ab: "u`i = \<langle>a,b\<rangle>"
    then have va: "v \<in> a" using v by simp
    have "{a,b} \<in> u`i" unfolding ab Pair_def by simp
    then obtain y where y: "\<langle>i,y\<rangle> \<in> u" "{a,b} \<in> y" unfolding apply_def by blast
    have "{i,y} \<in> \<langle>i,y\<rangle>" unfolding Pair_def by simp
    then have "{i,y} \<in> Vset(deltaG)" using subsetD [OF uV y(1)] by (rule t)
    then have "y \<in> Vset(deltaG)" by (rule t [rotated]) simp
    with y(2) have "{a,b} \<in> Vset(deltaG)" by (rule t)
    then have "a \<in> Vset(deltaG)" by (rule t [rotated]) simp
    with va show ?thesis by (rule t)
  next
    assume "fst(u`i) = 0" with v show ?thesis by simp
  qed
qed

lemma ground_index_low:
  assumes i: "i \<in> k"
  shows "i \<in> Vset(deltaG)"
proof -
  have ik: "i < k" using i ko by (rule ltI)
  show ?thesis by (rule VsetI) (simp add: rank_of_Ord lt_Ord [OF ik] lt_trans [OF ik kd])
qed

text \<open>Inside N use the least index whose order type is at least a.
  The tag 0 gives the unique element at position a, and the tag 1
  represents the endpoint. Thus even a family of empty orders gives a
  code for 0. Closure at a limit level suffices for the rank estimates.\<close>

lemma ground_endpoint_injection:
  assumes m: "inner_model(N)" and nx: "N(XG)" and q: "q \<in> XG"
    and w: "\<And>i. i \<in> k \<Longrightarrow> well_ord(fst(q`i),snd(q`i))"
  shows "\<exists>e. N(e) \<and> e \<in> inj(\<Union>i\<in>k. succ(ordertype(fst(q`i),snd(q`i))),Vset(deltaG))"
proof -
  interpret M: inner N using m by unfold_locales
  let ?s = "GPos(k,q)"
  let ?l = "\<lambda>i. ?s`i``fst(q`i)"
  let ?t = "\<Union>i\<in>k. succ(?l(i))"
  have l: "?l(i) = ordertype(fst(q`i),snd(q`i))" if "i \<in> k" for i
    using that unfolding GPos_def ordertype_def by simp
  have t: "(\<Union>i\<in>k. succ(ordertype(fst(q`i),snd(q`i)))) = ?t"
    by (rule UN_cong [OF refl]) (simp add: l)
  have b: "?s`i \<in> bij(fst(q`i),?l(i))" if i: "i \<in> k" for i
    unfolding l [OF i] unfolding GPos_def beta [OF i] by (rule ordermap_bij [OF w [OF i]])
  have nk: "N(k)" by (rule M.N_Ord [OF ko])
  have nq: "N(q)" by (rule M.mem_N [OF q nx])
  have ns: "N(?s)" by (rule M.GPos_N [OF nk nq w])
  let ?I = "\<lambda>a. \<mu> i. i \<in> k \<and> a \<in> succ(?l(i))"
  let ?tag = "\<lambda>i a. if a \<in> ?l(i) then \<langle>0,converse(?s`i)`a\<rangle> else \<langle>1,0\<rangle>"
  let ?c = "\<lambda>a. \<langle>?I(a),?tag(?I(a),a)\<rangle>"
  let ?e = "\<lambda>a\<in>?t. ?c(a)"
  have ne: "N(?e)" by (rule M.N_by, intro closure M.FN_const [OF nk] M.FN_const [OF nq] M.FN_const [OF ns])
  have idx: "?I(a) \<in> k \<and> a \<in> succ(?l(?I(a)))" if a: "a \<in> ?t" for a
  proof -
    from a obtain i where i: "i \<in> k \<and> a \<in> succ(?l(i))" by blast
    then have "Ord(i)" using Ord_in_Ord [OF ko] by blast
    with i show ?thesis by (rule LeastI [where P = "\<lambda>i. i \<in> k \<and> a \<in> succ(?l(i))"])
  qed
  have zero: "0 \<in> Vset(deltaG)" and one: "1 \<in> Vset(deltaG)"
    by (rule ground_index_low [OF ltD [OF Limit_has_0 [OF kl]]],
        rule ground_index_low [OF ltD [OF Limit_has_1 [OF kl]]])
  let ?D = "\<lambda>x. if fst(snd(x)) = 0 then ?s`fst(x)`snd(snd(x)) else ?l(fst(x))"
  have inj: "?e \<in> inj(?t,Vset(deltaG))"
  proof (rule lam_injective [where d = ?D])
    fix a assume a: "a \<in> ?t"
    have i: "?I(a) \<in> k" by (rule conjunct1 [OF idx [OF a]])
    show "?c(a) \<in> Vset(deltaG)"
    proof (rule Pair_in_VLimit [OF ground_index_low [OF i] _ dl])
      show "?tag(?I(a),a) \<in> Vset(deltaG)"
      proof (cases "a \<in> ?l(?I(a))")
        case True
        have v: "converse(?s`?I(a))`a \<in> fst(q`?I(a))"
          by (rule apply_type [OF bij_is_fun [OF bij_converse_bij [OF b [OF i]]] True])
        show ?thesis unfolding if_P [OF True] by (rule Pair_in_VLimit [OF zero ground_field_low [OF q v] dl])
      next
        case False
        show ?thesis unfolding if_not_P [OF False] by (rule Pair_in_VLimit [OF one zero dl])
      qed
    qed
  next
    fix a assume a: "a \<in> ?t"
    have i: "?I(a) \<in> k" by (rule conjunct1 [OF idx [OF a]])
    show "?D(?c(a)) = a"
    proof (cases "a \<in> ?l(?I(a))")
      case True
      show ?thesis unfolding if_P [OF True] using right_inverse_bij [OF b [OF i] True] by simp
    next
      case False
      have "?l(?I(a)) = a" using conjunct2 [OF idx [OF a]] by (elim succE) (rule sym, assumption, erule notE [OF False])
      then show ?thesis unfolding if_not_P [OF False] by simp
    qed
  qed
  show ?thesis unfolding t using ne inj by blast
qed

text \<open>For e in N the graph of the encoded function belongs to V.
  Its rank puts it in XG. Applying the inverse of e in N recovers f.\<close>

lemma ground_function_agreement:
  assumes m: "inner_model(N)" and nv: "\<And>x. N(x) \<Longrightarrow> V(x)" and nx: "N(XG)" and q: "q \<in> XG"
    and w: "\<And>i. i \<in> k \<Longrightarrow> well_ord(fst(q`i),snd(q`i))"
  shows "{f\<in>k \<rightarrow> (\<Union>i\<in>k. succ(ordertype(fst(q`i),snd(q`i)))). N(f)}
       = {f\<in>k \<rightarrow> (\<Union>i\<in>k. succ(ordertype(fst(q`i),snd(q`i)))). V(f)}"
proof -
  interpret M: inner N using m by unfold_locales
  let ?t = "\<Union>i\<in>k. succ(ordertype(fst(q`i),snd(q`i)))"
  from ground_endpoint_injection [OF m nx q w] obtain e where ne: "N(e)" and e: "e \<in> inj(?t,Vset(deltaG))" by blast
  have nf: "N(f)" if f: "f \<in> k \<rightarrow> ?t" and vf: "V(f)" for f
  proof -
    let ?h = "\<lambda>j\<in>k. e`(f`j)"
    have vh: "V(?h)" by (rule N_by, intro closure FN_const [OF N_Ord [OF ko]] FN_const [OF nv [OF ne]] FN_const [OF vf])
    have low: "\<langle>j,e`(f`j)\<rangle> \<in> Vset(deltaG)" if j: "j \<in> k" for j
      by (rule Pair_in_VLimit [OF ground_index_low [OF j] apply_type [OF inj_is_fun [OF e] apply_type [OF f j]] dl])
    have "?h \<in> XG" unfolding X_iff using vh low by (auto elim: lamE)
    then have nh: "N(?h)" by (rule M.mem_N [OF _ nx])
    have "N(\<lambda>j\<in>k. converse(e)`(?h`j))"
      by (rule M.N_by, intro closure M.FN_const [OF M.N_Ord [OF ko]] M.FN_const [OF ne] M.FN_const [OF nh])
    moreover have "(\<lambda>j\<in>k. converse(e)`(?h`j)) = f"
      by (rule trans [OF lam_cong [OF refl] eta [OF f]]) (simp add: left_inverse [OF e apply_type [OF f]])
    ultimately show ?thesis by simp
  qed
  show ?thesis using nv nf by blast
qed

end
end
