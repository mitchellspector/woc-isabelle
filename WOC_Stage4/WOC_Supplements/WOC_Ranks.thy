theory WOC_Ranks
  imports "WOC.Tests"
begin

text \<open>
  Supplement to the Stage 3 check. The remark just before Lemma 5.2
  says that enlarging the ordinal range bound leaves the rank of
  every old function unchanged. This also applies to the sets E_f.

  We work under the same rank_setup assumptions as the paper with
  the more general domain \<open>\<kappa>\<close> allowed by the original theories.
\<close>

context rank_setup
begin

lemma rank_bound_invariance:
  assumes le: "\<theta> \<le> \<delta>" and A: "unbounded_in(\<kappa>,A)" and f: "f \<in> \<kappa> \<rightarrow> \<theta>"
  shows "rank_on(\<kappa>,\<theta>,A,f) = rank_on(\<kappa>,\<delta>,A,f)"
proof -
  have sub: "\<theta> \<subseteq> \<delta>" using le by (rule le_imp_subset)
  have grow: "x \<in> \<kappa> \<rightarrow> \<theta> \<Longrightarrow> x \<in> \<kappa> \<rightarrow> \<delta>" for x
    by (erule fun_weaken_type [OF _ sub])
  have z: "0 \<in> \<delta>" using sub \<theta>0 by blast
  interpret big: rank_setup \<kappa> \<delta> using dc lim bnd le_Ord2 [OF le] z by unfold_locales
  let ?r = "less_mod(\<kappa>,\<theta>,A)"
  let ?s = "less_mod(\<kappa>,\<delta>,A)"
  note w = wf_less_mod [OF A] and v = big.wf_less_mod [OF A]
  have rs: "?r \<subseteq> ?s" unfolding less_mod_def using grow by blast
  have AK: "A \<subseteq> \<kappa>" using A unfolding unbounded_in_def by blast
  have bound: "x \<in> \<kappa> \<rightarrow> \<theta> \<longrightarrow> rk(?s,x) \<le> rk(?r,x)" for x
  proof (rule wf_induct_raw [OF w, where P = "\<lambda>x. x \<in> \<kappa> \<rightarrow> \<theta> \<longrightarrow> rk(?s,x) \<le> rk(?r,x)"])
    fix x
    assume IH: "\<forall>y. \<langle>y,x\<rangle> \<in> ?r \<longrightarrow> y \<in> \<kappa> \<rightarrow> \<theta> \<longrightarrow> rk(?s,y) \<le> rk(?r,y)"
    show "x \<in> \<kappa> \<rightarrow> \<theta> \<longrightarrow> rk(?s,x) \<le> rk(?r,x)"
    proof
      assume X: "x \<in> \<kappa> \<rightarrow> \<theta>"
      show "rk(?s,x) \<le> rk(?r,x)"
      proof (rule rk_least [OF v Ord_rk [OF w]])
        fix y assume y: "\<langle>y,x\<rangle> \<in> ?s"
        from less_modD(3) [OF y] obtain j where j: "j \<in> \<kappa>" and l: "\<forall>i\<in>A. j \<le> i \<longrightarrow> y`i < x`i" ..
        let ?h = "\<lambda>i\<in>\<kappa>. if y`i \<in> \<theta> then y`i else 0"
        have h: "?h \<in> \<kappa> \<rightarrow> \<theta>" by (rule lam_type) (use \<theta>0 in auto)
        have same: "y`i = ?h`i" if i: "i \<in> A" "j \<le> i" for i
        proof -
          have k: "i \<in> \<kappa>" using AK i by blast
          have "y`i < x`i" using i l by blast
          then have "y`i \<in> \<theta>" using apply_type [OF X k] Ord_\<theta> by (blast intro: Ord_trans dest: ltD)
          then show ?thesis using k by simp
        qed
        have hx: "\<langle>?h,x\<rangle> \<in> ?r" using l same by (intro less_modI [OF h X j]) auto
        have eq: "rk(?s,y) = rk(?s,?h)"
          using big.rank_on_agree [OF less_modD(1) [OF y] grow [OF h] A j same] unfolding rank_on_def .
        have "rk(?s,?h) \<le> rk(?r,?h)" using IH hx h by blast
        also have "rk(?r,?h) < rk(?r,x)" using hx by (rule rk_less [OF w])
        finally show "rk(?s,y) < rk(?r,x)" unfolding eq .
      qed
    qed
  qed
  have down: "rk(?s,f) \<le> rk(?r,f)" using bound [of f] f by blast
  show ?thesis unfolding rank_on_def by (rule le_anti_sym [OF rk_mono [OF v rs] down])
qed

lemma full_rank_sets_invariance:
  assumes le: "\<theta> \<le> \<delta>" and f: "f \<in> \<kappa> \<rightarrow> \<theta>"
  shows "full_rank_sets(\<kappa>,\<theta>,f) = full_rank_sets(\<kappa>,\<delta>,f)"
proof -
  have E: "unbounded_in(\<kappa>,A) \<Longrightarrow> rank_on(\<kappa>,\<theta>,A,f) = rank_on(\<kappa>,\<delta>,A,f)" for A
    by (rule rank_bound_invariance [OF le _ f])
  have K: "unbounded_in(\<kappa>,\<kappa>)"
    by (rule unbounded_all)
  show ?thesis unfolding full_rank_sets_def using E E [OF K] by auto
qed

end

text \<open>
  Application to the exact bounds in Sections 5 and 6. The printed
  bound is the supremum of the successors of the order types.
  The implementation uses the successor of their supremum.
\<close>

context cover_construction
begin

lemma paper_rank_comparison:
  assumes u: "code(u)" and z: "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)"
    and paper: "\<theta> = (\<Union>i\<in>\<kappa>. succ(ordertype(fld(u,i),rel(u,i))))"
  shows "\<theta> \<le> height(u)" and "pos(u,z) \<in> \<kappa> \<rightarrow> \<theta>"
    and "unbounded_in(\<kappa>,A) \<Longrightarrow>
       rank_on(\<kappa>,\<theta>,A,pos(u,z)) = rank_on(\<kappa>,height(u),A,pos(u,z))"
    and "rank_on(\<kappa>,\<theta>,\<kappa>,pos(u,z)) = rnk(u,z)"
    and "full_rank_sets(\<kappa>,\<theta>,pos(u,z)) = sets(u,z)"
proof -
  let ?l = "\<lambda>i. ordertype(fld(u,i),rel(u,i))"
  have l: "Ord(?l(i))" if "i \<in> \<kappa>" for i using codeD(1) [OF u that] by (rule Ord_ordertype)
  have ord: "Ord(\<theta>)" unfolding paper using l by (intro Ord_UN Ord_succ)
  have sub: "\<theta> \<subseteq> height(u)"
  proof
    fix a assume "a \<in> \<theta>"
    then obtain i where i: "i \<in> \<kappa>" and a: "a \<in> succ(?l(i))" unfolding paper by blast
    have "a \<le> ?l(i)" using a l [OF i] by (intro ltI) simp_all
    also have "?l(i) \<le> (\<Union>i\<in>\<kappa>. ?l(i))" using i l by (intro UN_upper_le Ord_UN) (assumption | rule le_refl)+
    finally show "a \<in> height(u)" unfolding height_def by (rule ltD)
  qed
  show le: "\<theta> \<le> height(u)" using sub ord Ord_height(1) [OF u] by (simp add: le_subset_iff)
  have k0: "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
  have "0 \<in> succ(?l(0))" using Ord_0_le [OF l [OF k0]] by (rule ltD)
  with k0 have zero: "0 \<in> \<theta>" unfolding paper by (rule UN_I)
  interpret r: rank_setup \<kappa> \<theta> using dc lim bnd ord zero by unfold_locales
  show p: "pos(u,z) \<in> \<kappa> \<rightarrow> \<theta>"
    unfolding pos_def
  proof (rule lam_type)
    fix i assume i: "i \<in> \<kappa>"
    have "ordermap(fld(u,i), rel(u,i))`proj(i,z) \<in> ?l(i)"
      using z i by (intro apply_type [OF ordermap_type]) blast
    then show "ordermap(fld(u,i), rel(u,i))`proj(i,z) \<in> \<theta>" unfolding paper using i by blast
  qed
  show "unbounded_in(\<kappa>,A) \<Longrightarrow> rank_on(\<kappa>,\<theta>,A,pos(u,z)) = rank_on(\<kappa>,height(u),A,pos(u,z))"
    by (rule r.rank_bound_invariance [OF le _ p])
  show "rank_on(\<kappa>,\<theta>,\<kappa>,pos(u,z)) = rnk(u,z)" unfolding rnk_def
    by (rule r.rank_bound_invariance [OF le r.unbounded_all p])
  show "full_rank_sets(\<kappa>,\<theta>,pos(u,z)) = sets(u,z)" unfolding sets_def
    by (rule r.full_rank_sets_invariance [OF le p])
qed

end
thm_oracles rank_setup.rank_bound_invariance rank_setup.full_rank_sets_invariance
  cover_construction.paper_rank_comparison
end
