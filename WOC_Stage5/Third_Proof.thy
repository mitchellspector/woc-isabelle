theory Third_Proof
  imports Relative_SVC
begin

section \<open>Discharging the premise of WOC_Lift\<close>

text \<open>The rank calculation is extracted from Opus's Theorem_C_HOD.
  It uses neither choice nor an assumption on cofinalities.\<close>

lemma real_in_VV:
  assumes \<gamma>: "csucc(\<omega>) \<le> \<gamma>" and f: "f \<in> \<omega> \<rightarrow> \<omega>"
  shows "f \<in> VV(\<gamma>)"
proof -
  have "\<omega> \<le> csucc(\<omega>)" using lt_csucc [OF Ord_nat] by (rule leI)
  also have "csucc(\<omega>) \<le> \<gamma>" by (rule \<gamma>)
  also have "\<gamma> \<le> \<gamma> ++ csucc(\<omega>)" using le_Ord2 [OF \<gamma>] by (rule oadd_le_self)
  finally have "\<omega> \<le> \<gamma> ++ csucc(\<omega>)" .
  then have "Vset(\<omega>) \<subseteq> Vset(\<gamma> ++ csucc(\<omega>))" by (intro Vfrom_mono subset_refl le_imp_subset)
  moreover have "f \<subseteq> Vset(\<omega>)"
  proof
    fix z assume "z \<in> f"
    with fun_is_rel [OF f] obtain m n where z: "z = \<langle>m,n\<rangle>" "m \<in> \<omega>" "n \<in> \<omega>" by blast
    have "m \<in> Vset(\<omega>)" "n \<in> Vset(\<omega>)" using z(2,3) ordinals_in_Vset [OF Ord_nat] by blast+
    then show "z \<in> Vset(\<omega>)" unfolding z(1) using Limit_nat by (rule Pair_in_VLimit)
  qed
  ultimately show "f \<in> VV(\<gamma>)" unfolding VV_def Vset_succ by blast
qed

theorem internal_6_3:
  assumes m: "inner_model(N)" and x: "N(lift_X)"
    and w: "WOC_in(N)" and s: "SVC_in(N,lift_X)"
  shows "\<exists>F R. order_witness_in(N,F,R) \<and> baire_unbounded_in(N,F)"
proof -
  interpret inner N using m by unfold_locales
  have step: "csucc(\<omega>) \<le> csucc(\<omega>)" using Card_csucc [OF Ord_nat] by (intro le_refl Card_is_Ord)
  have same: "N(g)" if "g \<in> \<omega> \<rightarrow> \<omega>" for g by (rule mem_N [OF real_in_VV [OF step that] x])
  show ?thesis by (rule Proposition_6_3_in [OF m same x w s])
qed

theorem inside_6_3:
  assumes m: "inner_model(lift_N)" and x: "lift_N(lift_X)"
    and w: "WOC_in(lift_N)" and s: "SVC_in(lift_N,lift_X)"
  shows "\<exists>F R. order_witness_in(lift_N,F,R) \<and> baire_unbounded_in(lift_N,F)"
  by (rule internal_6_3 [OF m x w s])

theorem Third_proof_with_isomorphism:
  assumes w: "WOC"
  shows "\<exists>F R. order_witness_in(lift_N,F,R) \<and> baire_unbounded_in(lift_N,F) \<and>
    well_ord(F,R) \<and> unbounded_family(F)"
proof -
  have step: "csucc(\<omega>) \<le> csucc(\<omega>)" using Card_csucc [OF Ord_nat] by (intro le_refl Card_is_Ord)
  have zero: "0 \<in> lift_X" unfolding VV_def by (simp add: Vset_succ)
  note c = Theorem_C_HOD [OF w step zero]
  have nx: "lift_N(lift_X)" by (rule Adjoin_new)
  from inside_6_3 [OF c(1) nx c(4) c(5)] obtain F R where
    o: "order_witness_in(lift_N,F,R)" and u: "baire_unbounded_in(lift_N,F)" by blast
  note b = lift_unbounded_family [where N=lift_N and F=F and R=R, OF c(3) o u]
  show ?thesis using o u b by blast
qed

theorem Third_proof_in_HOD_X:
  assumes w: "WOC"
  shows "\<exists>F R. lift_N(F) \<and> lift_N(R) \<and> well_ord(F,R) \<and> unbounded_family(F)"
  by (rule third_route_conditional [OF w inside_6_3])

theorem Third_proof_of_Theorem_A:
  assumes "WOC"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
  using Third_proof_in_HOD_X [OF assms] by blast

thm_oracles internal_6_3 inside_6_3 Third_proof_with_isomorphism
  Third_proof_in_HOD_X Third_proof_of_Theorem_A

end
