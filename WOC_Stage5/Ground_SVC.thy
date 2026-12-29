theory Ground_SVC
  imports Relative_Codes
begin

section \<open>Choice in the ground model's HOD and coding over it\<close>

context ground
begin

text \<open>Order a set of HOD by the least codes in V, using the empty
  set as the designated parameter. The order is itself ordinal definable
  in V. Every member of the order belongs to HOD by transitivity and
  closure under ordered pairs.\<close>

theorem ground_HOD_choice: "AC_in(HOD_in(V))"
  unfolding AC_in_def
proof (intro allI impI)
  fix A assume a: "HOD_in(V,A)"
  interpret D: amenable V "OD_in(V)" by (rule OD_amenable)
  interpret H: inner "HOD_in(V)" by unfold_locales (rule HOD_inner_model)
  let ?r = "ROrder(V,0,A)"
  have od: "OD_in(V,?r)"
    by (rule D.N_by, rule D.FN_ROrder [OF D.FN_0 D.FN_const [OF HOD_OD [OF a]]])
  have hr: "HOD_in(V,?r)"
  proof (rule HOD_I [OF od])
    fix z assume z: "z \<in> ?r"
    have "?r \<subseteq> A \<times> A" unfolding ROrder_def by (rule rvimage_type)
    then have "z \<in> A \<times> A" using z by blast
    then show "HOD_in(V,z)" using H.goedel(2) [OF a a] by (rule H.mem_N)
  qed
  have "well_ord(A,?r)" by (intro ROrder_wo ballI OD_into_ROD [OF N_0] HOD_OD HOD_mem [OF a])
  with hr show "\<exists>r. HOD_in(V,r) \<and> well_ord(A,r)" by blast
qed

text \<open>Adapt the VV_coding argument of Theorem_C to the actual
  rank segment of V. In addition to the rank estimate, verify that the
  tagged union used in the code belongs to V.\<close>

lemma ground_coding:
  assumes lim: "Limit(d)" and m: "inner_model(M)"
  shows "coding(M,Seg(V,succ(d)))"
proof
  show "inner_model(M)" by (rule m)
  show "Transset(Seg(V,succ(d)))" by (rule Seg_Transset [OF V_trans])
  show "0 \<in> Seg(V,succ(d))" unfolding Seg_def Vset_succ using N_0 by blast
  fix x y assume x: "x \<in> Seg(V,succ(d))" and y: "y \<in> Seg(V,succ(d))"
  have vj: "V(join(x,y))" unfolding join_def
    by (rule N_by, intro closure FN_const [OF Seg_V [OF x]] FN_const [OF Seg_V [OF y]])
  have xy: "x \<subseteq> Vset(d)" "y \<subseteq> Vset(d)" using x y unfolding Seg_def Vset_succ by blast+
  have o: "Ord(d)" using lim by (rule Limit_is_Ord)
  have z: "0 \<in> Vset(d)" "1 \<in> Vset(d)"
    using ordinals_in_Vset [OF o] Limit_has_0 [OF lim] Limit_has_1 [OF lim] by (blast dest: ltD)+
  have "join(x,y) \<subseteq> Vset(d)" unfolding join_def using xy z Pair_in_VLimit [OF _ _ lim] by blast
  then show "join(x,y) \<in> Seg(V,succ(d))" using vj unfolding Seg_def Vset_succ by blast
qed

theorem ground_SVC:
  assumes lim: "Limit(d)"
  shows "SVC_in(Adjoin(HOD_in(V),Seg(V,succ(d))),Seg(V,succ(d)))"
  by (rule coding.SVC_in_Adjoin [OF ground_coding [OF lim HOD_inner_model] ground_HOD_choice])

end
end
