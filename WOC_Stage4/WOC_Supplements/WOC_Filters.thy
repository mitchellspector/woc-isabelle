theory WOC_Filters
  imports "WOC.Tests"
begin

section \<open>The witnessing filters in Section 7\<close>

text \<open>Here V is the ambient universe. Evaluation of any well-orderable
  name at any set G in V gives a well-orderable set. No assumption about
  genericity, or even the filter laws, is needed. Order the values of
  all first coordinates by first occurrence, then restrict to the value
  of the name. The order may have pairs outside its indicated domain,
  as allowed by well_ord in Isabelle/ZF.\<close>

lemma value_from_wellordered:
  assumes w: "well_ord(t,r)"
  shows "\<exists>s. well_ord(val(G,t),s)"
proof -
  let ?f = "\<lambda>z. val(G,fst(z))"
  have a: "val(G,t) \<subseteq> {?f(z). z \<in> t}"
  proof
    fix x assume "x \<in> val(G,t)"
    then obtain u p where pair: "\<langle>u,p\<rangle> \<in> t" and x: "x = val(G,u)" using val_mem by blast
    from pair have "?f(\<langle>u,p\<rangle>) \<in> {?f(z). z \<in> t}" by (rule RepFunI)
    then show "x \<in> {?f(z). z \<in> t}" unfolding x by simp
  qed
  have b: "well_ord({?f(z). z \<in> t},first_occ(t,r,?f))" by (rule first_occ_wo [OF w])
  show ?thesis using well_ord_subset [OF b a] by blast
qed

theorem HOD_value_wellorderable:
  assumes t: "HOD([],t)"
  shows "\<exists>s. well_ord(val(G,t),s)"
proof -
  from HOD_model(2) t obtain r where "well_ord(t,r)" unfolding AC_in_def by blast
  then show ?thesis by (rule value_from_wellordered)
qed

theorem ground_values_imply_choice:
  assumes h: "\<forall>x. \<exists>t G. HOD([],t) \<and> x = val(G,t)"
  shows "\<forall>x. \<exists>r. well_ord(x,r)"
    and "\<forall>A. (\<forall>x\<in>A. x \<noteq> 0) \<longrightarrow> (\<exists>f\<in>A \<rightarrow> \<Union>A. \<forall>x\<in>A. f`x \<in> x)"
proof -
  show all: "\<forall>x. \<exists>r. well_ord(x,r)" 
  proof
    fix x
    from h obtain t G where t: "HOD([],t)" and e: "x = val(G,t)" by blast
    show "\<exists>r. well_ord(x,r)" unfolding e by (rule HOD_value_wellorderable [OF t])
  qed
  show "\<forall>A. (\<forall>x\<in>A. x \<noteq> 0) \<longrightarrow> (\<exists>f\<in>A \<rightarrow> \<Union>A. \<forall>x\<in>A. f`x \<in> x)"
  proof (intro allI impI)
    fix A assume a: "\<forall>x\<in>A. x \<noteq> 0"
    from all obtain r where w: "well_ord(\<Union>A,r)" by blast
    have b: "least_in(x,r) \<in> x" if "x \<in> A" for x
      by (rule least_in_mem [OF w]) (use that a in blast)+
    have c: "(\<lambda>x\<in>A. least_in(x,r)) \<in> A \<rightarrow> \<Union>A" using b by (intro lam_type) blast
    show "\<exists>f\<in>A \<rightarrow> \<Union>A. \<forall>x\<in>A. f`x \<in> x" by (intro bexI [OF _ c] ballI) (simp add: b)
  qed
qed

thm_oracles value_from_wellordered HOD_value_wellorderable ground_values_imply_choice

end
