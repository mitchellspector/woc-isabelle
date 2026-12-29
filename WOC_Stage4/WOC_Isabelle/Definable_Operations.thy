theory Definable_Operations
  imports Definability "ZF-Constructible.AC_in_L"
begin

text \<open>
  The operations of Isabelle's set theory library that occur in the paper's definitions are definable
  without parameters. Each proof unfolds the definition of the operation and applies the rules for the
  symbols in it. The method \<open>intro defn\<close> applies all the rules proved so far.
\<close>

named_theorems defn "definability rules"

section \<open>Logic\<close>

lemma FUN_var: "SHIFT[S] \<Longrightarrow> FUN[\<lambda>e. hd(S(e))]"
  by (rule FUN_app0 [OF FUN_hd])

lemma DEF_eq: assumes f: "FUN[\<lambda>e. F(e)]" and g: "FUN[\<lambda>e. G(e)]" shows "DEF[\<lambda>e. F(e) = G(e)]"
  by (rule DEF_subst [of "\<lambda>x e. x = G(e)", OF FUN_D [OF g] f])

lemma DEF_mem: assumes f: "FUN[\<lambda>e. F(e)]" and g: "FUN[\<lambda>e. G(e)]" shows "DEF[\<lambda>e. F(e) \<in> G(e)]"
proof (rule DEF_subst [of "\<lambda>x e. x \<in> G(e)", OF _ f])
  show "DEF[\<lambda>e. hd(e) \<in> G(tl(e))]"
    using DEF_ex [of "\<lambda>y e. y = G(tl(e)) \<and> hd(e) \<in> y", OF DEF_conj [OF FUN_D [OF FUN_weaken [OF g]] DEF_mem_10]]
    by (rule DEF_cong) blast
qed

declare SHIFT_id [defn] SHIFT_tl [defn] FUN_var [defn] DEF_eq [defn] DEF_mem [defn]
  DEF_not [defn] DEF_conj [defn] DEF_disj [defn] DEF_imp [defn] DEF_iff [defn] DEF_ex [defn] DEF_all [defn]

lemma DEF_True [defn]: "DEF[\<lambda>e. True]"
  by (rule DEF_cong [of "\<lambda>e. hd(e) = hd(e)"], intro defn) simp

lemma DEF_False [defn]: "DEF[\<lambda>e. False]"
  by (rule DEF_cong [of "\<lambda>e. \<not> hd(e) = hd(e)"], intro defn) simp

lemma DEF_ex1 [defn]: assumes p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "DEF[\<lambda>e. \<exists>!x. P(x,e)]"
  unfolding ex1_def by (intro defn DEF_app1 [OF p])

lemma DEF_Ball [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "DEF[\<lambda>e. \<forall>x\<in>A(e). P(x,e)]"
  unfolding Ball_def by (intro defn FUN_app0 [OF a] DEF_app1 [OF p])

lemma DEF_Bex [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "DEF[\<lambda>e. \<exists>x\<in>A(e). P(x,e)]"
  unfolding Bex_def by (intro defn FUN_app0 [OF a] DEF_app1 [OF p])

section \<open>Sets\<close>

text \<open>To define a set it is enough to define its elements.\<close>

lemma FUN_set: assumes p: "DEF[\<lambda>e. Q(hd(e), tl(e))]" and q: "\<And>x e. x \<in> F(e) \<longleftrightarrow> Q(x,e)" shows "FUN[\<lambda>e. F(e)]"
proof (rule FUN_I)
  have "DEF[\<lambda>e. \<forall>x. x \<in> hd(e) \<longleftrightarrow> Q(x, tl(e))]" by (intro defn DEF_app1 [OF p])
  moreover have "(\<forall>x. x \<in> y \<longleftrightarrow> Q(x,e)) \<longleftrightarrow> y = F(e)" for y e
  proof
    assume h: "\<forall>x. x \<in> y \<longleftrightarrow> Q(x,e)"
    show "y = F(e)"
    proof (intro equalityI subsetI)
      fix x assume "x \<in> y" with h have "Q(x,e)" by (blast dest: spec)
      then show "x \<in> F(e)" using q by (rule iffD2 [rotated])
    next
      fix x assume "x \<in> F(e)" then have "Q(x,e)" using q by (rule iffD1 [rotated])
      then show "x \<in> y" using h [THEN spec, THEN iffD2] by blast
    qed
  next
    assume "y = F(e)" then show "\<forall>x. x \<in> y \<longleftrightarrow> Q(x,e)" using q by simp
  qed
  ultimately show "DEF[\<lambda>e. hd(e) = F(tl(e))]" by (rule DEF_cong)
qed

lemma FUN_0 [defn]: "FUN[\<lambda>e. 0]"
  by (rule FUN_set [of "\<lambda>x e. False"], intro defn) simp

lemma FUN_cons [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(e)]" shows "FUN[\<lambda>e. cons(A(e), B(e))]"
  by (rule FUN_set [of "\<lambda>x e. x = A(e) \<or> x \<in> B(e)"], intro defn FUN_app0 [OF a] FUN_app0 [OF b]) simp

lemma FUN_Un [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(e)]" shows "FUN[\<lambda>e. A(e) \<union> B(e)]"
  by (rule FUN_set [of "\<lambda>x e. x \<in> A(e) \<or> x \<in> B(e)"], intro defn FUN_app0 [OF a] FUN_app0 [OF b]) simp

lemma FUN_Int [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(e)]" shows "FUN[\<lambda>e. A(e) \<inter> B(e)]"
  by (rule FUN_set [of "\<lambda>x e. x \<in> A(e) \<and> x \<in> B(e)"], intro defn FUN_app0 [OF a] FUN_app0 [OF b]) simp

lemma FUN_Diff [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(e)]" shows "FUN[\<lambda>e. A(e) - B(e)]"
  by (rule FUN_set [of "\<lambda>x e. x \<in> A(e) \<and> \<not> x \<in> B(e)"], intro defn FUN_app0 [OF a] FUN_app0 [OF b]) simp

lemma FUN_Union [defn]: assumes a: "FUN[\<lambda>e. A(e)]" shows "FUN[\<lambda>e. \<Union>(A(e))]"
  by (rule FUN_set [of "\<lambda>x e. \<exists>y\<in>A(e). x \<in> y"], intro defn FUN_app0 [OF a]) blast

lemma DEF_subset [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. A(e) \<subseteq> B(e)]"
  by (rule DEF_comp2 [of "\<lambda>x y. x \<subseteq> y"], unfold ZF_Base.subset_def, intro defn)

lemma FUN_Pow [defn]: assumes a: "FUN[\<lambda>e. A(e)]" shows "FUN[\<lambda>e. Pow(A(e))]"
  by (rule FUN_set [of "\<lambda>x e. x \<subseteq> A(e)"], intro defn FUN_app0 [OF a]) simp

lemma FUN_Collect [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "FUN[\<lambda>e. {x\<in>A(e). P(x,e)}]"
  by (rule FUN_set [of "\<lambda>x e. x \<in> A(e) \<and> P(x,e)"], intro defn FUN_app0 [OF a] DEF_app1 [OF p]) simp

lemma FUN_Replace [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and p: "DEF[\<lambda>e. P(hd(e), hd(tl(e)), tl(tl(e)))]"
  shows "FUN[\<lambda>e. {y. x\<in>A(e), P(x,y,e)}]"
  by (rule FUN_set [of "\<lambda>y e. \<exists>x\<in>A(e). P(x,y,e) \<and> (\<forall>z. P(x,z,e) \<longrightarrow> z = y)"],
      intro defn FUN_app0 [OF a] DEF_app2 [OF p]) (rule Replace_iff)

lemma FUN_RepFun [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), tl(e))]" shows "FUN[\<lambda>e. {B(x,e). x\<in>A(e)}]"
  by (rule FUN_set [of "\<lambda>y e. \<exists>x\<in>A(e). y = B(x,e)"], intro defn FUN_app0 [OF a] FUN_app1 [OF b]) (rule RepFun_iff)

lemma FUN_Inter [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. \<Inter>(A(e))]"
  by (rule FUN_comp1 [of Inter], unfold Inter_def, intro defn)

lemma FUN_succ [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. succ(A(e))]"
  by (rule FUN_comp1 [of succ], unfold succ_def, intro defn)

lemma FUN_The [defn]: assumes p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "FUN[\<lambda>e. THE x. P(x,e)]"
  unfolding the_def by (intro defn DEF_app1 [OF p])

lemma FUN_if [defn]:
  assumes p: "DEF[\<lambda>e. P(e)]" and a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(e)]"
  shows "FUN[\<lambda>e. if P(e) then A(e) else B(e)]"
  unfolding if_def by (intro defn DEF_app0 [OF p] FUN_app0 [OF a] FUN_app0 [OF b])

lemma FUN_Pair [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. \<langle>A(e), B(e)\<rangle>]"
  by (rule FUN_comp2 [of Pair], unfold Pair_def, intro defn)

lemma FUN_fst [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. fst(A(e))]"
  by (rule FUN_comp1 [of fst], unfold fst_def, intro defn)

lemma FUN_snd [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. snd(A(e))]"
  by (rule FUN_comp1 [of snd], unfold snd_def, intro defn)

lemma FUN_split [defn]:
  assumes c: "FUN[\<lambda>e. C(hd(e), hd(tl(e)), tl(tl(e)))]" and a: "FUN[\<lambda>e. A(e)]"
  shows "FUN[\<lambda>e. split(\<lambda>x y. C(x,y,e), A(e))]"
  unfolding split_def by (intro defn FUN_app2 [OF c] FUN_app0 [OF a])

lemma DEF_split [defn]:
  assumes c: "DEF[\<lambda>e. C(hd(e), hd(tl(e)), tl(tl(e)))]" and a: "FUN[\<lambda>e. A(e)]"
  shows "DEF[\<lambda>e. split(\<lambda>x y. C(x,y,e), A(e))]"
  unfolding split_def by (intro defn DEF_app2 [OF c] FUN_app0 [OF a])

section \<open>Relations and functions\<close>

lemma FUN_Sigma [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), tl(e))]" shows "FUN[\<lambda>e. Sigma(A(e), \<lambda>x. B(x,e))]"
  unfolding Sigma_def by (intro defn FUN_app0 [OF a] FUN_app1 [OF b])

lemma FUN_converse [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. converse(A(e))]"
  by (rule FUN_comp1 [of converse], unfold converse_def, intro defn)

lemma FUN_domain [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. domain(A(e))]"
  by (rule FUN_comp1 [of domain], unfold domain_def, intro defn)

lemma FUN_range [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. range(A(e))]"
  by (rule FUN_comp1 [of range], unfold range_def, intro defn)

lemma FUN_field [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. field(A(e))]"
  by (rule FUN_comp1 [of field], unfold field_def, intro defn)

lemma FUN_image [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) `` B(e)]"
  by (rule FUN_comp2 [of Image], unfold ZF_Base.image_def, intro defn)

lemma FUN_vimage [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) -`` B(e)]"
  by (rule FUN_comp2 [of vimage], unfold vimage_def, intro defn)

lemma FUN_apply [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) ` B(e)]"
  by (rule FUN_comp2 [of "\<lambda>f x. f ` x"], unfold apply_def, intro defn)

lemma FUN_restrict [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. restrict(A(e), B(e))]"
  by (rule FUN_comp2 [of restrict], unfold restrict_def, intro defn)

lemma FUN_Lambda [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), tl(e))]" shows "FUN[\<lambda>e. \<lambda>x\<in>A(e). B(x,e)]"
  unfolding lam_def by (intro defn FUN_app0 [OF a] FUN_app1 [OF b])

lemma DEF_relation [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. relation(A(e))]"
  by (rule DEF_comp1 [of relation], unfold relation_def, intro defn)

lemma DEF_function [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. function(A(e))]"
  by (rule DEF_comp1 [of "\<lambda>x. function(x)"], unfold function_def, intro defn)

lemma FUN_Pi [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), tl(e))]" shows "FUN[\<lambda>e. Pi(A(e), \<lambda>x. B(x,e))]"
  unfolding Pi_def by (intro defn FUN_app0 [OF a] FUN_app1 [OF b])

lemma FUN_id [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. id(A(e))]"
  by (rule FUN_comp1 [of id], unfold id_def, intro defn)

lemma FUN_comp [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) O B(e)]"
  by (rule FUN_comp2 [of comp], unfold comp_def, intro defn)

lemma FUN_inj [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. inj(A(e), B(e))]"
  by (rule FUN_comp2 [of inj], unfold inj_def, intro defn)

lemma FUN_surj [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. surj(A(e), B(e))]"
  by (rule FUN_comp2 [of surj], unfold surj_def, intro defn)

lemma FUN_bij [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. bij(A(e), B(e))]"
  by (rule FUN_comp2 [of bij], unfold bij_def, intro defn)

lemma DEF_eqpoll [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. A(e) \<approx> B(e)]"
  by (rule DEF_comp2 [of eqpoll], unfold eqpoll_def, intro defn)

section \<open>Ordinals and orders\<close>

lemma DEF_Transset [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. Transset(A(e))]"
  by (rule DEF_comp1 [of Transset], unfold Transset_def, intro defn)

lemma DEF_Ord [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. Ord(A(e))]"
  by (rule DEF_comp1 [of Ord], unfold Ord_def, intro defn)

lemma DEF_lt [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. A(e) < B(e)]"
  by (rule DEF_comp2 [of lt], unfold lt_def, intro defn)

lemma DEF_Limit [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. Limit(A(e))]"
  by (rule DEF_comp1 [of Limit], unfold Limit_def, intro defn)

lemma FUN_Least [defn]: assumes p: "DEF[\<lambda>e. P(hd(e), tl(e))]" shows "FUN[\<lambda>e. \<mu> x. P(x,e)]"
  unfolding Least_def by (intro defn DEF_app1 [OF p])

lemma FUN_Memrel [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Memrel(A(e))]"
  by (rule FUN_comp1 [of Memrel], unfold Memrel_def, intro defn)

lemma FUN_pred [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. Order.pred(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of Order.pred], unfold Order.pred_def, intro defn)

lemma DEF_wf [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> DEF[\<lambda>e. wf(A(e))]"
  by (rule DEF_comp1 [of wf], unfold wf_def, intro defn)

lemma DEF_well_ord [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> DEF[\<lambda>e. well_ord(A(e), B(e))]"
  by (rule DEF_comp2 [of well_ord],
      unfold well_ord_def tot_ord_def part_ord_def irrefl_def trans_on_def linear_def wf_on_def, intro defn)

lemma DEF_first [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> DEF[\<lambda>e. first(A(e), B(e), C(e))]"
  by (rule DEF_comp3 [of first], unfold first_def, intro defn)

lemma FUN_rvimage [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. rvimage(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of rvimage], unfold rvimage_def, intro defn)

lemma FUN_rmult [defn]:
  "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. D(e)] \<Longrightarrow> FUN[\<lambda>e. rmult(A(e), B(e), C(e), D(e))]"
  by (rule FUN_comp4 [of rmult], unfold rmult_def, intro defn)

section \<open>Recursion\<close>

lemma FUN_lfp [defn]:
  assumes d: "FUN[\<lambda>e. D(e)]" and h: "FUN[\<lambda>e. H(hd(e), tl(e))]" shows "FUN[\<lambda>e. lfp(D(e), \<lambda>X. H(X,e))]"
  unfolding lfp_def by (intro defn FUN_app0 [OF d] FUN_app1 [OF h])

lemma FUN_nat [defn]: "FUN[\<lambda>e. nat]"
proof (rule FUN_I, rule DEF_cong)
  show "DEF[\<lambda>e. (0 \<in> hd(e) \<and> (\<forall>x\<in>hd(e). succ(x) \<in> hd(e))) \<and>
      (\<forall>z. 0 \<in> z \<and> (\<forall>x\<in>z. succ(x) \<in> z) \<longrightarrow> hd(e) \<subseteq> z)]" by (intro defn)
  fix e
  show "(0 \<in> hd(e) \<and> (\<forall>x\<in>hd(e). succ(x) \<in> hd(e))) \<and>
      (\<forall>z. 0 \<in> z \<and> (\<forall>x\<in>z. succ(x) \<in> z) \<longrightarrow> hd(e) \<subseteq> z) \<longleftrightarrow> hd(e) = nat" (is "?A(hd(e)) \<longleftrightarrow> _")
  proof
    assume h: "?A(hd(e))"
    have "n \<in> hd(e)" if "n \<in> nat" for n using that by (induct n rule: nat_induct) (use h in blast)+
    then have "nat \<subseteq> hd(e)" by blast
    moreover have "hd(e) \<subseteq> nat" using h [THEN conjunct2, THEN spec, of nat] by blast
    ultimately show "hd(e) = nat" by blast
  next
    have "nat \<subseteq> z" if z: "0 \<in> z \<and> (\<forall>x\<in>z. succ(x) \<in> z)" for z
    proof
      fix n assume "n \<in> nat" then show "n \<in> z" by (induct n rule: nat_induct) (use z in blast)+
    qed
    then have 1: "?A(nat)" by blast
    assume 2: "hd(e) = nat"
    show "?A(hd(e))" unfolding 2 by (rule 1)
  qed
qed

lemma FUN_trancl [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. A(e)^+]"
  by (rule FUN_comp1 [of trancl], unfold trancl_def rtrancl_def, intro defn)

lemma FUN_wfrec [defn]:
  assumes r: "FUN[\<lambda>e. R(e)]" and a: "FUN[\<lambda>e. A(e)]" and h: "FUN[\<lambda>e. H(hd(e), hd(tl(e)), tl(tl(e)))]"
  shows "FUN[\<lambda>e. wfrec(R(e), A(e), \<lambda>x f. H(x,f,e))]"
  unfolding wfrec_def wftrec_def the_recfun_def is_recfun_def
  by (intro defn FUN_app0 [OF r] FUN_app0 [OF a] FUN_app2 [OF h])

lemma FUN_wfrec_on [defn]:
  assumes b: "FUN[\<lambda>e. B(e)]" and r: "FUN[\<lambda>e. R(e)]" and a: "FUN[\<lambda>e. A(e)]"
    and h: "FUN[\<lambda>e. H(hd(e), hd(tl(e)), tl(tl(e)))]"
  shows "FUN[\<lambda>e. wfrec[B(e)](R(e), A(e), \<lambda>x f. H(x,f,e))]"
  unfolding wfrec_on_def by (intro defn FUN_app0 [OF b] FUN_app0 [OF r] FUN_app0 [OF a] FUN_app2 [OF h])

lemma FUN_nat_case [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), tl(e))]" and k: "FUN[\<lambda>e. K(e)]"
  shows "FUN[\<lambda>e. nat_case(A(e), \<lambda>x. B(x,e), K(e))]"
  unfolding nat_case_def by (intro defn FUN_app0 [OF a] FUN_app1 [OF b] FUN_app0 [OF k])

lemma FUN_nat_rec [defn]:
  assumes k: "FUN[\<lambda>e. K(e)]" and a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), hd(tl(e)), tl(tl(e)))]"
  shows "FUN[\<lambda>e. nat_rec(K(e), A(e), \<lambda>x r. B(x,r,e))]"
  unfolding nat_rec_def by (intro defn FUN_app0 [OF k] FUN_app0 [OF a] FUN_app2 [OF b])

lemma FUN_eclose [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. eclose(A(e))]"
  by (rule FUN_comp1 [of eclose], unfold eclose_def, intro defn)

lemma FUN_transrec [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and h: "FUN[\<lambda>e. H(hd(e), hd(tl(e)), tl(tl(e)))]"
  shows "FUN[\<lambda>e. transrec(A(e), \<lambda>x f. H(x,f,e))]"
  unfolding transrec_def by (intro defn FUN_app0 [OF a] FUN_app2 [OF h])

lemma FUN_rank [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. rank(A(e))]"
  by (rule FUN_comp1 [of rank], unfold rank_def, intro defn)

lemma FUN_Vfrom [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. Vfrom(A(e), B(e))]"
  by (rule FUN_comp2 [of Vfrom], unfold Vfrom_def, intro defn)

lemma FUN_univ [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. univ(A(e))]"
  by (rule FUN_comp1 [of univ], unfold univ_def, intro defn)

lemma FUN_Vrecursor [defn]:
  assumes h: "FUN[\<lambda>e. H(hd(e), hd(tl(e)), tl(tl(e)))]" and a: "FUN[\<lambda>e. A(e)]"
  shows "FUN[\<lambda>e. Vrecursor(\<lambda>r x. H(r,x,e), A(e))]"
  unfolding Vrecursor_def by (intro defn FUN_app0 [OF a] FUN_app2 [OF h])

lemma FUN_recursor [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and b: "FUN[\<lambda>e. B(hd(e), hd(tl(e)), tl(tl(e)))]" and k: "FUN[\<lambda>e. K(e)]"
  shows "FUN[\<lambda>e. recursor(A(e), \<lambda>x r. B(x,r,e), K(e))]"
  unfolding recursor_def by (intro defn FUN_app0 [OF k] FUN_app0 [OF a] FUN_app2 [OF b])

section \<open>Order types\<close>

lemma FUN_ordermap [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. ordermap(A(e), B(e))]"
  by (rule FUN_comp2 [of ordermap], unfold ordermap_def, intro defn)

lemma FUN_ordertype [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. ordertype(A(e), B(e))]"
  by (rule FUN_comp2 [of ordertype], unfold ordertype_def, intro defn)

lemma FUN_Inl [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Inl(A(e))]"
  by (rule FUN_comp1 [of Inl], unfold Inl_def, intro defn)

lemma FUN_Inr [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. Inr(A(e))]"
  by (rule FUN_comp1 [of Inr], unfold Inr_def, intro defn)

lemma FUN_sum [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) + B(e)]"
  by (rule FUN_comp2 [of "\<lambda>x y. x + y"], unfold sum_def, intro defn)

lemma FUN_oadd [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) ++ B(e)]"
  by (rule FUN_comp2 [of oadd], unfold oadd_def raw_oadd_def ordify_def radd_def, intro defn)

lemma FUN_csucc [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. csucc(A(e))]"
  by (rule FUN_comp1 [of csucc], unfold csucc_def Card_def cardinal_def, intro defn)

lemma FUN_measure [defn]:
  assumes a: "FUN[\<lambda>e. A(e)]" and f: "FUN[\<lambda>e. F(hd(e), tl(e))]" shows "FUN[\<lambda>e. measure(A(e), \<lambda>x. F(x,e))]"
  unfolding measure_def by (intro defn FUN_app0 [OF a] FUN_app1 [OF f])

lemma FUN_csquare_rel [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. csquare_rel(A(e))]"
  by (rule FUN_comp1 [of csquare_rel], unfold csquare_rel_def, intro defn)

section \<open>Lists, formulas and satisfaction\<close>

lemma FUN_cond [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. C(e)] \<Longrightarrow> FUN[\<lambda>e. cond(A(e), B(e), C(e))]"
  by (rule FUN_comp3 [of cond], unfold cond_def, intro defn)

lemma FUN_not [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. not(A(e))]"
  by (rule FUN_comp1 [of not], unfold Bool.not_def, intro defn)

lemma FUN_and [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) and B(e)]"
  by (rule FUN_comp2 [of "\<lambda>x y. x and y"], unfold Bool.and_def, intro defn)

lemma FUN_bool_of_o [defn]: assumes p: "DEF[\<lambda>e. P(e)]" shows "FUN[\<lambda>e. bool_of_o(P(e))]"
  unfolding bool_of_o_def by (intro defn DEF_app0 [OF p])

lemma FUN_case [defn]:
  assumes c: "FUN[\<lambda>e. C(hd(e), tl(e))]" and d: "FUN[\<lambda>e. D(hd(e), tl(e))]" and a: "FUN[\<lambda>e. A(e)]"
  shows "FUN[\<lambda>e. case(\<lambda>x. C(x,e), \<lambda>x. D(x,e), A(e))]"
  unfolding case_def by (intro defn FUN_app1 [OF c] FUN_app1 [OF d] FUN_app0 [OF a])

lemma FUN_Nil [defn]: "FUN[\<lambda>e. []]"
  unfolding list.con_defs by (intro defn)

lemma FUN_Cons [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. Cons(A(e), B(e))]"
  by (rule FUN_comp2 [of Cons], unfold list.con_defs, intro defn)

lemma FUN_list [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. list(A(e))]"
  by (rule FUN_comp1 [of list], unfold list.defs, intro defn)

lemma FUN_list_rec [defn]:
  assumes n: "FUN[\<lambda>e. N(e)]" and c: "FUN[\<lambda>e. C(hd(e), hd(tl(e)), hd(tl(tl(e))), tl(tl(tl(e))))]"
    and a: "FUN[\<lambda>e. A(e)]"
  shows "FUN[\<lambda>e. list_rec(N(e), \<lambda>a l r. C(a,l,r,e), A(e))]"
  unfolding list.list_rec_def list.list_case_def
  by (intro defn FUN_app0 [OF n] FUN_app3 [OF c] FUN_app0 [OF a])

lemma FUN_length [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. length(A(e))]"
  by (rule FUN_comp1 [of length], unfold length_list_def, intro defn)

lemma FUN_nth [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. nth(A(e), B(e))]"
  by (rule FUN_comp2 [of nth], unfold nth_def, intro defn)

lemma FUN_app [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) @ B(e)]"
  by (rule FUN_comp2 [of app], unfold app_list_def, intro defn)

lemma FUN_formula [defn]: "FUN[\<lambda>e. formula]"
  unfolding formula.defs formula.con_defs by (intro defn)

lemma FUN_satisfies [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. satisfies(A(e), B(e))]"
  by (rule FUN_comp2 [of satisfies],
      unfold satisfies_formula_def formula.formula_rec_def formula.formula_case_def, intro defn)

lemma FUN_enum [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. enum(A(e), B(e))]"
  by (rule FUN_comp2 [of enum],
      unfold enum_formula_def formula.formula_rec_def formula.formula_case_def, intro defn)

lemma FUN_rlist [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. rlist(A(e), B(e))]"
  by (rule FUN_comp2 [of rlist], unfold rlist.defs, intro defn)

section \<open>Arithmetic and iteration\<close>

lemma FUN_natify [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. natify(A(e))]"
  by (rule FUN_comp1 [of natify], unfold natify_def Arith.pred_def, intro defn)

lemma FUN_add [defn]: "FUN[\<lambda>e. A(e)] \<Longrightarrow> FUN[\<lambda>e. B(e)] \<Longrightarrow> FUN[\<lambda>e. A(e) #+ B(e)]"
  by (rule FUN_comp2 [of "\<lambda>x y. x #+ y"], unfold add_def raw_add_nat_def, intro defn)

lemma FUN_iterates [defn]:
  assumes f: "FUN[\<lambda>e. F(hd(e), tl(e))]" and n: "FUN[\<lambda>e. N(e)]" and a: "FUN[\<lambda>e. A(e)]"
  shows "FUN[\<lambda>e. (\<lambda>x. F(x,e))^(N(e)) (A(e))]"
  unfolding iterates_nat_def by (intro defn FUN_app1 [OF f] FUN_app0 [OF n] FUN_app0 [OF a])

end
