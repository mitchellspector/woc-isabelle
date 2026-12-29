theory Relative_SVC
  imports Relative_Parameters Relative_Sequences
begin

section \<open>Proposition 6.3 by the argument of the paper\<close>

text \<open>In the ground locale V is the inner model of application. No choice
  principle is needed in the surrounding universe. Baire space agrees
  because every external function from \<omega> to \<omega> belongs to V.\<close>

context ground
begin

lemma relative_entry:
  assumes q: "V(\<langle>\<langle>X,f\<rangle>,x\<rangle>)" and a: "Ord(a)" and j: "Ord(j)"
  shows "ROD(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>,f`\<langle>a,x\<rangle>`j)"
proof -
  let ?q = "\<langle>\<langle>X,f\<rangle>,x\<rangle>"
  interpret Q: amenable V "ROD(V,?q)" by (rule ROD_amenable [OF q])
  have "ROD(V,?q,snd(fst(?q))`\<langle>a,snd(?q)\<rangle>`j)"
    by (rule Q.N_by, intro Q.FN_const [OF ROD_param [OF q]] Q.FN_const [OF ROD_Ord [OF q a]]
      Q.FN_const [OF ROD_Ord [OF q j]] closure)
  then show ?thesis by simp
qed

text \<open>Fix F and p before enumerating the family. A single catalogue row
  recovers the list of representatives, including all first occurrences.\<close>

lemma relative_common_parameter:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> V(g)" and w: "WOC_in(V)" and X: "V(X)"
    and e: "Ord(e)" and f: "V(f)"
    and onto: "f \<in> surj(e \<times> X,{h\<in>svc_sequences(X \<times> (\<omega> \<rightarrow> \<omega>)). V(h)})"
  shows "\<exists>x\<in>X. \<forall>A\<in>RFamily(V,\<langle>X,f\<rangle>,X). \<exists>z\<in>A. ROD(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>,z)"
proof -
  let ?p = "\<langle>X,f\<rangle>"
  let ?A = "RFamily(V,?p,X)" and ?Z = "X \<times> (\<omega> \<rightarrow> \<omega>)"
  have p: "V(?p)" by (rule N_pair [OF X f])
  have B: "V(\<omega> \<rightarrow> \<omega>)" by (rule K_baire [OF same])
  have va: "V(?A)" unfolding RFamily_def
    by (rule N_by, intro FN_const [OF X] FN_const [OF B] FN_const [OF p] closure)
  have vr: "V(ROrder(V,?p,?A))" by (rule N_by, rule FN_ROrder [OF FN_const [OF p] FN_const [OF va]])
  have wo: "well_ord(?A,ROrder(V,?p,?A))" by (rule ROrder_wo) (simp add: RFamily_def)
  have ne: "S \<noteq> 0" and sub: "S \<subseteq> ?Z" if "S \<in> ?A" for S using that unfolding RFamily_def by auto
  from relative_hits_list [OF w va vr wo ne sub] obtain h i where
    h: "h \<in> {h\<in>svc_sequences(?Z). V(h)}" and i: "Ord(i)" and hit: "\<forall>S\<in>?A. \<exists>j\<in>i. h`j \<in> S" by blast
  from onto h obtain z where z: "z \<in> e \<times> X" "f`z = h" unfolding surj_def by blast
  from z(1) obtain a x where a: "a \<in> e" and x: "x \<in> X" and eq: "z = \<langle>a,x\<rangle>" by blast
  have q: "V(\<langle>?p,x\<rangle>)" by (rule N_pair [OF p mem_N [OF x X]])
  show ?thesis
  proof (intro bexI [OF _ x] ballI)
    fix S assume "S \<in> ?A"
    with hit obtain j where j: "j \<in> i" "h`j \<in> S" by blast
    have "ROD(V,\<langle>?p,x\<rangle>,f`\<langle>a,x\<rangle>`j)"
      by (rule relative_entry [OF q Ord_in_Ord [OF e a] Ord_in_Ord [OF i j(1)]])
    then show "\<exists>z\<in>S. ROD(V,\<langle>?p,x\<rangle>,z)" unfolding z(2) [unfolded eq] using j(2) by blast
  qed
qed

theorem relative_OD_witness:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> V(g)" and X: "V(X)" and w: "WOC_in(V)" and svc: "SVC_in(V,X)"
  shows "\<exists>e f. Ord(e) \<and> V(f) \<and> f \<in> surj(e \<times> X,{h\<in>svc_sequences(X \<times> (\<omega> \<rightarrow> \<omega>)). V(h)}) \<and>
    (\<exists>x\<in>X. order_witness_in(V,RReals(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>),ROrder(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>,RReals(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>))) \<and>
      baire_unbounded_in(V,RReals(V,\<langle>\<langle>X,f\<rangle>,x\<rangle>)))"
proof -
  have B: "V(\<omega> \<rightarrow> \<omega>)" by (rule K_baire [OF same])
  from relative_catalogue [OF svc X B] obtain e f where e: "Ord(e)" and f: "V(f)"
    and onto: "f \<in> surj(e \<times> X,{h\<in>svc_sequences(X \<times> (\<omega> \<rightarrow> \<omega>)). V(h)})" by blast
  let ?p = "\<langle>X,f\<rangle>"
  from relative_common_parameter [OF same w X e f onto] obtain x where x: "x \<in> X"
    and meets: "\<forall>A\<in>RFamily(V,?p,X). \<exists>z\<in>A. ROD(V,\<langle>?p,x\<rangle>,z)" by blast
  have p: "V(?p)" by (rule N_pair [OF X f])
  interpret P: amenable V "ROD(V,?p)" by (rule ROD_amenable [OF p])
  have "ROD(V,?p,fst(?p))" by (rule P.N_by, rule P.FN_fst, rule P.FN_const [OF ROD_param [OF p]])
  then have px: "ROD(V,?p,X)" by simp
  let ?q = "\<langle>?p,x\<rangle>" and ?Y = "RReals(V,\<langle>?p,x\<rangle>)"
  have q: "V(?q)" by (rule N_pair [OF p mem_N [OF x X]])
  have y: "V(?Y)" unfolding RReals_def
    by (rule N_by, intro FN_const [OF q] FN_const [OF B] closure)
  have r: "V(ROrder(V,?q,?Y))" by (rule N_by, rule FN_ROrder [OF FN_const [OF q] FN_const [OF y]])
  have wo: "well_ord(?Y,ROrder(V,?q,?Y))" by (rule ROrder_wo) (simp add: RReals_def)
  have ow: "order_witness_in(V,?Y,ROrder(V,?q,?Y))"
    unfolding order_witness_in_iff [OF inner] by (intro conjI y r wo)
  have hits: "\<forall>A\<in>RFamily(V,?p,X). \<exists>z\<in>A. ROD2(V,?p,x,z)"
    using meets unfolding ROD_pair_iff .
  have u: "unbounded_family(?Y)" unfolding RReals_two_parameters
    by (rule Proposition_4_2_two [OF same p px x hits])
  have ub: "baire_unbounded_in(V,?Y)" using y u same unfolding baire_unbounded_in_def unbounded_family_def by blast
  show ?thesis by (intro exI [of _ e] exI [of _ f] conjI e f onto bexI [OF _ x] ow ub)
qed

end

theorem Proposition_6_3_in:
  assumes m: "inner_model(N)" and same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> N(g)"
    and x: "N(X)" and w: "WOC_in(N)" and svc: "SVC_in(N,X)"
  shows "\<exists>F R. order_witness_in(N,F,R) \<and> baire_unbounded_in(N,F)"
proof -
  interpret ground N using m by unfold_locales
  from relative_OD_witness [OF same x w svc] show ?thesis by blast
qed

end
