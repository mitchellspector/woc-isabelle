theory Common_Ground
  imports Ground_Transfer Ground_DC Ground_Bounds Ground_SVC
begin

section \<open>The second assertion of Theorem C with one ground V\<close>

text \<open>The ambient universe may be larger than V. The variables X, N
  and H are evaluated from that one V. The forcing is the poset of
  finite partial maps from \<omega> to X, ordered by extension. The system
  is chosen before the universal quantification over generic filters.\<close>

abbreviation ground_X :: "[(i\<Rightarrow>o),i] \<Rightarrow> i"
  where "ground_X(V,g) \<equiv> Seg(V,succ(g ++ omega1_in(V)))"

abbreviation ground_N :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> o"
  where "ground_N(V,X) \<equiv> Adjoin(HOD_in(V),X)"

abbreviation ground_conclusions :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> o"
  where "ground_conclusions(V,X,a) \<equiv>
    inner_model(ground_N(V,X)) \<and> (\<forall>z. ground_N(V,X,z) \<longrightarrow> V(z)) \<and>
    ground_N(V,X,X) \<and> ground_N(V,X,a) \<and>
    (\<forall>f\<in>\<omega>\<rightarrow>\<omega>. ground_N(V,X,f) \<longleftrightarrow> V(f)) \<and> WOC_in(ground_N(V,X)) \<and> SVC_in(ground_N(V,X),X)"

abbreviation ground_presentation :: "[(i\<Rightarrow>o),i] \<Rightarrow> o"
  where "ground_presentation(V,X) \<equiv>
    V(Fn(X)) \<and> V(Fn_order(X)) \<and> forcing_notion(Fn(X),Fn_order(X),0) \<and>
    (\<exists>P leq top Gr Fl. symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
      (\<forall>K. generic_over(V,Fn(X),Fn_order(X),K) \<longrightarrow>
        (\<exists>I. Extension(V,Fn(X),K,I) \<and> generic_over(HOD_in(V),P,leq,I) \<and>
          (\<forall>z. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,z) \<longleftrightarrow> ground_N(V,X,z)))))"

context ground
begin

lemma ground_large:
  assumes a: "V(a)"
  shows "\<exists>g. omega1_in(V) \<le> g \<and> a \<in> ground_X(V,g)"
proof -
  let ?g = "omega1_in(V) \<union> rank(a)"
  have o: "Ord(?g)" using omega1_Ord by simp
  have "rank(a) \<le> ?g" using omega1_Ord by (intro Un_upper2_le) simp_all
  also have "?g \<le> ?g ++ omega1_in(V)" using o by (rule oadd_le_self)
  finally have "rank(a) < succ(?g ++ omega1_in(V))" .
  then have "a \<in> ground_X(V,?g)" unfolding Seg_def using a VsetI by blast
  moreover have "omega1_in(V) \<le> ?g" using omega1_Ord by (intro Un_upper1_le) simp_all
  ultimately show ?thesis by blast
qed

lemma ground_Adjoin_subset:
  assumes x: "V(X)" and z: "ground_N(V,X,z)"
  shows "V(z)"
  by (rule Adjoin_least [OF HOD_inner_model inner HOD_V x z])

lemma ground_transfer_HOD:
  assumes w: "WOC_in(V)" and g: "omega1_in(V) \<le> g" and a: "a \<in> ground_X(V,g)"
  shows "ground_conclusions(V,ground_X(V,g),a)"
proof -
  let ?X = "ground_X(V,g)" and ?N = "ground_N(V,ground_X(V,g))"
  interpret Sg: ground_segment V "omega1_in(V)" g by unfold_locales (rule omega1_Limit, rule g)
  have m: "inner_model(?N)" by (rule Adjoin_inner_model [OF HOD_inner_model])
  interpret M: inner ?N using m by unfold_locales
  have nx: "?N(?X)" by (rule Adjoin_new)
  have nv: "V(z)" if "?N(z)" for z by (rule ground_Adjoin_subset [OF Sg.V_X that])
  have na: "?N(a)" by (rule M.mem_N [OF a nx])
  have real: "?N(f) \<longleftrightarrow> V(f)" if ft: "f \<in> \<omega>\<rightarrow>\<omega>" for f
  proof
    assume "?N(f)" then show "V(f)" by (rule nv)
  next
    assume v: "V(f)"
    have "\<omega> \<le> omega1_in(V)" by (rule omega1_nat)
    also have "omega1_in(V) \<le> g" by (rule g)
    also have "g \<le> g ++ omega1_in(V)" by (rule oadd_le_self [OF Sg.go])
    finally have "\<omega> \<le> g ++ omega1_in(V)" .
    then have hi: "Vset(\<omega>) \<subseteq> Vset(g ++ omega1_in(V))" by (intro Vfrom_mono subset_refl le_imp_subset)
    have "f \<subseteq> Vset(\<omega>)"
    proof
      fix z assume "z \<in> f"
      with fun_is_rel [OF ft] obtain m n where z: "z=\<langle>m,n\<rangle>" "m\<in>\<omega>" "n\<in>\<omega>" by blast
      have "m\<in>Vset(\<omega>)" "n\<in>Vset(\<omega>)" using z(2,3) ordinals_in_Vset [OF Ord_nat] by blast+
      then show "z\<in>Vset(\<omega>)" unfolding z(1) using Limit_nat by (rule Pair_in_VLimit)
    qed
    then have "f\<in>?X" unfolding Sg.X_iff using v hi by blast
    then show "?N(f)" by (rule M.mem_N [OF _ nx])
  qed
  have svc: "SVC_in(?N,?X)" by (rule ground_SVC [OF Sg.dl])
  have wf: "wf(gless(U,omega1_in(V),A))"
    if "V(U)" "V(A)" "unbounded_in(omega1_in(V),A)" for U A
    by (rule ground_gless_wf [OF w ground_wf [OF w] that])
  have wn: "WOC_in(?N)" by (rule Sg.ground_transfer [OF w m nv nx wf svc])
  show ?thesis by (intro conjI m allI impI nv nx na ballI real wn svc)
qed

text \<open>For X equal to the entire segment, a V-generic K is already
  generic for the same poset over N. Use the individual case of \<section>7.
  An N-name for the witnessing filter is also a V-name.\<close>

lemma ground_symmetric:
  assumes d: "Ord(d)" "0 < d"
  shows "ground_presentation(V,Seg(V,d))"
proof -
  interpret U: uniform V d using d by unfold_locales (auto dest: ltD)
  let ?X = "Seg(V,d)"
  have vx: "V(?X)" by (rule N_Seg [OF d(1)])
  have vr: "V(Fn(?X))" "V(Fn_order(?X))" by (rule N_by, intro closure FN_const [OF vx])+
  have x: "?X \<in> U.Grounds"
  proof -
    have "0 \<in> ?X" using U.GroundsD(2) [OF U.Grounds_1] by blast
    moreover have "Transset(?X)" using V_trans by (rule Seg_Transset)
    moreover have "?X \<subseteq> Vset(d)" unfolding Seg_def by blast
    ultimately show ?thesis unfolding U.Grounds_iff using vx by blast
  qed
  have pres: "\<exists>I. Extension(V,Fn(?X),K,I) \<and> generic_over(HOD_in(V),U.Q,U.Q_leq,I) \<and>
      (\<forall>z. Symmetric_extension(HOD_in(V),U.Q,U.Gp,U.Flt,I,z) \<longleftrightarrow> ground_N(V,?X,z))"
      if K: "generic_over(V,Fn(?X),Fn_order(?X),K)" for K
  proof -
    have n: "generic_over(ground_N(V,?X),Fn(?X),Fn_order(?X),K)"
      by (rule generic_mono [OF K ground_Adjoin_subset [OF vx]])
    note wit = U.individual [OF x n]
    have "Extension(ground_N(V,?X),Fn(?X),K,U.filter_for(?X,K))"
      using wit unfolding witnesses_def by blast
    then have "Extension(V,Fn(?X),K,U.filter_for(?X,K))"
      unfolding Extension_def using ground_Adjoin_subset [OF vx] by blast
    with wit show ?thesis unfolding witnesses_def by blast
  qed
  show ?thesis
    by (intro conjI vr Fn_notion, rule exI [of _ U.Q], rule exI [of _ U.Q_leq],
        rule exI [of _ U.C_top], rule exI [of _ U.Gp], rule exI [of _ U.Flt],
        intro conjI U.Q_system allI impI pres)
qed

end

theorem Theorem_C_common_ground:
  assumes m: "inner_model(V)" and w: "WOC_in(V)" and g: "omega1_in(V) \<le> g"
    and a: "a \<in> ground_X(V,g)"
  shows "ground_conclusions(V,ground_X(V,g),a) \<and> ground_presentation(V,ground_X(V,g))"
proof -
  interpret ground V using m by unfold_locales
  have o: "Ord(succ(g ++ omega1_in(V)))" using le_Ord2 [OF g] omega1_Ord by simp
  show ?thesis by (rule conjI [OF ground_transfer_HOD [OF w g a] ground_symmetric [OF o]],
    rule Ord_0_lt [OF o]) simp
qed

theorem Theorem_C_for_every_ground_set:
  assumes m: "inner_model(V)" and w: "WOC_in(V)" and a: "V(a)"
  shows "\<exists>g. omega1_in(V) \<le> g \<and> a \<in> ground_X(V,g) \<and>
    ground_conclusions(V,ground_X(V,g),a) \<and> ground_presentation(V,ground_X(V,g))"
proof -
  interpret ground V using m by unfold_locales
  from ground_large [OF a] obtain g where g: "omega1_in(V) \<le> g" "a \<in> ground_X(V,g)" by blast
  show ?thesis by (rule exI [of _ g], rule conjI [OF g(1)], rule conjI [OF g(2) Theorem_C_common_ground [OF m w g]])
qed

text \<open>A separate existence result under an external countability
  hypothesis. It is not needed by the preceding theorems.\<close>

theorem Theorem_C_countable_case:
  assumes m: "inner_model(V)" and w: "WOC_in(V)" and g: "omega1_in(V) \<le> g"
    and a: "a \<in> ground_X(V,g)" and x: "X=ground_X(V,g)"
    and cnt: "h \<in> inj({D\<in>Pow(Fn(X)). V(D)},\<omega>)"
  shows "ground_conclusions(V,X,a) \<and>
    (\<exists>P leq top Gr Fl K I. symmetric_system_in(HOD_in(V),P,leq,top,Gr,Fl) \<and>
      generic_over(V,Fn(X),Fn_order(X),K) \<and> Extension(V,Fn(X),K,I) \<and>
      generic_over(HOD_in(V),P,leq,I) \<and>
      (\<forall>z. Symmetric_extension(HOD_in(V),P,Gr,Fl,I,z) \<longleftrightarrow> ground_N(V,X,z)))"
proof -
  have both: "ground_conclusions(V,X,a) \<and> ground_presentation(V,X)"
    unfolding x by (rule Theorem_C_common_ground [OF m w g a])
  have v: "V(Fn(X))" using both by (rule conjunct2 [THEN conjunct1])
  from generic_filters_exist [OF m v Fn_notion Fn_0 cnt] obtain K where
    kk: "generic_over(V,Fn(X),Fn_order(X),K)" by blast
  show ?thesis by (rule conjI [OF conjunct1 [OF both]]) (use kk conjunct2 [OF both] in blast)
qed

end
