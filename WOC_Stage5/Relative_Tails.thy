theory Relative_Tails
  imports Relative_Codes Relative_Branch
begin

section \<open>Proposition 4.2 for an inner model with all the reals\<close>

text \<open>Adapted from Opus's Section_4. V denotes the inner model throughout
  this theory. The two designated parameters are packed as an ordered
  pair. Membership in the internal power set is shown explicitly.\<close>

definition RFamily :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "RFamily(V,p,X) \<equiv> {A\<in>{A\<in>Pow(X \<times> (\<omega> \<rightarrow> \<omega>)). V(A)}. A \<noteq> 0 \<and> ROD(V,p,A)}"

definition RReals :: "[(i\<Rightarrow>o),i] \<Rightarrow> i"
  where "RReals(V,q) \<equiv> {f\<in>\<omega> \<rightarrow> \<omega>. ROD(V,q,f)}"

context ground
begin

theorem Proposition_4_2_in:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> V(g)" and vp: "V(p)"
    and X: "ROD(V,p,X)" and x: "x \<in> X"
    and meets: "\<forall>A\<in>RFamily(V,p,X). \<exists>z\<in>A. ROD(V,\<langle>p,x\<rangle>,z)"
  shows "unbounded_family(RReals(V,\<langle>p,x\<rangle>))"
proof (rule ccontr)
  assume "\<not> unbounded_family(RReals(V,\<langle>p,x\<rangle>))"
  then obtain d where d: "d \<in> \<omega> \<rightarrow> \<omega>" "\<forall>f\<in>RReals(V,\<langle>p,x\<rangle>). f \<le>\<^sup>* d"
    unfolding unbounded_family_def RReals_def by blast
  define C where "C \<equiv> {u\<in>X. \<forall>A\<in>RFamily(V,p,X). \<exists>z\<in>A. ROD(V,\<langle>p,u\<rangle>,z)}"
  define D where "D \<equiv> {z \<in> C \<times> (\<omega> \<rightarrow> \<omega>). \<forall>f\<in>RReals(V,\<langle>p,fst(z)\<rangle>). f \<le>\<^sup>* snd(z)}"
  interpret P: amenable V "ROD(V,p)" by (rule ROD_amenable [OF vp])
  have pp: "ROD(V,p,p)" by (rule ROD_param [OF vp])
  have pb: "ROD(V,p,\<omega> \<rightarrow> \<omega>)" by (rule P.K_baire [OF same])
  have pa: "ROD(V,p,RFamily(V,p,X))" unfolding RFamily_def
    by (rule P.N_by, intro closure P.FN_const [OF X] P.FN_const [OF pp] P.FN_const [OF pb])
  have C: "ROD(V,p,C)" unfolding C_def
    by (rule P.N_by, intro closure P.FN_const [OF X] P.FN_const [OF pa] P.FN_const [OF pp])
  have D: "ROD(V,p,D)" unfolding D_def RReals_def eventually_le_def
    by (rule P.N_by, intro closure P.FN_const [OF C] P.FN_const [OF pb] P.FN_const [OF pp])
  have VD: "V(D)" by (rule ROD_V [OF D])
  have xC: "x \<in> C" using x meets by (simp add: C_def)
  have "\<langle>x,d\<rangle> \<in> D" using xC d by (simp add: D_def)
  moreover have DZ: "D \<subseteq> C \<times> (\<omega> \<rightarrow> \<omega>)" and CX: "C \<subseteq> X" by (auto simp: D_def C_def)
  ultimately have DF: "D \<in> RFamily(V,p,X)" unfolding RFamily_def using D VD by blast

  txt \<open>The least pair in \<open>D\<close> relative to \<open>p,u\<close>, the points \<open>x_0 = u\<close>, \<open>(x_(n+1), d_n) = F(x_n)\<close>, and the
    sequence \<open>y = (d_0, d_1, \<dots>)\<close>\<close>
  define F where "F \<equiv> \<lambda>u. RLeast(V,\<langle>p,u\<rangle>,D)"
  define pt where "pt \<equiv> \<lambda>u n. (\<lambda>v. fst(F(v)))^n (u)"
  define y where "y \<equiv> \<lambda>u. \<lambda>n\<in>\<omega>. snd(F(pt(u,n)))"
  have F: "F(u) \<in> D" if u: "u \<in> C" for u
  proof -
    from u DF obtain z where "z \<in> D" "ROD(V,\<langle>p,u\<rangle>,z)" unfolding C_def by blast
    then show ?thesis unfolding F_def by (rule RLeast_mem(1))
  qed
  have F1: "fst(F(u)) \<in> C" "snd(F(u)) \<in> \<omega> \<rightarrow> \<omega>" if "u \<in> C" for u
    using subsetD [OF DZ F [OF that]] by auto
  have pt0: "pt(u,0) = u" and ptS: "pt(u,succ(n)) = fst(F(pt(u,n)))" for u n by (simp_all add: pt_def)
  have ptC: "pt(u,n) \<in> C" if u: "u \<in> C" and n: "n \<in> \<omega>" for u n
    using n by (induct n rule: nat_induct) (simp_all add: pt0 ptS u F1(1))
  have y_type: "y(u) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" if u: "u \<in> C" for u
    unfolding y_def by (rule lam_type) (rule F1(2) [OF ptC [OF u]])
  have pts: "pt(pt(u,n),i) = pt(u, n #+ i)" if "n \<in> \<omega>" "i \<in> \<omega>" for u n i
    using that(2) by (induct i rule: nat_induct) (simp_all add: pt0 ptS that(1))

  txt \<open>Starting the recursion at a later point gives a tail of the same sequence.\<close>
  have tails: "y(pt(u,n)) = sh^n (y(u))" if u: "u \<in> C" and n: "n \<in> \<omega>" for u n
  proof (rule fun_extension)
    show "y(pt(u,n)) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using ptC [OF u n] by (rule y_type)
    show "sh^n (y(u)) \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>)" using n y_type [OF u] by (rule sh_iter_type)
    fix i assume i: "i \<in> \<omega>"
    have "(sh^n (y(u)))`i = y(u)`(n #+ i)" using sh_iter_apply [OF n] i by (rule bspec)
    then show "y(pt(u,n))`i = (sh^n (y(u)))`i" using i by (simp add: y_def pts [OF n i])
  qed

  txt \<open>The uniform selector and the complete orbit are available in the
    appropriate OD classes. No arbitrary sequence of choices is used.\<close>
  have selector: "ROD(V,p,\<lambda>u\<in>C. F(u))" unfolding F_def
    by (rule P.N_by, intro closure P.FN_const [OF C] P.FN_const [OF D] P.FN_const [OF pp])
  have qV: "V(\<langle>p,u\<rangle>)" if u: "u \<in> C" for u by (rule N_pair [OF vp mem_N [OF u ROD_V [OF C]]])
  have y_OD: "ROD(V,\<langle>p,u\<rangle>,y(u))" if u: "u \<in> C" for u
  proof -
    let ?q = "\<langle>p,u\<rangle>"
    interpret Q: amenable V "ROD(V,?q)" by (rule ROD_amenable [OF qV [OF u]])
    have qq: "ROD(V,?q,?q)" by (rule ROD_param [OF qV [OF u]])
    have "ROD(V,?q,fst(?q))" "ROD(V,?q,snd(?q))"
      by (rule Q.N_by, intro closure Q.FN_const [OF qq])+
    then have qp: "ROD(V,?q,p)" and qu: "ROD(V,?q,u)" by simp_all
    have qF: "ROD(V,?q,\<lambda>v\<in>C. F(v))" by (rule ROD_trans [OF qV [OF u] qp selector])
    let ?G = "\<lambda>v\<in>C. F(v)"
    have eq: "(\<lambda>v. fst(?G`v))^n (u) = pt(u,n)" if "n \<in> \<omega>" for n
      using that by (induct n rule: nat_induct) (simp_all add: pt0 ptS ptC [OF u])
    have orbit: "ROD(V,?q,\<lambda>n\<in>\<omega>. (\<lambda>v. fst(?G`v))^n (u))"
      by (rule Q.N_by, rule Q.FN_iterates [of "\<lambda>v e. fst(?G`v)", OF _ Q.FN_const [OF qu]], intro Q.FN_const [OF qF] closure)
    let ?h = "\<lambda>n\<in>\<omega>. (\<lambda>v. fst(?G`v))^n (u)"
    have y_eq: "y(u) = (\<lambda>n\<in>\<omega>. snd(?G`(?h`n)))"
      unfolding y_def by (rule lam_cong [OF refl]) (simp only: beta eq ptC [OF u])
    show ?thesis unfolding y_eq by (rule Q.N_by, intro Q.FN_const [OF qF] Q.FN_const [OF orbit] closure)
  qed
  let ?t = "\<lambda>u. tail_code(cantor_map,y(u),0)"
  have t_type: "?t(u) \<in> \<omega> \<rightarrow> \<omega>" if "u \<in> C" for u using cantor_map_bij y_type [OF that] by (rule tail_code_type)

  txt \<open>Apply Lemma 4.1 externally to the actual orbit, supplying the
    required branch for every external recursive tree. The tree and its
    leftmost branch are obtained in the parameterized OD class.\<close>
  have branch: "tree_branch(T) \<in> RReals(V,\<langle>p,u\<rangle>)"
      "\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. tree_branch(T)`i) \<in> T"
      if u: "u \<in> C" and T: "recursive_tree(?t(u),T)" "ill_founded(T)" for u T
  proof -
    interpret Q: amenable V "ROD(V,\<langle>p,u\<rangle>)" by (rule ROD_amenable [OF qV [OF u]])
    have tree: "tree_on_omega(T)" using T(1) unfolding recursive_tree_def by blast
    from ill_founded_iff_branch [OF tree] T(2) obtain b where
      b: "b \<in> \<omega> \<rightarrow> \<omega>" "\<forall>k\<in>\<omega>. seg(b,k) \<in> T" unfolding seg_def by blast
    have "ROD(V,\<langle>p,u\<rangle>,tree_branch(T))" by (rule Q.K_recursive_tree_branch
      [OF Q.K_baire [OF same] Q.K_tail_code [OF y_OD [OF u]] t_type [OF u] T(1)])
    then show "tree_branch(T) \<in> RReals(V,\<langle>p,u\<rangle>)" unfolding RReals_def using tree_branch(1) [OF b] by blast
    show "\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. tree_branch(T)`i) \<in> T" using tree_branch(2) [OF b] unfolding seg_def by blast
  qed
  have "\<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(cantor_map,y(x),succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
      (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* y(x)`n)"
  proof (intro ballI allI impI, elim conjE)
    fix n T assume n: "n \<in> \<omega>" and T: "recursive_tree(tail_code(cantor_map,y(x),succ(n)),T)" "ill_founded(T)"
    let ?u = "pt(x,succ(n))"
    have u: "?u \<in> C" by (rule ptC [OF xC nat_succI [OF n]])
    have "tail_code(cantor_map,y(x),succ(n)) = ?t(?u)"
      unfolding tails [OF xC nat_succI [OF n]] by (rule tail_code_shift [OF cantor_map_bij nat_succI [OF n]])
    with T(1) have T1: "recursive_tree(?t(?u),T)" by simp
    have "F(pt(x,n)) \<in> D" using ptC [OF xC n] by (rule F)
    then have "\<forall>f\<in>RReals(V,\<langle>p,?u\<rangle>). f \<le>\<^sup>* snd(F(pt(x,n)))" unfolding ptS by (simp add: D_def)
    then have "tree_branch(T) \<le>\<^sup>* snd(F(pt(x,n)))" using branch(1) [OF u T1 T(2)] by (rule bspec)
    then have "tree_branch(T) \<le>\<^sup>* y(x)`n" using n by (simp add: y_def)
    then show "\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* y(x)`n"
      using branch [OF u T1 T(2)] unfolding RReals_def by blast
  qed
  with y_type [OF xC] have "\<exists>d \<in> \<omega> \<rightarrow> (\<omega> \<rightarrow> \<omega>). \<forall>n\<in>\<omega>. \<forall>T. recursive_tree(tail_code(cantor_map,d,succ(n)),T) \<and> ill_founded(T) \<longrightarrow>
      (\<exists>b \<in> \<omega> \<rightarrow> \<omega>. (\<forall>k\<in>\<omega>. (\<lambda>i\<in>k. b`i) \<in> T) \<and> b \<le>\<^sup>* d`n)" by (rule bexI [rotated])
  with Lemma_4_1 [OF cantor_map_bij cantor_map_recursive] show False ..
qed

end
end
