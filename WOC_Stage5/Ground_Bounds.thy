theory Ground_Bounds
  imports Ground_Omega Ground_Ranks
begin

section \<open>Well-foundedness from the ground model's bounds\<close>

text \<open>Adapt the threshold proof of wf_less_mod in Corollary_5_6.
  The test for well-foundedness needs to consider only descending
  sequences in V. Their sequences of least thresholds also belong to V,
  so the bound needed here is precisely the internal one.\<close>

context ground
begin

lemma ground_gless_wf:
  assumes w: "WOC_in(V)"
    and test: "\<And>r. V(r) \<Longrightarrow>
      (\<And>h. V(h) \<Longrightarrow> h \<in> nat \<rightarrow> field(r) \<Longrightarrow>
        (\<forall>n\<in>nat. \<langle>h`succ(n),h`n\<rangle> \<in> r) \<Longrightarrow> False) \<Longrightarrow> wf(r)"
    and u: "V(U)" and va: "V(A)" and A: "unbounded_in(omega1_in(V),A)"
  shows "wf(gless(U,omega1_in(V),A))"
proof (rule test)
  let ?kappa = "omega1_in(V)"
  have vk: "V(?kappa)" by (rule N_Ord [OF omega1_Ord])
  show "V(gless(U,?kappa,A))" unfolding gless_def
    by (rule N_by, intro closure FN_const [OF u] FN_const [OF va] FN_const [OF vk])
  fix f assume vf: "V(f)" and "f \<in> nat \<rightarrow> field(gless(U,?kappa,A))"
    and desc: "\<forall>n\<in>nat. \<langle>f`succ(n),f`n\<rangle> \<in> gless(U,?kappa,A)"
  let ?P = "\<lambda>n j. j \<in> ?kappa \<and> (\<forall>i\<in>A. j \<le> i \<longrightarrow> f`succ(n)`i < f`n`i)"
  let ?J = "\<lambda>n\<in>\<omega>. \<mu> j. ?P(n,j)"
  have J: "?P(n, ?J`n)" if n: "n \<in> \<omega>" for n
  proof -
    from desc n have "\<langle>f`succ(n), f`n\<rangle> \<in> gless(U,?kappa,A)" ..
    from glessD(3) [OF this] obtain j where j: "?P(n,j)" by blast
    then have "Ord(j)" using Ord_in_Ord [OF omega1_Ord] by blast
    with j have "?P(n, \<mu> j. ?P(n,j))" by (rule LeastI [where P = "\<lambda>j. ?P(n,j)"])
    then show ?thesis using n by simp
  qed
  have vj: "V(?J)" by (rule N_by, intro closure FN_const [OF vk] FN_const [OF va] FN_const [OF vf])
  have "?J \<in> \<omega> \<rightarrow> ?kappa" by (rule lam_type) (use J in simp)
  from omega1_bounded [OF w vj this] obtain k where k: "k \<in> ?kappa" and Jk: "\<forall>n\<in>\<omega>. ?J`n \<le> k" ..
  from A k obtain i where i: "i \<in> A" and ki: "k \<le> i" unfolding unbounded_in_def by blast
  have down: "f`succ(n)`i < f`n`i" if n: "n \<in> \<omega>" for n
  proof -
    have "?J`n \<le> i" using bspec [OF Jk n] ki by (rule le_trans)
    then show ?thesis using J [OF n] i by blast
  qed
  let ?m = "\<mu> a. \<exists>n\<in>\<omega>. a = f`n`i"
  have "\<exists>n\<in>\<omega>. f`0`i = f`n`i" using nat_0I by blast
  moreover have "Ord(f`0`i)" using down [OF nat_0I] by (rule lt_Ord2)
  ultimately have "\<exists>n\<in>\<omega>. ?m = f`n`i" by (rule LeastI [where P = "\<lambda>a. \<exists>n\<in>\<omega>. a = f`n`i"])
  then obtain n where n: "n \<in> \<omega>" and m: "?m = f`n`i" ..
  have "\<exists>k\<in>\<omega>. f`succ(n)`i = f`k`i" using n by blast
  moreover have "f`succ(n)`i < ?m" unfolding m using n by (rule down)
  ultimately show False by (rule less_LeastE [where P = "\<lambda>a. \<exists>n\<in>\<omega>. a = f`n`i"])
qed

end
end
