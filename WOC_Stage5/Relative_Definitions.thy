theory Relative_Definitions
  imports Relative_OD
begin

section \<open>Definition codes in the inner model\<close>

text \<open>Use the formula enumeration and length-lexicographic ordering of
  ordinal lists from Ordinal_Definability. The order is absolute. Evaluation
  uses the rank segment of N. The rank in the code lookup totalizes the
  operation at nonordinal inputs and disappears on ordinals.\<close>

definition RDef :: "[(i\<Rightarrow>o),i,i,i,i] \<Rightarrow> o"
  where "RDef(N,p,t,c,y) \<equiv> c \<in> Codes(t) \<and> p \<in> Seg(N,t) \<and> y \<in> Seg(N,t) \<and>
    (\<forall>z\<in>Seg(N,t). (fst(c) \<in> formula \<and> sats(Seg(N,t),fst(c),Cons(z,Cons(p,snd(c))))) \<longleftrightarrow> z = y)"

definition RAt :: "[(i\<Rightarrow>o),i,i,i,i] \<Rightarrow> o"
  where "RAt(N,p,t,b,y) \<equiv> RDef(N,p,t,code_at(rank(t),b),y)"

lemma RAt_single:
  "RAt(N,p,t,b,x) \<Longrightarrow> RAt(N,p,t,b,y) \<Longrightarrow> x = y"
  unfolding RAt_def RDef_def by blast

lemma ROD_codes:
  "ROD(N,p,y) \<longleftrightarrow> (\<exists>t. Ord(t) \<and> (\<exists>c\<in>Codes(t). RDef(N,p,t,c,y)))"
proof
  assume "ROD(N,p,y)"
  then obtain t f l where h: "Ord(t)" "f \<in> formula" "l \<in> list(t)"
    "p \<in> Seg(N,t)" "y \<in> Seg(N,t)"
    "\<forall>z\<in>Seg(N,t). sats(Seg(N,t),f,Cons(z,Cons(p,l))) \<longleftrightarrow> z = y"
    unfolding ROD_def by blast
  show "\<exists>t. Ord(t) \<and> (\<exists>c\<in>Codes(t). RDef(N,p,t,c,y))"
    by (intro exI [of _ t] conjI h(1) bexI [of _ "\<langle>f,l\<rangle>"])
       (use h in \<open>simp_all add: RDef_def Codes_def\<close>)
next
  assume "\<exists>t. Ord(t) \<and> (\<exists>c\<in>Codes(t). RDef(N,p,t,c,y))"
  then obtain t f l where h: "Ord(t)" "f \<in> formula" "l \<in> list(t)" "RDef(N,p,t,\<langle>f,l\<rangle>,y)"
    unfolding Codes_def by blast
  show "ROD(N,p,y)" unfolding ROD_def
    by (intro exI [of _ t] conjI h(1) bexI [of _ f] bexI [of _ l] h(2,3))
       (use h in \<open>auto simp: RDef_def\<close>)
qed

context amenable
begin

lemma SEP_ROD [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)"
  shows "SEP(K, \<lambda>e. ROD(N,A(e),B(e)))"
proof (rule SEP_cong)
  show "SEP(K, \<lambda>e. \<exists>t. N(t) \<and> (Ord(t) \<and> (\<exists>c\<in>Codes(t). RDef(N,A(e),t,c,B(e)))))"
    unfolding RDef_def Codes_def by (intro closure FN_app1 [OF a] FN_app1 [OF b])
  show "(\<exists>t. N(t) \<and> (Ord(t) \<and> (\<exists>c\<in>Codes(t). RDef(N,A(e),t,c,B(e))))) \<longleftrightarrow> ROD(N,A(e),B(e))" for e
    unfolding ROD_codes using N_Ord by blast
qed

lemma FNK_rmult [closure]:
  assumes a: "FNK(N,K,A)" and r: "FNK(N,K,R)" and b: "FNK(N,K,B)" and s: "FNK(N,K,Q)"
  shows "FNK(N,K, \<lambda>e. rmult(A(e),R(e),B(e),Q(e)))"
proof -
  have eq: "rmult(A,r,B,s) = {z\<in>(A \<times> B) \<times> (A \<times> B). \<langle>fst(fst(z)),fst(snd(z))\<rangle> \<in> r \<or>
      (fst(fst(z)) = fst(snd(z)) \<and> \<langle>snd(fst(z)),snd(snd(z))\<rangle> \<in> s)}" for A r B s unfolding rmult_def by auto
  show ?thesis unfolding eq by (intro closure FN_app1 [OF a] FN_app1 [OF r] FN_app1 [OF b] FN_app1 [OF s])
qed

lemma FNK_rvimage [closure]:
  assumes a: "FNK(N,K,A)" and f: "FNK(N,K,F)" and r: "FNK(N,K,R)"
  shows "FNK(N,K, \<lambda>e. rvimage(A(e),F(e),R(e)))"
proof -
  have eq: "rvimage(A,f,r) = {z\<in>A \<times> A. \<langle>f`fst(z),f`snd(z)\<rangle> \<in> r}" for A f r unfolding rvimage_def by auto
  show ?thesis unfolding eq by (intro closure FN_app1 [OF a] FN_app1 [OF f] FN_app1 [OF r])
qed

end

definition RLevel :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "RLevel(N,p,y) \<equiv> \<mu> t. \<exists>b. N(b) \<and> (Ord(b) \<and> RAt(N,p,t,b,y))"

definition RIndex :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "RIndex(N,p,y) \<equiv> \<mu> b. RAt(N,p,RLevel(N,p,y),b,y)"

definition RBound :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "RBound(N,p,Y) \<equiv> \<Union>y\<in>Y. succ(RLevel(N,p,y)) \<union> succ(RIndex(N,p,y))"

definition ROrder :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "ROrder(N,p,Y) \<equiv> rvimage(Y, \<lambda>y\<in>Y. \<langle>RLevel(N,p,y), RIndex(N,p,y)\<rangle>,
    rmult(RBound(N,p,Y), Memrel(RBound(N,p,Y)), RBound(N,p,Y), Memrel(RBound(N,p,Y))))"

definition RLeast :: "[(i\<Rightarrow>o),i,i] \<Rightarrow> i"
  where "RLeast(N,p,Y) \<equiv> least_in({z\<in>Y. ROD(N,p,z)}, ROrder(N,p,{z\<in>Y. ROD(N,p,z)}))"

context inner
begin

lemma ROD_level_index:
  assumes y: "ROD(N,p,y)"
  shows "RAt(N,p,RLevel(N,p,y),RIndex(N,p,y),y)"
proof -
  from y obtain t c where t: "Ord(t)" and c: "c \<in> Codes(t)" and d: "RDef(N,p,t,c,y)"
    unfolding ROD_codes by blast
  let ?m = "ordermap(Codes(t),code_order(t))" and ?o = "ordertype(Codes(t),code_order(t))"
  have w: "well_ord(Codes(t),code_order(t))" by (rule code_order_wo [OF t])
  have b: "?m \<in> bij(Codes(t),?o)" by (rule ordermap_bij [OF w])
  have "?m`c \<in> ?o" using bij_is_fun [OF b] c by (rule apply_type)
  then have o: "Ord(?m`c)" using Ord_ordertype [OF w] by (blast intro: Ord_in_Ord)
  have e: "code_at(t,?m`c) = c" unfolding code_at_def using b c by (rule left_inverse_bij)
  have "RAt(N,p,t,?m`c,y)" unfolding RAt_def rank_of_Ord [OF t] e by (rule d)
  then have "\<exists>b. N(b) \<and> (Ord(b) \<and> RAt(N,p,t,b,y))" using N_Ord [OF o] o by blast
  then have "\<exists>b. N(b) \<and> (Ord(b) \<and> RAt(N,p,RLevel(N,p,y),b,y))"
    unfolding RLevel_def using t by (rule LeastI)
  then obtain b where "RAt(N,p,RLevel(N,p,y),b,y)" "Ord(b)" by blast
  then show ?thesis unfolding RIndex_def by (rule LeastI)
qed

theorem ROrder_wo:
  assumes Y: "\<forall>y\<in>Y. ROD(N,p,y)" shows "well_ord(Y, ROrder(N,p,Y))"
proof -
  let ?B = "RBound(N,p,Y)" and ?h = "\<lambda>y\<in>Y. \<langle>RLevel(N,p,y),RIndex(N,p,y)\<rangle>"
  have o: "Ord(RLevel(N,p,y))" "Ord(RIndex(N,p,y))" for y unfolding RLevel_def RIndex_def by (rule Ord_Least)+
  have B: "Ord(?B)" unfolding RBound_def using o by (intro Ord_UN) simp
  have "?h \<in> inj(Y, ?B \<times> ?B)" unfolding inj_def
  proof (intro CollectI ballI impI)
    show "?h \<in> Y \<rightarrow> ?B \<times> ?B" by (rule lam_type) (auto simp: RBound_def)
    fix x y assume x: "x \<in> Y" and y: "y \<in> Y" and "?h`x = ?h`y"
    then have e: "RLevel(N,p,x) = RLevel(N,p,y)" "RIndex(N,p,x) = RIndex(N,p,y)" by simp_all
    note h = ROD_level_index [OF bspec [OF Y x]]
    show "x = y" by (rule RAt_single [OF h [unfolded e] ROD_level_index [OF bspec [OF Y y]]])
  qed
  then show ?thesis unfolding ROrder_def
    using well_ord_rmult [OF well_ord_Memrel [OF B] well_ord_Memrel [OF B]] by (rule well_ord_rvimage)
qed

lemma RLeast_mem:
  assumes "z\<in>Y" "ROD(N,p,z)"
  shows "RLeast(N,p,Y) \<in> Y" "ROD(N,p,RLeast(N,p,Y))"
proof -
  have w: "well_ord({x\<in>Y. ROD(N,p,x)}, ROrder(N,p,{x\<in>Y. ROD(N,p,x)}))"
    by (rule ROrder_wo) simp
  have "RLeast(N,p,Y) \<in> {x\<in>Y. ROD(N,p,x)}"
    unfolding RLeast_def by (rule least_in_mem [OF w subset_refl]) (use assms in blast)
  then show "RLeast(N,p,Y) \<in> Y" "ROD(N,p,RLeast(N,p,Y))" by auto
qed

end
end
