theory Relative_Parameters
  imports Relative_Tails
begin

section \<open>Comparing the parameter conventions in \<section>\<section>4 and 6\<close>

definition ROD2 :: "[(i\<Rightarrow>o),i,i,i] \<Rightarrow> o"
  where "ROD2(V,p,x,y) \<equiv> \<exists>t. Ord(t) \<and> (\<exists>f\<in>formula. \<exists>e\<in>list(t).
    p \<in> Seg(V,t) \<and> x \<in> Seg(V,t) \<and> y \<in> Seg(V,t) \<and>
    (\<forall>z\<in>Seg(V,t). sats(Seg(V,t),f,Cons(z,Cons(p,Cons(x,e)))) \<longleftrightarrow> z = y))"

lemma ROD_universe: "ROD(\<lambda>u. True,p,y) \<longleftrightarrow> OD([p],y)"
  unfolding ROD_def OD_def Seg_universe Codes_def code_defines_def by auto

lemma ROD2_universe: "ROD2(\<lambda>u. True,p,x,y) \<longleftrightarrow> OD([p,x],y)"
  unfolding ROD2_def OD_def Seg_universe Codes_def code_defines_def by auto

context ground
begin

text \<open>In the forward direction the pair already belongs to the defining
  level. Bind the pair and a copy of the candidate, then skip the three
  positions occupied by the old candidate and the separate parameters.
  In the reverse direction the level need not contain the pair. Evaluate
  the original definition using the two projections in the amenable
  class of objects ordinal definable from the pair.\<close>

theorem ROD_pair_iff: "ROD(V,\<langle>p,x\<rangle>,y) \<longleftrightarrow> ROD2(V,p,x,y)"
proof
  let ?q = "\<langle>p,x\<rangle>"
  assume "ROD(V,?q,y)"
  then obtain t f e where t: "Ord(t)" and f: "f\<in>formula" and e: "e\<in>list(t)"
    and q: "?q\<in>Seg(V,t)" and y: "y\<in>Seg(V,t)"
    and d: "\<forall>z\<in>Seg(V,t). sats(Seg(V,t),f,Cons(z,Cons(?q,e))) \<longleftrightarrow> z=y"
    unfolding ROD_def by blast
  let ?M = "Seg(V,t)"
  have tr: "Transset(?M)" using V_trans by (rule Seg_Transset)
  note px = transitive_pair [OF tr q]
  have l: "e\<in>list(?M)" by (rule list_Seg [OF t e])
  let ?a = "incr_bv(f)`2" and ?b = "incr_bv(incr_bv(f)`2)`2"
  let ?c = "incr_bv(?b)`2"
  let ?g = "Exists(Exists(And(Equal(0,2),And(pair_fm(succ(2),succ(succ(2)),1),?c))))"
  have g: "?g\<in>formula" using f by simp
  have eq: "sats(?M,?g,Cons(z,Cons(p,Cons(x,e)))) \<longleftrightarrow> z=y" if z: "z\<in>?M" for z
  proof -
    have "sats(?M,?g,Cons(z,Cons(p,Cons(x,e)))) \<longleftrightarrow>
        sats(?M,?c,Cons(z,Cons(?q,Cons(z,Cons(p,Cons(x,e))))))"
      using px z q l tr by (simp add: pair_in_set)
    also have "\<dots> \<longleftrightarrow> sats(?M,?b,Cons(z,Cons(?q,Cons(p,Cons(x,e)))))"
      using sats_incr_bv_iff [of "?b" "Cons(p,Cons(x,e))" ?M z "[z,?q]"] f l px z q by simp
    also have "\<dots> \<longleftrightarrow> sats(?M,?a,Cons(z,Cons(?q,Cons(x,e))))"
      using sats_incr_bv_iff [of "?a" "Cons(x,e)" ?M p "[z,?q]"] f l px z q by simp
    also have "\<dots> \<longleftrightarrow> sats(?M,f,Cons(z,Cons(?q,e)))"
      using sats_incr_bv_iff [OF f, of e ?M x "[z,?q]"] l px z q by simp
    also have "\<dots> \<longleftrightarrow> z=y" using d z by blast
    finally show ?thesis .
  qed
  show "ROD2(V,p,x,y)" unfolding ROD2_def
    by (intro exI [of _ t] conjI t bexI [OF _ g] bexI [OF _ e] px y ballI eq)
next
  let ?q = "\<langle>p,x\<rangle>"
  assume "ROD2(V,p,x,y)"
  then obtain t f e where t: "Ord(t)" and f: "f\<in>formula" and e: "e\<in>list(t)"
    and px: "p\<in>Seg(V,t)" "x\<in>Seg(V,t)" and y: "y\<in>Seg(V,t)"
    and d: "\<forall>z\<in>Seg(V,t). sats(Seg(V,t),f,Cons(z,Cons(p,Cons(x,e)))) \<longleftrightarrow> z=y"
    unfolding ROD2_def by blast
  have q: "V(?q)" by (rule N_pair [OF Seg_V [OF px(1)] Seg_V [OF px(2)]])
  interpret Q: amenable V "ROD(V,?q)" by (rule ROD_amenable [OF q])
  have "ROD(V,?q,fst(?q))" "ROD(V,?q,snd(?q))"
    by (rule Q.N_by, intro Q.FN_fst Q.FN_snd Q.FN_const [OF ROD_param [OF q]])+
  then have a: "ROD(V,?q,p)" "ROD(V,?q,x)" by simp_all
  have l: "ROD(V,?q,e)" by (rule Q.list_K [OF _ e], rule ROD_Ord [OF q], rule Ord_in_Ord [OF t])
  let ?Y = "{z\<in>Seg(V,t). f\<in>formula \<and> sats(Seg(V,t),f,Cons(z,Cons(p,Cons(x,e))))}"
  have k: "ROD(V,?q,\<Union>(?Y))" by (rule Q.N_by, intro closure Q.FN_const [OF ROD_Ord [OF q t]]
    Q.FN_const [OF Q.formula_K [OF f]] Q.FN_const [OF l] Q.FN_const [OF a(1)] Q.FN_const [OF a(2)])
  have "?Y = {y}" using f y d by blast
  then show "ROD(V,?q,y)" using k by simp
qed

lemma RReals_two_parameters:
  "RReals(V,\<langle>p,x\<rangle>) = {f\<in>\<omega> \<rightarrow> \<omega>. ROD2(V,p,x,f)}"
  unfolding RReals_def ROD_pair_iff by simp

theorem Proposition_4_2_two:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> V(g)" and vp: "V(p)"
    and X: "ROD(V,p,X)" and x: "x \<in> X"
    and meets: "\<forall>A\<in>RFamily(V,p,X). \<exists>z\<in>A. ROD2(V,p,x,z)"
  shows "unbounded_family({f\<in>\<omega> \<rightarrow> \<omega>. ROD2(V,p,x,f)})"
  using Proposition_4_2_in [OF same vp X x] meets
  unfolding RReals_two_parameters ROD_pair_iff by blast

end
end
