theory Relative_Codes
  imports Relative_Definitions Relative_Lists Relative_Formula_Order
begin

section \<open>Internal construction of the least-code order and selector\<close>

context amenable
begin

lemma FN_code_lookup [closure]:
  assumes a: "FNK(N,K,A)" and b: "FNK(N,K,B)"
  shows "FNK(N,K,\<lambda>e. code_at(rank(A(e)),B(e)))"
proof -
  have f: "FNK(N,K,\<lambda>e. ordermap(Codes(rank(A(e))),code_order(rank(A(e)))))"
    apply (rule FN_ordermap [OF _ _ code_order_wo [OF Ord_rank]])
       apply (unfold Codes_def, intro closure FN_app1 [OF a])
      unfolding code_order_def by (intro closure FN_app1 [OF a])
  show ?thesis unfolding code_at_def by (rule FN_apply [OF FN_converse [OF f] b])
qed

lemma SEP_RAt [closure]:
  assumes p: "FNK(N,K,P)" and t: "FNK(N,K,T)" and b: "FNK(N,K,B)" and y: "FNK(N,K,Y)"
  shows "SEP(K,\<lambda>e. RAt(N,P(e),T(e),B(e),Y(e)))"
  unfolding RAt_def RDef_def Codes_def
  by (intro closure FN_app1 [OF p] FN_app1 [OF t] FN_app1 [OF b] FN_app1 [OF y])

lemma FN_RLevel [closure]:
  assumes p: "FNK(N,K,P)" and y: "FNK(N,K,Y)"
  shows "FNK(N,K,\<lambda>e. RLevel(N,P(e),Y(e)))"
  unfolding RLevel_def by (intro closure FN_app1 [OF p] FN_app1 [OF y])

lemma FN_RIndex [closure]:
  assumes p: "FNK(N,K,P)" and y: "FNK(N,K,Y)"
  shows "FNK(N,K,\<lambda>e. RIndex(N,P(e),Y(e)))"
  unfolding RIndex_def by (intro closure FN_app1 [OF p] FN_app1 [OF y])

lemma FN_ROrder [closure]:
  assumes p: "FNK(N,K,P)" and y: "FNK(N,K,Y)"
  shows "FNK(N,K,\<lambda>e. ROrder(N,P(e),Y(e)))"
  unfolding ROrder_def RBound_def by (intro closure FN_app1 [OF p] FN_app1 [OF y])

lemma FN_RLeast [closure]:
  assumes p: "FNK(N,K,P)" and y: "FNK(N,K,Y)"
  shows "FNK(N,K,\<lambda>e. RLeast(N,P(e),Y(e)))"
  unfolding RLeast_def least_in_def by (intro closure FN_app1 [OF p] FN_app1 [OF y])

text \<open>Any class K amenable in this sense that contains the ordinals
  can evaluate a definition from a set parameter in K.\<close>

lemma K_ROD:
  assumes ord: "\<And>t. Ord(t) \<Longrightarrow> K(t)" and p: "K(p)" and y: "ROD(N,p,y)"
  shows "K(y)"
proof -
  from y obtain t f l where h: "Ord(t)" "f \<in> formula" "l \<in> list(t)"
    "y \<in> Seg(N,t)" "\<forall>z\<in>Seg(N,t). sats(Seg(N,t),f,Cons(z,Cons(p,l))) \<longleftrightarrow> z = y"
    unfolding ROD_def by blast
  have l: "K(l)" by (rule list_K [OF _ h(3)], rule ord, rule Ord_in_Ord [OF h(1)])
  let ?Y = "{z\<in>Seg(N,t). f \<in> formula \<and> sats(Seg(N,t),f,Cons(z,Cons(p,l)))}"
  have k: "K(\<Union>(?Y))" by (rule N_by, intro closure FN_const [OF ord [OF h(1)]]
    FN_const [OF formula_K [OF h(2)]] FN_const [OF l] FN_const [OF p])
  have "?Y = {y}" using h(2,4,5) by blast
  then show "K(y)" using k by simp
qed

end

context ground
begin

lemma ROD_trans:
  assumes p: "V(p)" and x: "ROD(V,p,x)" and y: "ROD(V,x,y)"
  shows "ROD(V,p,y)"
proof -
  interpret O: amenable V "ROD(V,p)" by (rule ROD_amenable [OF p])
  show ?thesis by (rule O.K_ROD [OF ROD_Ord [OF p] x y])
qed

end
end
