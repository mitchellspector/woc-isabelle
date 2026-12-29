theory Ground_Rank_Closure
  imports Ground_Ranks
begin

section \<open>Construction of the rank invariant in the smaller model\<close>

text \<open>Here P and U are given sets in N. They can be supplied by
  comparison with the ground model. The proof adapts FN_Ra in Lemma_6_1
  and uses the empty relation outside the intended domain. Thus the
  recursion is uniform and its values on valid inputs are unchanged.\<close>

context inner
begin

lemma ground_key_N:
  assumes p: "N(P)" and u: "N(U)" and k: "N(k)" and t: "N(T)" and h: "N(h)"
    and kp: "k \<in> P" and uk: "unbounded_in(k,k)"
    and w: "\<And>A. A \<in> P \<Longrightarrow> unbounded_in(k,A) \<Longrightarrow> wf(gless(U,k,A))"
  shows "N(\<lambda>z\<in>T. \<langle>grank(U,k,k,h`z),gsets(P,U,k,h`z)\<rangle>)"
proof -
  let ?R = "\<lambda>A. if A \<in> P \<and> unbounded_in(k,A) then gless(U,k,A) else 0"
  let ?G = "\<lambda>f A. rk(?R(A),f)"
  have g: "FN(N,\<lambda>d. ?G(fst(d),snd(d)))"
  proof (rule wf_recursion [of ?R "\<lambda>x f e. \<Union>y\<in>domain(f). succ(f`y)" ?G])
    show "FN(N,?R)"
      unfolding gless_def by (intro closure FN_const [OF p] FN_const [OF u] FN_const [OF k])
    show wf: "wf(?R(A))" for A
    proof (cases "A \<in> P \<and> unbounded_in(k,A)")
      case True
      then show ?thesis unfolding if_P [OF True] by (blast intro: w)
    next
      case False
      show ?thesis unfolding if_not_P [OF False] wf_def by blast
    qed
    show "FN(N,\<lambda>d. \<Union>y\<in>domain(fst(snd(d))). succ(fst(snd(d))`y))" by (intro closure)
    fix f A
    show "?G(f,A) = (\<Union>y\<in>domain(\<lambda>x\<in>?R(A)-``{f}. ?G(x,A)). succ((\<lambda>x\<in>?R(A)-``{f}. ?G(x,A))`y))"
      using rk_eq [OF wf [of A], of f] unfolding domain_lam by simp
  qed
  let ?E = "\<lambda>z. {A\<in>P. unbounded_in(k,A) \<and> ?G(h`z,A) = ?G(h`z,k)}"
  have key: "N(\<lambda>z\<in>T. \<langle>?G(h`z,k),?E(z)\<rangle>)"
    by (rule N_by, intro closure FN_app2 [of ?G, OF g] FN_const [OF t]
      FN_const [OF p] FN_const [OF k] FN_const [OF h])
  have r: "?G(f,k) = grank(U,k,k,f)" for f using kp uk unfolding grank_def by simp
  have e: "?E(z) = gsets(P,U,k,h`z)" for z
    unfolding gsets_def grank_def by (rule Collect_cong [OF refl]) (use kp uk in simp)
  show ?thesis using key unfolding e unfolding r .
qed

end
end
