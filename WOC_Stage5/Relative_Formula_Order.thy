theory Relative_Formula_Order
  imports Stage5_Start
begin

section \<open>The order of formula codes inside the model\<close>

text \<open>Use exactly the numbering of formulas from code_order.
  As in the construction of the satisfaction table, the immediate
  subformulas lie in the transitive closure of their parent.\<close>

context amenable
begin

lemma FN_enum_table:
  "FNK(N,K,\<lambda>e. \<lambda>p\<in>formula. enum(pairing,p))"
proof -
  let ?G = "\<lambda>p e. if p \<in> formula then enum(pairing,p) else 0"
  let ?B = "\<lambda>p f.
    if fst(p) = 0 then
      pairing`\<langle>fst(snd(p)),pairing`snd(snd(p))\<rangle>
    else if fst(snd(p)) = 0 then
      pairing`\<langle>2,pairing`\<langle>f`fst(snd(snd(p))),f`snd(snd(snd(p)))\<rangle>\<rangle>
    else pairing`\<langle>succ(2),f`snd(snd(p))\<rangle>"
  let ?H = "\<lambda>p f e. if p \<in> formula then ?B(p,f) else 0"
  have kp: "K(pairing)" using nat_pairing_K unfolding pairing_def nat_pairing_def .
  have g: "FNK(N,K,\<lambda>d. ?G(fst(d),snd(d)))"
  proof (rule eclose_recursion [of ?H ?G])
    show "FNK(N,K,\<lambda>d. ?H(fst(d),fst(snd(d)),snd(snd(d))))"
      by (intro closure FN_const [OF kp])
    fix p e
    show "?G(p,e) = ?H(p,\<lambda>y\<in>eclose(p). ?G(y,e),e)"
    proof (cases "p \<in> formula")
      case True
      have "enum(pairing,p) = ?B(p,\<lambda>y\<in>eclose(p). ?G(y,e))"
        using True
      proof (cases rule: formula.cases)
        case (Member i j)
        have s: "fst(p) = 0" "fst(snd(p)) = 0" "snd(snd(p)) = \<langle>i,j\<rangle>"
          unfolding Member(1) formula_pairs by simp_all
        show ?thesis unfolding s unfolding Member(1) by simp
      next
        case (Equal i j)
        have s: "fst(p) = 0" "fst(snd(p)) = 1" "snd(snd(p)) = \<langle>i,j\<rangle>"
          unfolding Equal(1) formula_pairs by simp_all
        show ?thesis unfolding s unfolding Equal(1) by simp
      next
        case (Nand q r)
        have s: "fst(p) = 1" "fst(snd(p)) = 0" "fst(snd(snd(p))) = q" "snd(snd(snd(p))) = r"
          unfolding Nand(1) formula_pairs by simp_all
        have u: "q \<in> eclose(p)" "r \<in> eclose(p)" unfolding Nand(1) by (rule part_eclose)+
        show ?thesis unfolding s unfolding beta [OF u(1)] beta [OF u(2)]
          unfolding Nand(1) using Nand by simp
      next
        case (Forall q)
        have s: "fst(p) = 1" "fst(snd(p)) = 1" "snd(snd(p)) = q"
          unfolding Forall(1) formula_pairs by simp_all
        have u: "q \<in> eclose(p)" unfolding Forall(1) by (rule part_eclose)
        show ?thesis unfolding s unfolding beta [OF u] unfolding Forall(1) using Forall by simp
      qed
      then show ?thesis using True by (simp only: if_P)
    next
      case False then show ?thesis by (simp only: if_not_P if_false)
    qed
  qed
  have eq: "(\<lambda>p\<in>formula. enum(pairing,p)) = (\<lambda>p\<in>formula. ?G(p,0))"
    by (rule lam_cong [OF refl]) simp
  show ?thesis unfolding eq by (rule FN_Lambda [OF FN_formula g])
qed

lemma FN_formula_order [closure]:
  "FNK(N,K,\<lambda>e. measure(formula,enum(pairing)))"
proof -
  let ?E = "\<lambda>p\<in>formula. enum(pairing,p)"
  have eq: "measure(formula,enum(pairing)) = {z\<in>formula \<times> formula. ?E`fst(z) < ?E`snd(z)}"
    unfolding measure_def by auto
  show ?thesis unfolding eq by (intro closure FN_enum_table)
qed

end
end
