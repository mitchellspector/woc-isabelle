theory Relative_Lists
  imports Stage5_Start
begin

section \<open>The length-lexicographic order inside an inner model\<close>

text \<open>We use two recursions on transitive closures, following the
  construction of the table of list entries in Inner_Model_Formulas.
  The second computes all successors of one list at once.  The recursive
  call is needed only when the heads agree.\<close>

definition list_len_on :: "[i,i] \<Rightarrow> i"
  where "list_len_on(x,A) \<equiv> if x \<in> list(A) then length(x) else 0"

lemma rlist_cons_cons:
  assumes a: "a \<in> A" and b: "b \<in> A" and x: "x \<in> list(A)" and y: "y \<in> list(A)"
  shows "\<langle>Cons(a,x),Cons(b,y)\<rangle> \<in> rlist(A,r) \<longleftrightarrow>
    length(Cons(a,x)) < length(Cons(b,y)) \<or>
    (a = b \<and> \<langle>x,y\<rangle> \<in> rlist(A,r)) \<or> (length(x) = length(y) \<and> \<langle>a,b\<rangle> \<in> r)"
proof
  assume "\<langle>Cons(a,x),Cons(b,y)\<rangle> \<in> rlist(A,r)"
  then show "length(Cons(a,x)) < length(Cons(b,y)) \<or>
    (a = b \<and> \<langle>x,y\<rangle> \<in> rlist(A,r)) \<or> (length(x) = length(y) \<and> \<langle>a,b\<rangle> \<in> r)"
    by (elim rlist_ConsE) auto
next
  assume "length(Cons(a,x)) < length(Cons(b,y)) \<or>
    (a = b \<and> \<langle>x,y\<rangle> \<in> rlist(A,r)) \<or> (length(x) = length(y) \<and> \<langle>a,b\<rangle> \<in> r)"
  then show "\<langle>Cons(a,x),Cons(b,y)\<rangle> \<in> rlist(A,r)"
    using a b x y by (blast intro: shorterI sameI diffI)
qed

context amenable
begin

lemma FN_list_len_on [closure]:
  assumes x: "FNK(N,K,X)" and a: "FNK(N,K,A)"
  shows "FNK(N,K, \<lambda>e. list_len_on(X(e),A(e)))"
proof (rule FN_app2 [of list_len_on, OF _ x a])
  let ?H = "\<lambda>x f A. if x \<in> list(A) then (if x = [] then 0 else succ(f`snd(snd(x)))) else 0"
  show "FNK(N,K, \<lambda>d. list_len_on(fst(d),snd(d)))"
  proof (rule eclose_recursion [of ?H list_len_on])
    show "FNK(N,K, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" by (intro closure)
    fix x A
    show "list_len_on(x,A) = ?H(x,\<lambda>y\<in>eclose(x). list_len_on(y,A),A)"
    proof (cases "x \<in> list(A)")
      case True
      then show ?thesis
      proof (cases rule: list.cases)
        case Nil then show ?thesis by (simp add: list_len_on_def)
      next
        case (Cons a l)
        have "snd(snd(Cons(a,l))) = l" unfolding list_pairs by simp
        then show ?thesis using Cons by (simp add: list_len_on_def tail_eclose)
      qed
    next
      case False then show ?thesis by (simp add: list_len_on_def)
    qed
  qed
qed

lemma FN_rlist [closure]:
  assumes a: "FNK(N,K,A)"
  shows "FNK(N,K, \<lambda>e. rlist(A(e),Memrel(A(e))))"
proof -
  let ?h = "\<lambda>x. fst(snd(x))" and ?t = "\<lambda>x. snd(snd(x))"
  let ?G = "\<lambda>x A. {y\<in>list(A). \<langle>x,y\<rangle> \<in> rlist(A,Memrel(A))}"
  let ?H = "\<lambda>x f A. {y\<in>list(A). x \<in> list(A) \<and>
      (list_len_on(x,A) < list_len_on(y,A) \<or>
      (x \<noteq> [] \<and> y \<noteq> [] \<and>
        ((?h(x) = ?h(y) \<and> ?t(y) \<in> f`?t(x)) \<or>
         (list_len_on(?t(x),A) = list_len_on(?t(y),A) \<and> \<langle>?h(x),?h(y)\<rangle> \<in> Memrel(A)))))}"
  have hd: "?h(Cons(a,x)) = a" and tl: "?t(Cons(a,x)) = x" for a x
    unfolding list_pairs by simp_all
  have g: "FNK(N,K, \<lambda>d. ?G(fst(d),snd(d)))"
  proof (rule eclose_recursion [of ?H ?G])
    show "FNK(N,K, \<lambda>d. ?H(fst(d), fst(snd(d)), snd(snd(d))))" by (intro closure)
    fix x A
    show "?G(x,A) = ?H(x,\<lambda>u\<in>eclose(x). ?G(u,A),A)"
    proof (rule equality_iffI)
      fix y
      show "y \<in> ?G(x,A) \<longleftrightarrow> y \<in> ?H(x,\<lambda>u\<in>eclose(x). ?G(u,A),A)"
      proof (cases "x \<in> list(A) \<and> y \<in> list(A)")
        case False
        then show ?thesis using rlist_type [of A "Memrel(A)"] by blast
      next
        case True
        from True have x: "x \<in> list(A)" and y: "y \<in> list(A)" by blast+
        from x show ?thesis
        proof (cases rule: list.cases)
          case Nil
          from y show ?thesis by (cases rule: list.cases) (simp_all add: Nil list_len_on_def rlist_Nil_Cons)
        next
          case (Cons a l)
          note X = Cons
          from y show ?thesis
          proof (cases rule: list.cases)
            case Nil then show ?thesis using X by (simp add: list_len_on_def)
          next
            case (Cons b m)
            show ?thesis
              unfolding X(1) Cons(1)
              using X(2,3) Cons(2,3) by (simp add: rlist_cons_cons hd tl list_len_on_def tail_eclose)
          qed
        qed
      qed
    qed
  qed
  have eq: "rlist(B,Memrel(B)) = {z\<in>list(B) \<times> list(B). snd(z) \<in> ?G(fst(z),B)}" for B
  proof (rule equality_iffI)
    fix z
    show "z \<in> rlist(B,Memrel(B)) \<longleftrightarrow> z \<in> {z\<in>list(B) \<times> list(B). snd(z) \<in> ?G(fst(z),B)}"
    proof (cases "z \<in> list(B) \<times> list(B)")
      case True then show ?thesis by auto
    next
      case False then show ?thesis using rlist_type [of B "Memrel(B)"] by blast
    qed
  qed
  show ?thesis
    by (rule FN_cong [of "\<lambda>e. {z\<in>list(A(e)) \<times> list(A(e)). snd(z) \<in> ?G(fst(z),A(e))}"],
        intro closure FN_app2 [of ?G, OF g] FN_app1 [OF a]) (rule eq [symmetric])
qed

end

end
