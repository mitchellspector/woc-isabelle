theory WOC_Lift
  imports "WOC.Tests"
begin

text \<open>
  Supplement to the Stage 4 check. This verifies the final passage
  from N to the universe in the third proof of Theorem A.

  We use the witness specified in the paper. The isomorphism from
  the ordered family onto an ordinal belongs to N. Checking this
  witness uses only membership, equality and quantification bounded
  by the displayed sets. The order on the family is strict.

  The last theorem exhibits the outstanding application of
  Proposition 6.3 inside N as a premise. It does not discharge it.
\<close>

definition order_witness_in :: "[i \<Rightarrow> o, i, i] \<Rightarrow> o"
  where "order_witness_in(N,F,R) \<equiv>
    N(F) \<and> N(R) \<and> (\<exists>a h. N(a) \<and> Ord(a) \<and> N(h) \<and> h \<in> ord_iso(F,R,a,Memrel(a)))"

definition baire_unbounded_in :: "[i \<Rightarrow> o, i] \<Rightarrow> o"
  where "baire_unbounded_in(N,F) \<equiv>
    N(F) \<and> (\<forall>f\<in>F. N(f) \<and> f \<in> \<omega> \<rightarrow> \<omega>) \<and>
      \<not>(\<exists>g \<in> \<omega> \<rightarrow> \<omega>. N(g) \<and> (\<forall>f\<in>F. f \<le>\<^sup>* g))"

text \<open>The same relation on the same family well-orders it externally.\<close>

lemma lift_order:
  assumes "order_witness_in(N,F,R)"
  shows "well_ord(F,R)"
proof -
  from assms obtain a h where a: "Ord(a)" and h: "h \<in> ord_iso(F,R,a,Memrel(a))"
    unfolding order_witness_in_def by blast
  show ?thesis by (rule well_ord_ord_iso [OF well_ord_Memrel [OF a] h])
qed

text \<open>
  The certificate is equivalent, for inner models, to the convention
  of the Stage 4 package, which uses well_ord on sets in the model.
  In particular the converse does not need a new choice hypothesis.
\<close>

lemma order_witness_in_iff:
  assumes N: "inner_model(N)"
  shows "order_witness_in(N,F,R) \<longleftrightarrow> N(F) \<and> N(R) \<and> well_ord(F,R)"
proof
  assume w: "order_witness_in(N,F,R)"
  with lift_order [OF w] show "N(F) \<and> N(R) \<and> well_ord(F,R)"
    unfolding order_witness_in_def by blast
next
  assume H: "N(F) \<and> N(R) \<and> well_ord(F,R)"
  then have f: "N(F)" and r: "N(R)" and wo: "well_ord(F,R)" by blast+
  interpret inner N using N by unfold_locales
  have o: "Ord(ordertype(F,R))" by (rule Ord_ordertype [OF wo])
  have n: "N(ordertype(F,R))" by (rule N_Ord [OF o])
  have h: "N(ordermap(F,R))"
    by (rule N_by, rule FN_ordermap [OF FN_const [OF f] FN_const [OF r] wo])
  show "order_witness_in(N,F,R)" unfolding order_witness_in_def
    using f r n o h ordertype_ord_iso [OF wo] by blast
qed

text \<open>
  All quantifiers in eventual domination are bounded by the natural
  numbers. The only possible new witness to boundedness is a function
  from the natural numbers to the natural numbers.
\<close>

lemma baire_unbounded_in_iff:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> N(g)"
  shows "baire_unbounded_in(N,F) \<longleftrightarrow> N(F) \<and> unbounded_family(F)"
  unfolding baire_unbounded_in_def unbounded_family_def using same by blast

theorem lift_unbounded_family:
  assumes same: "\<And>g. g \<in> \<omega> \<rightarrow> \<omega> \<Longrightarrow> N(g)"
    and o: "order_witness_in(N,F,R)"
    and u: "baire_unbounded_in(N,F)"
  shows "well_ord(F,R)" and "unbounded_family(F)"
proof -
  show "well_ord(F,R)" by (rule lift_order [OF o])
  show "unbounded_family(F)" using baire_unbounded_in_iff [where N=N and F=F, OF same] u by blast
qed

text \<open>
  Specialize the construction to the paper's choice of X and N.
  Theorem C provides every premise for the internal application.
  The implication called inside_6_3 is the only extra hypothesis.
  Keeping N(F) and N(R) in the conclusion identifies the witnesses.
\<close>

abbreviation lift_X :: i
  where "lift_X \<equiv> VV(csucc(\<omega>))"

abbreviation lift_N :: "i \<Rightarrow> o"
  where "lift_N \<equiv> Adjoin(HOD([]),lift_X)"

theorem third_route_conditional:
  assumes w: "WOC"
    and inside_6_3: "inner_model(lift_N) \<Longrightarrow> lift_N(lift_X) \<Longrightarrow>
      WOC_in(lift_N) \<Longrightarrow> SVC_in(lift_N,lift_X) \<Longrightarrow>
      \<exists>F R. order_witness_in(lift_N,F,R) \<and> baire_unbounded_in(lift_N,F)"
  shows "\<exists>F R. lift_N(F) \<and> lift_N(R) \<and> well_ord(F,R) \<and> unbounded_family(F)"
proof -
  have step: "csucc(\<omega>) \<le> csucc(\<omega>)" using Card_csucc [OF Ord_nat] by (intro le_refl Card_is_Ord)
  have zero: "0 \<in> lift_X" unfolding VV_def by (simp add: Vset_succ)
  note c = Theorem_C_HOD [OF w step zero]
  have NX: "lift_N(lift_X)" by (rule Adjoin_new)
  from inside_6_3 [OF c(1) NX c(4) c(5)] obtain F R where
    o: "order_witness_in(lift_N,F,R)" and u: "baire_unbounded_in(lift_N,F)" by blast
  note lifted = lift_unbounded_family [where N=lift_N and F=F and R=R, OF c(3) o u]
  show ?thesis using o lifted unfolding order_witness_in_def by blast
qed

thm_oracles lift_order order_witness_in_iff baire_unbounded_in_iff
  lift_unbounded_family third_route_conditional

end
