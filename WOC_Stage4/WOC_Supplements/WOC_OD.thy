theory WOC_OD
  imports "WOC.Tests"
begin

section \<open>Proposition 6.3 by the ordinal definability argument\<close>

text \<open>This supplement follows the proof in the paper. The letter T stands for S.
  In ZF, take the union of the sets of injections into Z over lengths below
  the Hartogs number of Z. Every well-order on a subset of Z yields such an
  injection, by restricting its relation and inverting the order map.\<close>

definition svc_sequences :: "i \<Rightarrow> i"
  where "svc_sequences(Z) \<equiv> (\<Union>i\<in>jump_cardinal(Z). inj(i,Z))"

lemma svc_length_bound:
  assumes i: "Ord(i)" and h: "h \<in> inj(i,Z)"
  shows "i \<in> jump_cardinal(Z)"
proof -
  let ?W = "range(h)"
  let ?s = "rvimage(?W,converse(h),Memrel(i))"
  have w: "?W \<subseteq> Z" by (rule range_rel_subset [OF fun_is_rel [OF inj_is_fun [OF h]]])
  have b: "converse(h) \<in> bij(?W,i)" by (rule bij_converse_bij [OF inj_bij_range [OF h]])
  have sub: "?s \<subseteq> Z \<times> Z" using rvimage_type [of ?W "converse(h)" "Memrel(i)"] w by blast
  have wo: "well_ord(?W,?s)" by (rule well_ord_rvimage [OF bij_is_inj [OF b] well_ord_Memrel [OF i]])
  have eq: "ordertype(?W,?s) = i"
    by (rule trans [OF bij_ordertype_vimage [OF b well_ord_Memrel [OF i]] ordertype_Memrel [OF i]])
  show ?thesis unfolding jump_cardinal_iff
    by (rule exI [of _ ?s], rule exI [of _ ?W], intro conjI sub w wo eq [symmetric])
qed

lemma svc_sequences_iff:
  "h \<in> svc_sequences(Z) \<longleftrightarrow> (\<exists>i. Ord(i) \<and> h \<in> inj(i,Z))"
proof
  assume "h \<in> svc_sequences(Z)"
  then obtain i where i: "i \<in> jump_cardinal(Z)" and h: "h \<in> inj(i,Z)" unfolding svc_sequences_def by blast
  show "\<exists>i. Ord(i) \<and> h \<in> inj(i,Z)" using Ord_in_Ord [OF Ord_jump_cardinal i] h by blast
next
  assume "\<exists>i. Ord(i) \<and> h \<in> inj(i,Z)"
  then obtain i where i: "Ord(i)" and h: "h \<in> inj(i,Z)" by blast
  show "h \<in> svc_sequences(Z)" unfolding svc_sequences_def by (rule UN_I [OF svc_length_bound [OF i h]], rule h)
qed

lemma svc_list_range:
  assumes w: "W \<subseteq> Z" and r: "well_ord(W,r)"
  shows "\<exists>h\<in>svc_sequences(Z). \<exists>i. Ord(i) \<and> h \<in> bij(i,W)"
proof -
  let ?s = "r \<inter> W \<times> W"
  let ?i = "ordertype(W,?s)"
  have wo: "well_ord(W,?s)" using r by (rule well_ord_Int_iff [THEN iffD2])
  have sub: "?s \<subseteq> Z \<times> Z" using w by blast
  have i: "?i \<in> jump_cardinal(Z)" using sub w wo unfolding jump_cardinal_iff by blast
  let ?h = "converse(ordermap(W,?s))"
  have b: "?h \<in> bij(?i,W)" by (rule bij_converse_bij [OF ordermap_bij [OF wo]])
  have u: "?h \<in> svc_sequences(Z)" unfolding svc_sequences_def
    by (rule UN_I [OF i], rule inj_weaken_type [OF bij_is_inj [OF b] w])
  show ?thesis using u b Ord_ordertype [OF wo] by blast
qed

lemma svc_sequences_nonempty: "svc_sequences(Z) \<noteq> 0"
proof -
  have "0 \<in> inj(0,Z)" by (simp add: inj_def)
  then have "0 \<in> svc_sequences(Z)" unfolding svc_sequences_iff by blast
  then show ?thesis by blast
qed

text \<open>Choose the parameter p before the WOC choices are made. Every
  well-orderable set W of pairs can be enumerated by one of the sequences
  coded by f. Two ordinal indices recover each entry from p and x.\<close>

lemma svc_sequences_OD:
  assumes svc: "SVC(T)"
  shows "\<exists>p. OD([p],T) \<and> (\<forall>W r. W \<subseteq> T \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow>
    (\<exists>x\<in>T. \<forall>z\<in>W. OD([p,x],z)))"
proof -
  let ?U = "svc_sequences(T \<times> (\<omega> \<rightarrow> \<omega>))"
  have "?U \<noteq> 0" by (rule svc_sequences_nonempty)
  with svc obtain \<eta> f where eta: "Ord(\<eta>)" and f: "f \<in> surj(\<eta> \<times> T, ?U)"
    unfolding SVC_def by blast
  let ?p = "\<langle>T,f\<rangle>"
  have "OD([?p],fst(?p))" by (rule OD_closed1 [OF _ OD_param], intro defn)
  then have ot: "OD([?p],T)" by simp
  have hit: "\<exists>x\<in>T. \<forall>z\<in>W. OD([?p,x],z)"
    if w: "W \<subseteq> T \<times> (\<omega> \<rightarrow> \<omega>)" and r: "well_ord(W,r)" for W r
  proof -
    from svc_list_range [OF w r] obtain h i where hu: "h \<in> ?U" and i: "Ord(i)"
      and b: "h \<in> bij(i,W)" by blast
    from f hu obtain z where z: "z \<in> \<eta> \<times> T" and fz: "f`z = h" unfolding surj_def by blast
    from z obtain \<xi> x where xi: "\<xi> \<in> \<eta>" and x: "x \<in> T" and zz: "z = \<langle>\<xi>,x\<rangle>" by blast
    have ox: "Ord(\<xi>)" using eta xi by (rule Ord_in_Ord)
    let ?q = "\<langle>?p,x\<rangle>"
    have oz: "OD([?p,x],u)" if u: "u \<in> W" for u
    proof -
      from bij_is_surj [OF b] u obtain j where j: "j \<in> i" and hj: "h`j = u" unfolding surj_def by blast
      have oj: "Ord(j)" using i j by (rule Ord_in_Ord)
      have "OD([?q],snd(fst(?q))`\<langle>\<xi>,snd(?q)\<rangle>`j)"
        by (rule OD_closed3 [of "\<lambda>q a b. snd(fst(q))`\<langle>a,snd(q)\<rangle>`b",
                 OF _ OD_param OD_ordinal [OF ox] OD_ordinal [OF oj]], intro defn)
      then show ?thesis unfolding OD_two_params by (simp add: fz [unfolded zz] hj)
    qed
    show ?thesis using x oz by blast
  qed
  show ?thesis using ot hit by blast
qed

text \<open>Choose one pair from each nonempty OD-set in the family ordered by
  least definition codes. The image is well-orderable by first occurrences.
  The preceding lemma provides a common x, so Proposition 4.2 applies.\<close>

theorem Proposition_6_3_OD:
  assumes woc: "WOC" and svc: "SVC(T)"
  shows "\<exists>F R. well_ord(F,R) \<and> unbounded_family(F)"
proof -
  from svc_sequences_OD [OF svc] obtain p where X0: "OD([p],T)"
    and hit: "\<forall>W r. W \<subseteq> T \<times> (\<omega> \<rightarrow> \<omega>) \<and> well_ord(W,r) \<longrightarrow>
      (\<exists>x\<in>T. \<forall>z\<in>W. OD([p,x],z))" by blast
  let ?A = "OD_family(p,T)" and ?r = "OD_order([p], OD_family(p,T))"
  have w: "well_ord(?A,?r)" by (rule OD_order_wo) (simp add: OD_family_def)
  let ?\<eta> = "ordertype(?A,?r)" and ?a = "\<lambda>\<xi>. converse(ordermap(?A,?r))`\<xi>"
  have \<eta>: "Ord(?\<eta>)" using w by (rule Ord_ordertype)
  have b: "ordermap(?A,?r) \<in> bij(?A,?\<eta>)" using w by (rule ordermap_bij)
  have a: "?a(\<xi>) \<in> ?A" if "\<xi> \<in> ?\<eta>" for \<xi>
    using bij_is_fun [OF bij_converse_bij [OF b]] that by (rule apply_type)
  have "?a(\<xi>) \<noteq> 0" if "\<xi> \<in> ?\<eta>" for \<xi> using a [OF that] by (simp add: OD_family_def)
  from WOC_choice [OF woc \<eta> this] obtain g where g: "\<forall>\<xi>\<in>?\<eta>. g`\<xi> \<in> ?a(\<xi>)" ..
  let ?W = "{g`\<xi>. \<xi> \<in> ?\<eta>}"
  have "?W \<subseteq> T \<times> (\<omega> \<rightarrow> \<omega>)"
  proof
    fix z assume "z \<in> ?W"
    then obtain \<xi> where \<xi>: "\<xi> \<in> ?\<eta>" and "z = g`\<xi>" ..
    then have "z \<in> ?a(\<xi>)" using g by simp
    moreover have "?a(\<xi>) \<subseteq> T \<times> (\<omega> \<rightarrow> \<omega>)" using a [OF \<xi>] by (simp add: OD_family_def)
    ultimately show "z \<in> T \<times> (\<omega> \<rightarrow> \<omega>)" by blast
  qed
  moreover from image_of_ordinal_well_orderable [OF \<eta>] obtain s where "well_ord(?W,s)" ..
  ultimately obtain q where q: "q \<in> T" and WO: "\<forall>z\<in>?W. OD([p,q],z)" using hit by blast
  have "\<forall>A\<in>?A. \<exists>z\<in>A. OD([p,q],z)"
  proof
    fix A assume A: "A \<in> ?A"
    let ?\<xi> = "ordermap(?A,?r)`A"
    have \<xi>: "?\<xi> \<in> ?\<eta>" using bij_is_fun [OF b] A by (rule apply_type)
    have "?a(?\<xi>) = A" using b A by (rule left_inverse_bij)
    then have "g`?\<xi> \<in> A" using g \<xi> by force
    moreover have "OD([p,q],g`?\<xi>)" using WO \<xi> by blast
    ultimately show "\<exists>z\<in>A. OD([p,q],z)" by (rule bexI [rotated])
  qed
  with X0 q have "unbounded_family(OD_reals([p,q]))" by (rule Proposition_4_2)
  moreover have "well_ord(OD_reals([p,q]), OD_order([p,q],OD_reals([p,q])))"
    by (rule OD_order_wo) (simp add: OD_reals_def)
  ultimately show ?thesis by blast
qed

text \<open>The combinatorial consequence following Proposition 6.3. This is
  conditional on SVC(T). It does not formalize Blass's theorem about
  symmetric extensions.\<close>

corollary SVC_WOC_omega:
  assumes "WOC" "SVC(T)"
  shows "\<not> (\<omega> \<rightarrow> (\<omega>)\<^sup>\<omega>)"
proof -
  from Proposition_6_3_OD [OF assms] obtain F R where "well_ord(F,R)" "unbounded_family(F)" by blast
  then show ?thesis by (rule Statement_Lemma_3_1_for_omega)
qed

thm_oracles Proposition_6_3_OD SVC_WOC_omega

text \<open>With full proof recording, check the dependency path separately from
  the alternative proof supplied in Proposition_6_3. All mathematical
  proofs above are ordinary Isabelle/ZF proofs, independent of this test.\<close>

ML \<open>
local
  val ctxt = @{context}
  val thy = Proof_Context.theory_of ctxt
  fun facts id = Proof_Context.get_thms ctxt id |> map (Thm.transfer thy)
  val results = maps facts ["Proposition_6_3_OD", "SVC_WOC_omega"]
  fun dependencies id = Proofterm.fold_body_thms
    (fn {thm_name = (s, _), ...} => if s = "" then I else Symset.insert (Long_Name.base_name s))
    (Thm.proof_bodies_of (facts id)) Symset.empty |> Symset.dest
  fun assert msg ok = if ok then writeln ("WOC-OD PASS  " ^ msg) else error ("WOC-OD FAILED  " ^ msg)
  fun closed th = null (Thm.hyps_of th) andalso null (Thm.tpairs_of th) andalso null (Thm.extra_shyps th)
  fun atom (Proofterm.PAxm (s, _, _)) = Symset.insert s
    | atom (Proofterm.Oracle (s, _, _)) = error ("Proof oracle: " ^ s)
    | atom Proofterm.MinProof = error "Incomplete proof recording"
    | atom _ = I
  fun full_check () =
    let
      val defs = map #2 (Defs.dest_constdefs [] (Theory.defs_of thy))
      val base = map #1 (Theory.all_axioms_of @{theory ZF})
      val axioms = Proofterm.fold_proof_atoms true atom (map Thm.proof_of results) Symset.empty
                   |> Symset.dest |> subtract (op =) defs
      val path = dependencies "Proposition_6_3_OD"
      val cor = dependencies "SVC_WOC_omega"
      val omit = ["Theorem_A", "Theorem_A_from_cover", "First_proof_of_Theorem_A",
                  "Proposition_6_3", "covering_from_SVC", "Theorem_5_3", "Corollary_5_6"]
    in
      assert "closed proofs with no transitive oracle" (forall closed results andalso
        null (Thm_Deps.all_oracles results));
      assert "all nondefinition axioms belong to base ZF"
        (not (null axioms) andalso null (subtract (op =) base axioms));
      assert "Proposition 6.3 uses SVC coding, Proposition 4.2 and Lemma 4.1"
        (forall (member (op =) path) ["svc_sequences_OD", "Proposition_4_2", "Lemma_4_1"]);
      assert "neither result invokes the other Proposition 6.3, Theorem A or the covering theorem"
        (not (exists (member (op =) (path @ cor)) omit));
      assert "the conditional consequence uses this proof and the omega case of Lemma 3.1"
        (forall (member (op =) cor) ["Proposition_6_3_OD", "Statement_Lemma_3_1_for_omega"])
    end
in
  val _ = if Proofterm.proof_enabled (Proofterm.get_proofs_level ()) then full_check ()
          else writeln "WOC-OD  Use record_proofs=2 to enable the additional proof checks"
end
\<close>

end
