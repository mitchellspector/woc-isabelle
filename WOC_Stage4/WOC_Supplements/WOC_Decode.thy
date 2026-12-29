theory WOC_Decode
  imports WOC_Ranks
begin

section \<open>Reconstructing the cover inside an inner model\<close>

text \<open>
  In the following definitions N is the predicate for the inner model.
  All searches for sets and function spaces are restricted to N.
  Ordinal arithmetic, bounded tests on given sets, image, pairing, and
  formation of the displayed graphs on given domains are absolute.
  In particular the only inputs to the final decoder will be N, the
  ordinal parameter and the code. No ambient cover or rank map is an input.
\<close>

definition local_omega1 :: "(i \<Rightarrow> o) \<Rightarrow> i"
  where "local_omega1(N) \<equiv> \<mu> a. \<not> (\<exists>f. N(f) \<and> f \<in> inj(a,\<omega>))"

lemma model_omega1:
  assumes ass: "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
  shows "local_omega1(N) = csucc(\<omega>)"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using ass by (rule model_setting)
  let ?k = "csucc(\<omega>)"
  show ?thesis unfolding local_omega1_def
  proof (rule Least_equality)
    show "\<not> (\<exists>f. N(f) \<and> f \<in> inj(?k,\<omega>))"
    proof
      assume "\<exists>f. N(f) \<and> f \<in> inj(?k,\<omega>)"
      then have "?k \<lesssim> \<omega>" unfolding lepoll_def by blast
      then have "|?k| \<le> \<omega>" by (rule lepoll_cardinal_le [OF _ Ord_nat])
      then have "?k < ?k" using lt_csucc_iff [OF ords(1) Card_nat] by blast
      then show False by blast
    qed
    show "Ord(?k)" by (rule ords)
    fix a assume a: "a < ?k"
    have "|a| \<le> \<omega>" using a lt_csucc_iff [OF lt_Ord [OF a] Card_nat] by blast
    then have "|a| \<lesssim> \<omega>" by (rule le_imp_lepoll)
    moreover have "a \<lesssim> |a|" using Ord_cardinal_eqpoll [OF lt_Ord [OF a]]
      by (blast intro: eqpoll_sym eqpoll_imp_lepoll)
    ultimately have "a \<lesssim> \<omega>" by (blast intro: lepoll_trans)
    then obtain f where f: "f \<in> inj(a,\<omega>)" unfolding lepoll_def by blast
    have aa: "a \<subseteq> ?k" using a by (rule le_imp_subset [OF leI])
    have nn: "\<omega> \<subseteq> ?k" using lt_csucc [OF Ord_nat] by (rule le_imp_subset [OF leI])
    have "f \<subseteq> a \<times> \<omega>" using f by (rule fun_is_rel [OF inj_is_fun])
    then have "N(f)"
    proof (rule N_sub [OF subset_trans])
      show "a \<times> \<omega> \<subseteq> Vset(\<delta>)"
      proof (intro subsetI, elim SigmaE)
        fix x u v assume i: "u \<in> a" and j: "v \<in> \<omega>" and x: "x = \<langle>u,v\<rangle>"
        show "x \<in> Vset(\<delta>)" unfolding x
          by (rule pair_V [OF \<kappa>_V [OF subsetD [OF aa i]] \<kappa>_V [OF subsetD [OF nn j]]])
      qed
    qed
    with f show "\<not> \<not> (\<exists>f. N(f) \<and> f \<in> inj(a,\<omega>))" by blast
  qed
qed

definition local_position :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "local_position(N,A,r) \<equiv> THE h. N(h) \<and>
    (\<exists>b. N(b) \<and> Ord(b) \<and> h \<in> ord_iso(A,r,b,Memrel(b)))"

lemma (in inner) identify_position:
  assumes w: "well_ord(A,r)" and h: "N(ordermap(A,r))"
  shows "local_position(N,A,r) = ordermap(A,r)"
  unfolding local_position_def
proof (rule the_equality)
  have o: "Ord(ordertype(A,r))" by (rule Ord_ordertype [OF w])
  show "N(ordermap(A,r)) \<and> (\<exists>b. N(b) \<and> Ord(b) \<and> ordermap(A,r) \<in> ord_iso(A,r,b,Memrel(b)))"
    using h o N_Ord [OF o] ordertype_ord_iso [OF w] by blast
  fix g assume "N(g) \<and> (\<exists>b. N(b) \<and> Ord(b) \<and> g \<in> ord_iso(A,r,b,Memrel(b)))"
  then obtain b where b: "Ord(b)" and g: "g \<in> ord_iso(A,r,b,Memrel(b))" by blast
  have "ordertype(A,r) = b" using ordertype_eq [OF g well_ord_Memrel [OF b]] ordertype_Memrel [OF b] by simp
  then have "ordermap(A,r) \<in> ord_iso(A,r,b,Memrel(b))" using ordertype_ord_iso [OF w] by simp
  then show "g = ordermap(A,r)" by (rule well_ord_iso_unique [OF w g])
qed

text \<open>R is a relation on dom0. The operation below asks N for a graph
  satisfying the rank equation. It makes no appeal to ambient ranks.\<close>

definition local_ranks :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "local_ranks(N,dom0,R) \<equiv> THE h. N(h) \<and>
     h = (\<lambda>x\<in>dom0. \<Union>y\<in>R-``{x}. succ(h`y))"

lemma identify_ranks:
  assumes w: "wf(R)" and sub: "R \<subseteq> dom0 \<times> dom0" and n: "N(\<lambda>x\<in>dom0. rk(R,x))"
  shows "local_ranks(N,dom0,R) = (\<lambda>x\<in>dom0. rk(R,x))"
proof -
  let ?h = "\<lambda>x\<in>dom0. rk(R,x)"
  let ?p = "\<lambda>g. \<lambda>x\<in>dom0. \<Union>y\<in>R-``{x}. succ(g`y)"
  have d: "y \<in> R-``{x} \<Longrightarrow> y \<in> dom0" for x y using sub by blast
  have eq: "?h = ?p(?h)"
  proof (rule lam_cong [OF refl])
    fix x assume "x \<in> dom0"
    show "rk(R,x) = (\<Union>y\<in>R-``{x}. succ(?h`y))"
      by (subst rk_eq [OF w], rule UN_cong [OF refl]) (simp add: d)
  qed
  show ?thesis unfolding local_ranks_def
  proof (rule the_equality)
    show "N(?h) \<and> ?h = ?p(?h)" using n eq by blast
    fix g assume g: "N(g) \<and> g = ?p(g)"
    have app: "g`x = (\<Union>y\<in>R-``{x}. succ(g`y))" if "x \<in> dom0" for x
    proof -
      from g have ge: "g = ?p(g)" by blast
      have "g`x = ?p(g)`x" by (rule subst_context [where t="\<lambda>u. u`x", OF ge])
      then show ?thesis using that by simp
    qed
    have same: "x \<in> dom0 \<longrightarrow> g`x = rk(R,x)" for x
    proof (rule wf_induct_raw [OF w, where P="\<lambda>x. x \<in> dom0 \<longrightarrow> g`x = rk(R,x)"])
      fix x assume ih: "\<forall>y. \<langle>y,x\<rangle> \<in> R \<longrightarrow> y \<in> dom0 \<longrightarrow> g`y = rk(R,y)"
      show "x \<in> dom0 \<longrightarrow> g`x = rk(R,x)"
      proof
        assume x: "x \<in> dom0"
        show "g`x = rk(R,x)" unfolding app [OF x] rk_eq [OF w, of x]
          proof (rule UN_cong [OF refl])
            fix y assume y: "y \<in> R-``{x}"
            have pair: "\<langle>y,x\<rangle> \<in> R" using y by blast
            have "g`y = rk(R,y)" using ih pair d [OF y] by blast
            then show "succ(g`y) = succ(rk(R,y))" by simp
          qed
      qed
    qed
    have "g = ?p(g)" using g by blast
    also have "?p(g) = ?h"
    proof (rule lam_cong [OF refl])
      fix x assume "x \<in> dom0"
      show "(\<Union>y\<in>R-``{x}. succ(g`y)) = rk(R,x)" unfolding rk_eq [OF w, of x]
        by (rule UN_cong [OF refl]) (simp add: same d)
    qed
    finally show "g = ?h" .
  qed
qed

section \<open>Local construction for a valid code\<close>

text \<open>The auxiliary ordinal k in these definitions will be the
  least ordinal which has no injection into the natural numbers in N.
  The range bound uses the printed supremum of successors.\<close>

definition inside_height :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "inside_height(N,k,q) \<equiv> \<Union>i\<in>k. succ(local_position(N,fst(q`i),snd(q`i)) `` fst(q`i))"

definition inside_space :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "inside_space(N,k,q) \<equiv> {f \<in> k \<rightarrow> inside_height(N,k,q). N(f)}"

definition inside_proj :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_proj(N,g,i,z) \<equiv> \<langle>fst(z) \<inter> Seg(N,g ++ i),snd(z)\<rangle>"

definition inside_pos :: "[i \<Rightarrow> o,i,i,i,i] \<Rightarrow> i"
  where "inside_pos(N,k,g,q,z) \<equiv> \<lambda>i\<in>k.
    local_position(N,fst(q`i),snd(q`i))`inside_proj(N,g,i,z)"

definition inside_less :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_less(N,k,q,A) \<equiv>
    {p \<in> inside_space(N,k,q) \<times> inside_space(N,k,q).
      \<exists>j\<in>k. \<forall>i\<in>A. j \<le> i \<longrightarrow> fst(p)`i < snd(p)`i}"

definition inside_rank :: "[i \<Rightarrow> o,i,i,i,i] \<Rightarrow> i"
  where "inside_rank(N,k,q,A,f) \<equiv>
    local_ranks(N,inside_space(N,k,q),inside_less(N,k,q,A))`f"

definition inside_E :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_E(N,k,q,f) \<equiv>
    {A \<in> {B \<in> Pow(k). N(B)}. unbounded_in(k,A) \<and> inside_rank(N,k,q,A,f) = inside_rank(N,k,q,k,f)}"

definition inside_C :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_C(N,k,g,q) \<equiv>
    {z \<in> Seg(N,succ(g ++ k)) \<times> {f \<in> \<omega> \<rightarrow> \<omega>. N(f)}.
      (\<forall>i\<in>k. inside_proj(N,g,i,z) \<in> fst(q`i)) \<and> inside_E(N,k,q,inside_pos(N,k,g,q,z)) \<in> fst(q`k)}"

definition inside_bound :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_bound(N,k,g,q) \<equiv> \<Union>z\<in>inside_C(N,k,g,q). succ(inside_rank(N,k,q,k,inside_pos(N,k,g,q,z)))"

definition inside_key :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_key(N,k,g,q) \<equiv> \<lambda>z\<in>inside_C(N,k,g,q).
    \<langle>inside_rank(N,k,q,k,inside_pos(N,k,g,q,z)),inside_E(N,k,q,inside_pos(N,k,g,q,z))\<rangle>"

definition inside_R :: "[i \<Rightarrow> o,i,i,i] \<Rightarrow> i"
  where "inside_R(N,k,g,q) \<equiv> rvimage(inside_C(N,k,g,q), inside_key(N,k,g,q),
    rmult(inside_bound(N,k,g,q),Memrel(inside_bound(N,k,g,q)),fst(q`k),snd(q`k)))"

definition decode_Z :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "decode_Z(N,g,q) \<equiv> \<langle>inside_C(N,local_omega1(N),g,q),inside_R(N,local_omega1(N),g,q)\<rangle>"

definition decode_X :: "[i \<Rightarrow> o,i,i] \<Rightarrow> i"
  where "decode_X(N,g,q) \<equiv>
    \<langle>{fst(z). z \<in> fst(decode_Z(N,g,q))},first_occ(fst(decode_Z(N,g,q)),snd(decode_Z(N,g,q)),\<lambda>z. fst(z))\<rangle>"


context coded_cover
begin

abbreviation printed_height :: i
 where "printed_height \<equiv> \<Union>i\<in>\<kappa>. succ(ordertype(fld(u,i),rel(u,i)))"

lemma recovered_positions:
  assumes i: "i \<in> \<kappa>"
  shows "local_position(N,fst(u`i),snd(u`i)) = ordermap(fld(u,i),rel(u,i))"
proof -
  have Ni: "N(i)" using mem_N [OF i N_ords(1)] .
  have h: "N(posn`i)" by (rule N_by, intro closure FN_const [OF N_posn] FN_const [OF Ni])
  have m: "N(ordermap(fld(u,i),rel(u,i)))" using h i by (simp add: posn_def)
  show ?thesis using identify_position [OF codeD(1) [OF u i] m] unfolding fld_def rel_def .
qed

lemma recovered_height: "inside_height(N,\<kappa>,u) = printed_height"
  unfolding inside_height_def ordertype_def
  by (rule UN_cong [OF refl]) (simp only: recovered_positions [unfolded fld_def] fld_def)

lemma small_levels: assumes i: "i \<in> \<kappa>"
  shows "Seg(N,\<gamma> ++ i) = Vset(\<gamma> ++ i)"
proof -
  have sb: "Vset(\<gamma> ++ i) \<subseteq> Vset(\<delta>)" by (rule V_step [OF leI [OF ltI [OF i ords(1)]]])
  have h: "N(x)" if x: "x \<in> Vset(\<gamma> ++ i)" for x
  proof -
    have "x \<in> Vset(\<delta>)" by (rule subsetD [OF sb x])
    then have "x \<subseteq> Vset(\<delta>)" using Transset_Vset [of \<delta>] unfolding Transset_def by blast 
    then show ?thesis by (rule N_sub)
  qed
  show ?thesis unfolding Seg_def using h by blast
qed

lemma recovered_proj: "i \<in> \<kappa> \<Longrightarrow> inside_proj(N,\<gamma>,i,z) = proj(i,z)"
  unfolding inside_proj_def proj_def by (simp only: small_levels)

lemma recovered_pos: "inside_pos(N,\<kappa>,\<gamma>,u,z) = pos(u,z)"
  unfolding inside_pos_def pos_def
  by (rule lam_cong [OF refl]) (simp only: recovered_positions recovered_proj)

lemma printed_setup: "rank_setup(\<kappa>,printed_height)"
proof -
  have l: "Ord(ordertype(fld(u,i),rel(u,i)))" if "i \<in> \<kappa>" for i
    using codeD(1) [OF u that] by (rule Ord_ordertype)
  have o: "Ord(printed_height)" using l by (intro Ord_UN Ord_succ)
  have k0: "0 \<in> \<kappa>" using Limit_has_0 [OF lim] by (rule ltD)
  have "0 \<in> succ(ordertype(fld(u,0),rel(u,0)))" using Ord_0_le [OF l [OF k0]] by (rule ltD)
  with k0 have zero: "0 \<in> printed_height" by (rule UN_I)
  show ?thesis using dc lim bnd o zero by unfold_locales
qed

lemma decoded_space:
  assumes F: "N(\<kappa> \<rightarrow> printed_height)"
  shows "inside_space(N,\<kappa>,u) = (\<kappa> \<rightarrow> printed_height)"
  unfolding inside_space_def recovered_height using mem_N [OF _ F] by blast

lemma decoded_less:
  assumes F: "N(\<kappa> \<rightarrow> printed_height)"
  shows "inside_less(N,\<kappa>,u,A) = less_mod(\<kappa>,printed_height,A)"
  unfolding inside_less_def decoded_space [OF F] less_mod_def ..

lemma decoded_ranks:
  assumes F: "N(\<kappa> \<rightarrow> printed_height)" and A: "unbounded_in(\<kappa>,A)"
  shows "local_ranks(N,inside_space(N,\<kappa>,u),inside_less(N,\<kappa>,u,A))
          = (\<lambda>f\<in>\<kappa> \<rightarrow> printed_height. rank_on(\<kappa>,printed_height,A,f))"
proof -
  interpret rs: rank_setup \<kappa> printed_height by (rule printed_setup)
  have n: "N(\<lambda>f\<in>\<kappa> \<rightarrow> printed_height. rank_on(\<kappa>,printed_height,A,f))"
    by (rule ranks_in_N [OF rs.Ord_\<theta> rs.\<theta>0 F A])
  show ?thesis unfolding decoded_space [OF F] decoded_less [OF F] rank_on_def
    by (rule identify_ranks [where N=N, OF rs.wf_less_mod [OF A] _ n [unfolded rank_on_def]]) (unfold less_mod_def, blast)
qed

lemma recovered_scores:
  assumes F: "N(\<kappa> \<rightarrow> printed_height)" and z: "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i)"
  shows "inside_rank(N,\<kappa>,u,\<kappa>,inside_pos(N,\<kappa>,\<gamma>,u,z)) = rnk(u,z)"
    and "inside_E(N,\<kappa>,u,inside_pos(N,\<kappa>,\<gamma>,u,z)) = sets(u,z)"
proof -
  interpret rs: rank_setup \<kappa> printed_height by (rule printed_setup)
  note cmp = paper_rank_comparison [OF u z refl]
  note p = cmp(2)
  have val: "inside_rank(N,\<kappa>,u,A,pos(u,z)) = rank_on(\<kappa>,printed_height,A,pos(u,z))"
    if a: "unbounded_in(\<kappa>,A)" for A
    unfolding inside_rank_def decoded_ranks [OF F a] using p by simp
  show "inside_rank(N,\<kappa>,u,\<kappa>,inside_pos(N,\<kappa>,\<gamma>,u,z)) = rnk(u,z)"
    unfolding recovered_pos val [OF rs.unbounded_all] by (rule cmp(4))
  have powers: "{B \<in> Pow(\<kappa>). N(B)} = Pow(\<kappa>)" using mem_N [OF _ N_Pow_\<kappa>] by blast
  have "inside_E(N,\<kappa>,u,pos(u,z)) = full_rank_sets(\<kappa>,printed_height,pos(u,z))"
    unfolding inside_E_def powers full_rank_sets_def val [OF rs.unbounded_all]
    by (rule Collect_cong [OF refl]) (simp add: val)
  then show "inside_E(N,\<kappa>,u,inside_pos(N,\<kappa>,\<gamma>,u,z)) = sets(u,z)"
    unfolding recovered_pos using cmp(5) by simp
qed

lemma recovered_cover:
  assumes F: "N(\<kappa> \<rightarrow> printed_height)"
  shows "inside_C(N,\<kappa>,\<gamma>,u) = cov(u)" and "inside_R(N,\<kappa>,\<gamma>,u) = cov_order(u)"
proof -
  have S1: "Seg(N,succ(\<gamma> ++ \<kappa>)) = X" unfolding Seg_def using mem_N [OF _ NX] by blast
  have S2: "{f \<in> \<omega> \<rightarrow> \<omega>. N(f)} = (\<omega> \<rightarrow> \<omega>)" using mem_N [OF _ N_Baire] by blast
  have ok: "(\<forall>i\<in>\<kappa>. inside_proj(N,\<gamma>,i,z) \<in> fst(u`i)) \<longleftrightarrow> (\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(u,i))" for z
    unfolding fld_def by (simp add: recovered_proj)
  have fd: "fst(u`\<kappa>) = fld(u,\<kappa>)" "snd(u`\<kappa>) = rel(u,\<kappa>)" unfolding fld_def rel_def by simp_all
  show c: "inside_C(N,\<kappa>,\<gamma>,u) = cov(u)"
    unfolding inside_C_def S1 S2 cov_def if_P [OF u] ok fd
    by (rule Collect_cong [OF refl]) (simp add: recovered_scores(2) [OF F])
  have b: "inside_bound(N,\<kappa>,\<gamma>,u) = bound(u)" unfolding inside_bound_def c bound_def
    by (rule UN_cong [OF refl]) (simp only: recovered_scores(1) [OF F covD(3)])
  have k: "inside_key(N,\<kappa>,\<gamma>,u) = key(u)" unfolding inside_key_def c key_def
    by (rule lam_cong [OF refl]) (simp only: recovered_scores [OF F covD(3)])
  show "inside_R(N,\<kappa>,\<gamma>,u) = cov_order(u)" unfolding inside_R_def cov_order_def c k b fd ..
qed

end

theorem Lemma_6_1_decoded:
  assumes ass: "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
   and q: "q \<in> VV(\<gamma>)"
   and code: "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i), snd(q`i))"
  shows "decode_Z(N,\<gamma>,q) = Cover(\<gamma>)`q"
    and "decode_X(N,\<gamma>,q) = CoverX(\<gamma>)`q"
    and "N(decode_Z(N,\<gamma>,q))" and "N(decode_X(N,\<gamma>,q))"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using ass by (rule model_setting)
  have g: "good(q)" using q code unfolding VV_def code_def fld_def rel_def by blast
  interpret coded_cover "csucc(\<omega>)" \<gamma> N q using g by (rule good_cover)
  have F: "N(csucc(\<omega>) \<rightarrow> printed_height)" unfolding fld_def rel_def by (rule Lemma_6_1_ranks(1) [OF ass q code refl])
  have e: "decode_Z(N,\<gamma>,q) = \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>"
    unfolding decode_Z_def model_omega1 [OF ass] recovered_cover [OF F] Cov_def Cov_order_def ..
  have h: "decode_X(N,\<gamma>,q) = \<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>"
    unfolding decode_X_def e CovX_def CovX_order_def by simp
  show "decode_Z(N,\<gamma>,q) = Cover(\<gamma>)`q" using q e by (simp add: Cover_def)
  show "decode_X(N,\<gamma>,q) = CoverX(\<gamma>)`q" using q h by (simp add: CoverX_def)
  show "N(decode_Z(N,\<gamma>,q))" unfolding e
    by (rule N_by, intro closure FN_const [OF Lemma_6_1(2) [OF ass q]] FN_const [OF Lemma_6_1(3) [OF ass q]])
  show "N(decode_X(N,\<gamma>,q))" unfolding h
    by (rule N_by, intro closure FN_const [OF Lemma_6_1_for_X(2) [OF ass q]] FN_const [OF Lemma_6_1_for_X(3) [OF ass q]])
qed

lemma decoded_functions:
  "function(Cover(\<gamma>))" "domain(Cover(\<gamma>)) = VV(\<gamma>)"
  "function(CoverX(\<gamma>))" "domain(CoverX(\<gamma>)) = VV(\<gamma>)"
  unfolding Cover_def CoverX_def by (simp_all add: function_lam)


theorem Lemma_6_1_ranks_decoded:
  assumes ass: "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
    and q: "q \<in> VV(\<gamma>)"
    and code: "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i), snd(q`i))"
    and h: "\<theta> = (\<Union>i\<in>csucc(\<omega>). succ(ordertype(fst(q`i), snd(q`i))))"
  shows "local_omega1(N) = csucc(\<omega>)"
    and "inside_height(N,local_omega1(N),q) = \<theta>"
    and "inside_space(N,local_omega1(N),q) = (csucc(\<omega>) \<rightarrow> \<theta>)"
    and "unbounded_in(csucc(\<omega>),A) \<Longrightarrow>
      local_ranks(N,inside_space(N,local_omega1(N),q),inside_less(N,local_omega1(N),q,A)) =
        (\<lambda>f\<in>csucc(\<omega>) \<rightarrow> \<theta>. rank_on(csucc(\<omega>),\<theta>,A,f))"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using ass by (rule model_setting)
  have g: "good(q)" using q code unfolding VV_def code_def fld_def rel_def by blast
  interpret coded_cover "csucc(\<omega>)" \<gamma> N q using g by (rule good_cover)
  have E: "\<theta> = printed_height" unfolding fld_def rel_def by (rule h)
  have F: "N(csucc(\<omega>) \<rightarrow> printed_height)" unfolding fld_def rel_def by (rule Lemma_6_1_ranks(1) [OF ass q code refl])
  show k: "local_omega1(N) = csucc(\<omega>)" by (rule model_omega1 [OF ass])
  show "inside_height(N,local_omega1(N),q) = \<theta>" unfolding k E by (rule recovered_height)
  show "inside_space(N,local_omega1(N),q) = (csucc(\<omega>) \<rightarrow> \<theta>)" unfolding k E by (rule decoded_space [OF F])
  show "unbounded_in(csucc(\<omega>),A) \<Longrightarrow>
      local_ranks(N,inside_space(N,local_omega1(N),q),inside_less(N,local_omega1(N),q,A)) =
        (\<lambda>f\<in>csucc(\<omega>) \<rightarrow> \<theta>. rank_on(csucc(\<omega>),\<theta>,A,f))"
    unfolding k E by (rule decoded_ranks [OF F])
qed

section \<open>The specific code constructed from W\<close>

text \<open>The next proof adapts the proof of covered in Corollary_5_6
  by Claude Opus 5.6. We retain the actual witness and its validity
  even when the input set is empty. Neither the input nor its order
  is required to be in N.\<close>

context cover_construction
begin

definition paper_code :: "[i,i] \<Rightarrow> i"
  where "paper_code(W,s) \<equiv>
    let L = (\<lambda>i. \<langle>{proj(i,z). z \<in> W}, first_occ(W, s, \<lambda>z. proj(i,z))\<rangle>);
        q1 = (\<lambda>i\<in>\<kappa>. L(i));
        M = \<langle>{sets(q1,z). z \<in> W}, first_occ(W, s, \<lambda>z. sets(q1,z))\<rangle>
    in (\<lambda>i\<in>succ(\<kappa>). if i \<in> \<kappa> then L(i) else M)"

lemma certified_code:
  assumes W: "W \<subseteq> Z" and s: "well_ord(W,s)"
  shows "paper_code(W,s) \<in> X \<and> code(paper_code(W,s)) \<and> W \<subseteq> cov(paper_code(W,s))"
proof -
  let ?L = "\<lambda>i. \<langle>{proj(i,z). z \<in> W}, first_occ(W, s, \<lambda>z. proj(i,z))\<rangle>"
  let ?q1 = "\<lambda>i\<in>\<kappa>. ?L(i)"
  let ?M = "\<langle>{sets(?q1,z). z \<in> W}, first_occ(W, s, \<lambda>z. sets(?q1,z))\<rangle>"
  let ?q = "\<lambda>i\<in>succ(\<kappa>). if i \<in> \<kappa> then ?L(i) else ?M"
  have qi: "?q`i = ?L(i)" "?q1`i = ?L(i)" if "i \<in> \<kappa>" for i using that succI2 [OF that] by simp_all
  have q\<kappa>: "?q`\<kappa> = ?M" using succI1 [of \<kappa>] by (simp add: mem_not_refl)
  have f: "fld(?q,i) = {proj(i,z). z \<in> W}" "rel(?q,i) = first_occ(W, s, \<lambda>z. proj(i,z))"
    "fld(?q1,i) = {proj(i,z). z \<in> W}" "rel(?q1,i) = first_occ(W, s, \<lambda>z. proj(i,z))" if "i \<in> \<kappa>" for i
    unfolding fld_def rel_def qi [OF that] by simp_all
  have f\<kappa>: "fld(?q,\<kappa>) = {sets(?q1,z). z \<in> W}" "rel(?q,\<kappa>) = first_occ(W, s, \<lambda>z. sets(?q1,z))"
    unfolding fld_def rel_def q\<kappa> by simp_all
  have same: "sets(?q,z) = sets(?q1,z)" for z
  proof -
    have "height(?q) = height(?q1)" unfolding height_def using f by simp
    moreover have "pos(?q,z) = pos(?q1,z)" unfolding pos_def using f by simp
    ultimately show ?thesis by (simp add: sets_def)
  qed
  have code: "code(?q)" unfolding code_def
  proof
    fix i assume "i \<in> succ(\<kappa>)"
    then consider "i \<in> \<kappa>" | "i = \<kappa>" by blast
    then show "well_ord(fld(?q,i), rel(?q,i))"
    proof cases
      case 1 then show ?thesis unfolding f(1,2) [OF 1] by (intro first_occ_wo s)
    next
      case 2 show ?thesis unfolding 2 f\<kappa> by (rule first_occ_wo [OF s])
    qed
  qed
  have "W \<subseteq> cov(?q)"
  proof
    fix z assume z: "z \<in> W"
    have "\<forall>i\<in>\<kappa>. proj(i,z) \<in> fld(?q,i)"
    proof
      fix i assume i: "i \<in> \<kappa>"
      show "proj(i,z) \<in> fld(?q,i)" unfolding f(1) [OF i] using z by (rule RepFunI)
    qed
    moreover have "sets(?q,z) \<in> fld(?q,\<kappa>)" unfolding f\<kappa> same using z by (rule RepFunI)
    ultimately show "z \<in> cov(?q)" using code z W by (auto simp: cov_def)
  qed
  moreover have "?q \<in> X" unfolding X_eq
  proof (rule PowI, rule subsetI)
    have \<kappa>V: "\<kappa> \<in> Vset(\<delta>)" by (rule V_ord [OF \<kappa>\<delta>])
    have \<omega>V: "\<omega> \<in> Vset(\<delta>)" using ltI [OF \<omega>\<kappa> ords(1)] \<kappa>\<delta> by (intro V_ord) (rule lt_trans)
    have BV: "\<omega> \<rightarrow> \<omega> \<in> Vset(\<delta>)" using \<omega>V \<omega>V Limit_\<delta> Transset_0 by (rule fun_in_VLimit)
    have pr: "\<langle>a,r\<rangle> \<in> Vset(\<delta>)" if a: "a \<subseteq> b" and b: "b \<in> Vset(\<delta>)" and r: "r \<subseteq> a \<times> a" for a b r
    proof -
      have aV: "a \<in> Vset(\<delta>)" using b a by (rule V_sub)
      have "a \<times> a \<in> Vset(\<delta>)" using aV aV Limit_\<delta> Transset_0 by (rule prod_in_VLimit)
      then have "r \<in> Vset(\<delta>)" using r by (rule V_sub)
      with aV show ?thesis using Limit_\<delta> by (rule Pair_in_VLimit)
    qed
    fix c assume "c \<in> ?q"
    then obtain i where i: "i \<in> succ(\<kappa>)" and c: "c = \<langle>i, if i \<in> \<kappa> then ?L(i) else ?M\<rangle>" by (auto elim: lamE)
    have "i \<le> \<kappa>" using i ords(1) by (intro ltI) simp_all
    then have "i < \<delta>" using \<kappa>\<delta> by (rule lt_trans1)
    then have iV: "i \<in> Vset(\<delta>)" by (rule V_ord)
    have LV: "?L(i) \<in> Vset(\<delta>)" if ik: "i \<in> \<kappa>"
    proof (rule pr [OF _ _ first_occ_sub])
      show "{proj(i,z). z \<in> W} \<subseteq> Pow(Vset(\<gamma> ++ i)) \<times> (\<omega> \<rightarrow> \<omega>)" using W by (auto simp: proj_def)
      have "\<gamma> ++ i < \<delta>" using ltI [OF ik ords(1)] by (rule oadd_lt_mono2)
      then have "Pow(Vset(\<gamma> ++ i)) \<in> Vset(\<delta>)" using Limit_\<delta> Transset_0 by (intro Pow_in_VLimit V_mem)
      then show "Pow(Vset(\<gamma> ++ i)) \<times> (\<omega> \<rightarrow> \<omega>) \<in> Vset(\<delta>)" using BV Limit_\<delta> Transset_0 by (rule prod_in_VLimit)
    qed
    have MV: "?M \<in> Vset(\<delta>)"
    proof (rule pr [OF _ _ first_occ_sub])
      show "{sets(?q1,z). z \<in> W} \<subseteq> Pow(Pow(\<kappa>))" by (auto simp: sets_def full_rank_sets_def)
      show "Pow(Pow(\<kappa>)) \<in> Vset(\<delta>)" using \<kappa>V Limit_\<delta> Transset_0 by (intro Pow_in_VLimit)
    qed
    have "(if i \<in> \<kappa> then ?L(i) else ?M) \<in> Vset(\<delta>)"
    proof (cases "i \<in> \<kappa>")
      case True
      show ?thesis unfolding if_P [OF True] using True by (rule LV)
    next
      case False
      show ?thesis unfolding if_not_P [OF False] by (rule MV)
    qed
    with iV show "c \<in> Vset(\<delta>)" unfolding c using Limit_\<delta> by (rule Pair_in_VLimit)
  qed
  ultimately show ?thesis using code unfolding paper_code_def Let_def by (intro conjI)
qed

end


definition code_Z :: "[i,i,i] \<Rightarrow> i"
  where "code_Z(g,W,s) \<equiv> cover_construction.paper_code(csucc(\<omega>),g,W,s)"

definition code_X :: "[i,i,i] \<Rightarrow> i"
  where "code_X(g,W,s) \<equiv>
     let D = W \<times> {\<lambda>n\<in>\<omega>. 0}
     in code_Z(g,D,rvimage(D,\<lambda>z\<in>D. fst(z),s))"

theorem Lemma_6_1_Z:
  assumes ass: "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
    and W: "W \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" "well_ord(W,s)" and q: "q = code_Z(\<gamma>,W,s)"
  shows "q \<in> VV(\<gamma>)" "N(q)" "W \<subseteq> Cov(\<gamma>,q)" "well_ord(Cov(\<gamma>,q),Cov_order(\<gamma>,q))"
    "decode_Z(N,\<gamma>,q) = \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>" "N(decode_Z(N,\<gamma>,q))"
    "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i),snd(q`i))"
proof -
  interpret cover_in_model "csucc(\<omega>)" \<gamma> N using ass by (rule model_setting)
  have c: "q \<in> X \<and> code(q) \<and> W \<subseteq> cov(q)" unfolding q code_Z_def
    by (rule certified_code [OF W [unfolded VV_def]])
  show t: "q \<in> VV(\<gamma>)" using c unfolding VV_def by blast
  show "N(q)" using t ass(4) by (rule mem_N)
  show "W \<subseteq> Cov(\<gamma>,q)" using c unfolding Cov_def by blast
  show "well_ord(Cov(\<gamma>,q),Cov_order(\<gamma>,q))" by (rule Cov_facts(2) [OF ass(1,2)])
  show v: "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i),snd(q`i))"
    using c unfolding code_def fld_def rel_def by blast
  note d = Lemma_6_1_decoded [OF ass t v]
  show "decode_Z(N,\<gamma>,q) = \<langle>Cov(\<gamma>,q),Cov_order(\<gamma>,q)\<rangle>" unfolding d(1) Cover_def using t by simp
  show "N(decode_Z(N,\<gamma>,q))" by (rule d(3))
qed

theorem Lemma_6_1_X:
  assumes ass: "DC" "csucc(\<omega>) \<le> \<gamma>" "inner_model(N)" "N(VV(\<gamma>))"
    and W: "W \<subseteq> VV(\<gamma>)" "well_ord(W,s)" and q: "q = code_X(\<gamma>,W,s)"
  shows "q \<in> VV(\<gamma>)" "N(q)" "W \<subseteq> CovX(\<gamma>,q)" "well_ord(CovX(\<gamma>,q),CovX_order(\<gamma>,q))"
    "decode_X(N,\<gamma>,q) = \<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>" "N(decode_X(N,\<gamma>,q))"
    "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i),snd(q`i))"
proof -
  let ?o = "\<lambda>n\<in>\<omega>. 0" and ?h = "\<lambda>z\<in>W \<times> {\<lambda>n\<in>\<omega>. 0}. fst(z)"
  have "?o \<in> \<omega> \<rightarrow> \<omega>" by (rule lam_type) simp
  then have 1: "W \<times> {?o} \<subseteq> VV(\<gamma>) \<times> (\<omega> \<rightarrow> \<omega>)" using W(1) by blast
  have "?h \<in> inj(W \<times> {?o}, W)" unfolding inj_def by (auto intro: lam_type)
  then have 2: "well_ord(W \<times> {?o}, rvimage(W \<times> {?o}, ?h, s))" using W(2) by (rule well_ord_rvimage)
  note z = Lemma_6_1_Z [OF ass 1 2 q [unfolded code_X_def Let_def]]
  show "q \<in> VV(\<gamma>)" "N(q)" "\<forall>i\<in>succ(csucc(\<omega>)). well_ord(fst(q`i),snd(q`i))" by (rule z)+
  show "W \<subseteq> CovX(\<gamma>,q)" unfolding CovX_def
  proof
    fix x assume "x \<in> W"
    then have "\<langle>x,?o\<rangle> \<in> Cov(\<gamma>,q)" using z(3) by blast
    then have "fst(\<langle>x,?o\<rangle>) \<in> {fst(z). z \<in> Cov(\<gamma>,q)}" by (rule RepFunI)
    then show "x \<in> {fst(z). z \<in> Cov(\<gamma>,q)}" by simp
  qed
  show "well_ord(CovX(\<gamma>,q),CovX_order(\<gamma>,q))" by (rule CovX_facts(2) [OF ass(1,2)])
  note d = Lemma_6_1_decoded [OF ass z(1) z(7)]
  show "decode_X(N,\<gamma>,q) = \<langle>CovX(\<gamma>,q),CovX_order(\<gamma>,q)\<rangle>" unfolding d(2) CoverX_def using z(1) by simp
  show "N(decode_X(N,\<gamma>,q))" by (rule d(4))
qed

thm_oracles Lemma_6_1_decoded decoded_functions Lemma_6_1_ranks_decoded Lemma_6_1_Z Lemma_6_1_X

end
