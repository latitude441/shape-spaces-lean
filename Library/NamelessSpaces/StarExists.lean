/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LargeHosts.OwnCaps
public import Library.NamelessSpaces.CutStar
public import Library.NamelessSpaces.StarOwn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.4 with stars that have hosts of every large size (Section 2.4, last paragraph, and Section 4.1).
1. A star that is good in this sense stays good under a rational linear bijection, also after its forms p_i are multiplied by positive rational numbers (`own_tr`): move the family of stars by the bijection, take the hosts there, and move them back.
2. All stars near a good star with the same form h are good (`own_open`): half of the number epsilon serves for each star that is nearer than the other half.
3. The host theorem says that good stars are dense in the families p + c(p)h. The proof of Lemma 3.4 uses only these three facts and finite intersections of open dense sets, so it gives the lemma for this sense of the word good (`lem_starX`).

=== FIDELITY
Printed (Section 2.4): "All stars near a good star are good, and so is the image of a good star under a rational linear bijection of E, also after its forms p_i are multiplied by positive rational numbers [MF, Proposition A.2(ii)]."
Lean: `own_open` says it for stars with the same form h; `own_tr` for the image under a rational linear bijection, with positive rational factors at the p_i and no factor at h. This is what the proof of Lemma 3.4 needs. The print allows also a change of h.
Printed (Lemma 3.4(b)): "For each v in V_0 the family sigma_v[y]=(h_v[y];I_v[y]), y in S, is a family of stars that has hosts for each N."
Lean: `lem_starX` has the conclusion of `lem_star` with hosts from one shape for all large sizes, such that a vertex on h = 0 or on a p_i = 0 is a cap, which is (L2).
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `lem_starX` SAME as Lemma 3.4 (a) and (b) in cone form, for an abstract incidence table and not for a G-carrier. `own_open` WEAKER: missing are the stars with another form h. `own_tr` SAME for the clause on the images.
A second reading adds that the word good in `own_open` and `own_tr` is not the printed one: here it asks for hosts from one explicit list of vectors, and the print asks for hosts with a large layout, (L1) to (L8). No theorem of this file relates the two.
The printed sentence with the printed definition is `MarkedFacets.LargeLayouts.proposition_A_2_ii`.
-/

section
open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W.Big
open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls PT4.Fdm.W
open PT4.Dim (F5 FF Ix Base one)
open PT4.Arith (Ell)
open PT4.Fp PT4.Fa
open PT4.Fm (IsRat)
open PT4.Pa (iv eqm iv_mul mul_iv box box1 box_nhds)

/-- strong good stars with the clause under rational linear bijections and rational positive factors (as `strong_tr`) -/
theorem own_tr {r : ℕ} {I : Type} [Fintype I] {h h' : EV (r + 5)} {p p' : I → EV (r + 5)} (G : FGoodStarO h p) (S' : Star h' p') {M : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : FGoodStarO h' p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have c1 : Continuous fun h : EV (r + 5) => h ᵥ* M := continuous_pi fun j => show Continuous fun h : EV (r + 5) => ∑ i, h i * M i j by fun_prop
  have c2 : Continuous fun (p : I → EV (r + 5)) e => b e • (p e ᵥ* M) := by
    refine continuous_pi fun e => ?_
    exact (c1.comp (continuous_apply e)).const_smul (b e)
  have n1 : {q : EV (r + 5) | ∀ a, |(q ᵥ* M) a - h a| < ε} ∈ 𝓝 h' := by
    have := box_nhds (ι := Unit) (fun _ => h' ᵥ* M) ε0
    have c3 : Continuous fun (q : EV (r + 5)) (_ : Unit) => q ᵥ* M := continuous_pi fun _ => c1
    refine (c3.continuousAt.eventually this).mono fun q hq a => ?_
    rw [← hh]; exact hq () a
  have n2 : {q : I → EV (r + 5) | ∀ e a, |(b e • (q e ᵥ* M)) a - p e a| < ε} ∈ 𝓝 p' := by
    have := box_nhds (fun e => b e • (p' e ᵥ* M)) ε0
    refine (c2.continuousAt.eventually this).mono fun q hq e a => ?_
    rw [← hp]; exact hq e a
  obtain ⟨ε1, e1, B1⟩ := box1 n1
  obtain ⟨ε2, e2, B2⟩ := box n2
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV (r + 5)), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  have := H s E H' hne (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV (r + 5)), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact this.gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => _root_.one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]

/-- they are open among the stars with the same form h (as `strong_open`) -/
theorem own_open {r : ℕ} {I : Type} [Fintype I] {h : EV (r + 5)} {p : I → EV (r + 5)} (G : FGoodStarO h p) : ∀ᶠ p' in 𝓝 p, Star h p' → FGoodStarO h p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  filter_upwards [box_nhds p (half_pos ε0)] with p' hp' S
  refine ⟨S, ε / 2, half_pos ε0, fun s _ E H' hne hj pj ah ap nh np => H s E H' hne hj pj ah ap (fun j a => (nh j a).trans (half_lt_self ε0)) fun j e a => ?_⟩
  calc |pj j e a - p e a| = |(pj j e a - p' e a) + (p' e a - p e a)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (np j e a) (hp' e a)
    _ = ε := add_halves ε

end PT4.Fdm.W.Big

end

section
open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.St
open PT4.Dm PT4.Fp PT4.Jc PT4.Syd PT4.Gf
open PT4.Fdm (TabR TabR.rel tab_open)
open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5 dns)
open PT4.Pa (iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

/-- good stars in the strong sense -/
def FGoodStarX {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedX E H h p

/-- the host theorem in the strong sense, for `m = r + 5` -/
def FamHostX (m : ℕ) : Prop := (∃ r, m = r + 5) ∧ ∀ (I : Type) [Fintype I] (h0 : EV m) (p0 : I → EV m) (c : (I → EV m) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → EV m | FGoodStarX h0 fun e => p e + c p e • h0})

theorem goodX_iff {r : ℕ} {I : Type} [Fintype I] {h : EV (r + 5)} {p : I → EV (r + 5)} : FGoodStarX h p ↔ PT4.Fdm.W.Big.FGoodStarO h p := by
  unfold FGoodStarX PT4.Fdm.W.Big.FGoodStarO; simp only [servedX_iff]

theorem famX (r : ℕ) : FamHostX (r + 5) := ⟨⟨r, rfl⟩, fun I _ h0 p0 c hc S =>
  closure_mono (interior_mono fun _ hp => goodX_iff.2 hp) (PT4.Fdm.W.Big.families_host_own r I h0 p0 c hc S)⟩

/-- good stars stay good under a rational linear bijection and rational positive factors -/
theorem goodX_tr {m : ℕ} (hm : ∃ r, m = r + 5) {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarX h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : FGoodStarX h' p' := by
  obtain ⟨r, rfl⟩ := hm
  exact goodX_iff.2 (PT4.Fdm.W.Big.own_tr (goodX_iff.1 G) S' hM Ma b0 ba hh hp)

/-- being good is open -/
theorem goodX_open {m : ℕ} (hm : ∃ r, m = r + 5) {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarX h p) : ∀ᶠ p' in 𝓝 p, Star h p' → FGoodStarX h p' := by
  obtain ⟨r, rfl⟩ := hm
  exact (PT4.Fdm.W.Big.own_open (goodX_iff.1 G)).mono fun p' k S => goodX_iff.2 (k S)

theorem FServedX.gl {m : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I : Type} [Fintype I] {h h' : Basic E H → EV m} {p p' : Basic E H → I → EV m} (D : FServedX E H h' p')
    {M : Basic E H → Matrix (Fin m) (Fin m) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : FServedX E H h p := by
  obtain ⟨r, rfl, k⟩ := D
  exact servedX_iff.2 (PT4.Fdm.W.Big.FServedO.gl (servedX_iff.1 ⟨r, rfl, k⟩) Md Mr a b a0 b0 hh hp)

section
variable {D : ℕ} {J : Type} [Fintype J] {ρ : J → Type} [∀ a, Fintype (ρ a)] {η δ : ℝ} {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)}

/-- one corner -/
theorem good_oneX (hD : 2 ≤ D) (DH : FamHostX (D + 2)) (Q : QPJ ax q) {τ0 : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarX (hz D) (LSD q τ) := by
  set p0 := LSD q τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH.2 (Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a)) (hz D) p0 (cc ax) (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc ax p0 e • (hz D)) = LSD q τ0 := by funext e; rw [hp0, cc_LS Q]; simp
    rw [this]; exact star_LSD Q hD h0.self_of_nhds)
  have t0 : tt ax q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS Q, LSD_q Q, LSD_4]; ring
  have tc : ContinuousAt (tt ax q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS Q, LSD_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS Q, LSD_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarX (hz D) (gg ax p) := interior_subset h4
  refine ⟨tt ax q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hz D) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
    · rw [hz_c]; exact one_mem _
  have Fa : ∀ i j, Fr p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by have := rq_rat (1 / 40); push_cast at this; exact this) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Fr_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, cc ax p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, (gg ax p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (ax a).castSucc = 0 := fun a r => by
    rw [gg, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (ax a).castSucc + cc ax p (.inr ⟨a, r⟩) * (hz D) (ax a).castSucc = 0
    have : (hz D) (ax a).castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine goodX_tr DH.1 G (star_LSD Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr ⟨a, r⟩ => -(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV (D + 2)) ᵥ* Fr p) = p (.inl m) + (0 : ℝ) • (hz D)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Fr_c p m
    · show (-(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSD q (tt ax q p) (.inr ⟨a, r⟩) ᵥ* Fr p) = gg ax p (.inr ⟨a, r⟩)
      have ne := (a4 a r).ne
      have : (-(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSD q (tt ax q p) (.inr ⟨a, r⟩) = gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSD q (tt ax q p) (.inr ⟨a, r⟩) (Fin.last (D + 1)) = -1 from LSD_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSD_a Q, g0, mul_zero]
          · rw [LSD_q Q, tt]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]



/-- all corners -/
theorem goodTablesX (hD : 2 ≤ D) (DH : FamHostX (D + 2)) {G L : Type} (μ : L → Type) [∀ l, Fintype (μ l)] [Finite G] [Finite L] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin (D + 1)) (q : ∀ v, J v → Fin D → Fin (D + 1)) (ed : ∀ v, J v → L)
    (Q : ∀ v, QPJ (ax v) (q v)) (ei : ∀ v, Function.Injective (ed v)) (δ : ℝ) (α0 : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ) (hα : ∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) (W) (hW : W ∈ 𝓝 α0) :
    ∃ T ∈ W, (∀ l r i, T l r i ∈ RQ) ∧ (∀ v, Star (hz D) (LSD (q v) fun a => T (ed v a))) ∧ ∀ v, FGoodStarX (hz D) (LSD (q v) fun a => T (ed v a)) := by
  classical
  have := Fintype.ofFinite G
  -- being good is open
  have op : ∀ {T : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ}, (∀ᶠ T' in 𝓝 T, ∀ l, TabR δ (T' l)) → ∀ v, FGoodStarX (hz D) (LSD (q v) fun a => T (ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarX (hz D) (LSD (q v) fun a => T' (ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ => LSD (q v) fun a => T' (ed v a) := LSD_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (goodX_open DH.1 g), h] with T' h1 h2
    exact h1 (star_LSD (Q v) hD fun a => h2 _)
  have main : ∀ (F : Finset G) (T0 : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ), (∀ᶠ T in 𝓝 T0, ∀ l, TabR δ (T l)) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarX (hz D) (LSD (q v) fun a => T (ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (eventually_eventually_nhds.2 h0))).exists
      let Φ : ((a : J v) → (Fin 3 ⊕ μ (ed v a)) → Fin D → ℝ) → (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ := fun τ l => if h : ∃ a, ed v a = l then cst τ h.choose_spec else T1 l
      have Φv : ∀ τ a, Φ τ (ed v a) = τ a := fun τ a => by
        have h : ∃ a', ed v a' = ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h]; exact cst_ed (ei v) τ _
      have Φ1 : Φ (fun a => T1 (ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · exact cst_T T1 _
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact cst_cont _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, ((∀ w ∈ F, FGoodStarX (hz D) (LSD (q w) fun a => T (ed w a))) ∧ T ∈ U) ∧ ∀ l, TabR δ (T l) := by
        refine (Eventually.and ?_ h2).and h3
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have e2 := (Φc.continuousAt (x := fun a => T1 (ed v a))).eventually e1
      have g1 := good_oneX hD DH (Q v) (τ0 := fun a => T1 (ed v a)) (e2.mono fun τ h a => by have := h.2 (ed v a); rwa [Φv] at this)
      obtain ⟨τ, t1, ⟨t2, t3⟩, -⟩ := (g1.and_eventually e2).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1, h1'⟩ := ((main Finset.univ α0 hα).and_eventually ((eventually_eventually_nhds.2 hα).and (eventually_eventually_nhds.2 hW))).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarX (hz D) (LSD (q v) fun a => T (ed v a))) ∧ T ∈ W ∧ ∀ l, TabR δ (T l) := by
    refine Eventually.and ?_ (Eventually.and h1' h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2.1, h3, fun v => star_LSD (Q v) hD fun a => (hV h2).2.2 _, (hV h2).1⟩



end

section
variable {D : ℕ} {G Q N L B st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype st]
  [MulAction G L] {μ : MulAction.orbitRel.Quotient G L → Type} [∀ o, Fintype (μ o)] {K : MulAction.orbitRel.Quotient G L → Type} [∀ o, Finite (K o)] {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2}
  {E0 H0 : Finset (MvPolynomial st ℚ)}
  {H : Basic E0 H0 → N → EV (D + 2)} {s : EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}
  {th : Basic E0 H0 → L → EV (D + 2)} {w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ}

/-- THE CONCLUSION OF THE LEMMA for one choice of the vectors, of kappa and of the function eps.

(a) There are finite sets `V v` and vectors `x y v a` such that for each y the vectors `f y b` (the vertices of `X_y` outside `V_0`) and `x y v a`
are the vertices, and the facet forms of `X_y`, the cuts and the `h_v` are the facet forms, of the cone over one polytope `K_y` (`Pol`: the cone
is generated by the vertices, each vertex and each facet is determined by its incidences, no two are proportional). The table of zeros is `ZK`; it
does not contain y. By `ZK` only facets of `X_y` contain a vertex outside `V_0`, and `x y v a` lies on `h_v`, on forms of `I_v` and on no other form.
`Star h_v I_v`: `P_v = {h_v = 0, I_v >= 0}` is a simple (d-1)-polytope, its facets are given by exactly the forms of `I_v`, and `U_v` has an inner
point. On `U_v = {h_v <= 0, I_v >= 0}` the form 1 is positive, and all facet forms and cuts that are not in `I_v` and all other `h_v'` are positive.

(b) `FServedX`: the family `(h_v; I_v)` has hosts from the construction of the companion paper, in the strong sense: one shape for all N₁, M₁, and the vertices on `h_v = 0` or on a form of `I_v` are upper caps. -/
def ConclX (C : CombJ D (G × Q) N L B fun v => J v.2) (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (H : Basic E0 H0 → N → EV (D + 2)) (s : EV (D + 2)) (f : Basic E0 H0 → B → EV (D + 2))
    (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (κ : ℝ) (ε : Basic E0 H0 → ℝ) : Prop :=
  -- (a)
  (∃ (V : G × Q → Type) (_ : ∀ v, Fintype (V v)) (x : Basic E0 H0 → ∀ v, V v → EV (D + 2)) (inc : ∀ v, V v → Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → Prop),
    ∀ y, Pol (xK (f y) (x y)) (Sum.elim (cutS C Tb H s th w κ ε y) (capJ C (H y) s (ε y))) ∧
      (∀ p z, Sum.elim (cutS C Tb H s th w κ ε y) (capJ C (H y) s (ε y)) p ⬝ᵥ xK (f y) (x y) z = 0 ↔ ZK C inc p z)) ∧
  (∀ y v, Star (capJ C (H y) s (ε y) v) (fun i => cutS C Tb H s th w κ ε y (rrD C v i)) ∧
    ∀ z, z ≠ 0 → capJ C (H y) s (ε y) v ⬝ᵥ z ≤ 0 → (∀ i, 0 ≤ cutS C Tb H s th w κ ε y (rrD C v i) ⬝ᵥ z) →
      0 < s ⬝ᵥ z ∧ (∀ p, (∀ i, rrD C v i ≠ p) → 0 < cutS C Tb H s th w κ ε y p ⬝ᵥ z) ∧ ∀ v', v' ≠ v → 0 < capJ C (H y) s (ε y) v' ⬝ᵥ z) ∧
  -- (b)
  ∀ v : G × Q, FServedX E0 H0 (fun y => capJ C (H y) s (ε y) v) fun y i => cutS C Tb H s th w κ ε y (rrD C v i)

theorem starX (hD : 3 ≤ D) [Nonempty L] (hne : (Basic E0 H0).Nonempty)
    (orb : ∀ (g : G) (v : G × Q) (a b : J v.2), g • C.ed v a = C.ed v b → a = b)
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun _ => s a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)
    (R : ∀ y, RlzJ C (H y) s (u y) (f y))
    (Tr : ∀ l a, Reg E0 H0 fun y => th y l a) (t0 : ∀ y l, th y l ⬝ᵥ u y (C.e0 l) = -1) (t1 : ∀ y l, th y l ⬝ᵥ u y (C.e1 l) = 1)
    (wr : ∀ l r, Reg E0 H0 fun y => w y l r) (w1 : ∀ y l r, |w y l r| ≤ 1)
    (tr : ∀ o, K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)) (tn : ∀ o k, (tr o k).1 ≠ .inl 0 ∧ (tr o k).2 ≠ .inl 0) :
    ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (κ : ℚ) (ε1 : Basic E0 H0 → ℝ),
      -- the vectors a^r_l
      ((∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) ∧ (∀ o k i, Tb o (.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧ ∃ δ, ∀ o, TabR δ (Tb o)) ∧
      -- the number kappa and the bound for eps
      (0 < κ ∧ κ < 1) ∧ (Reg E0 H0 ε1 ∧ ∀ y, 0 < ε1 y) ∧
      ∀ ε : Basic E0 H0 → ℝ, Reg E0 H0 ε → (∀ y, 0 < ε y ∧ ε y ≤ ε1 y) →
        ConclX C Tb H s f th w κ ε := by
  classical
  have hD2 : 2 ≤ D := by omega
  have FH : FamHostX (D + 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 3 := ⟨D - 3, by omega⟩
    exact famX r
  -- for each orbit of edges a table near which all is well
  have tabs : ∀ o : MulAction.orbitRel.Quotient G L, ∃ (δ : ℝ) (W' : Set ((Fin 3 ⊕ μ o) → Fin D → ℝ)) (α0 : (Fin 3 ⊕ μ o) → Fin D → ℝ), IsOpen W' ∧ α0 ∈ W' ∧
      ∀ α ∈ W', TabR δ α ∧ ∀ k i, α (.inl 0) i - 2 * α (tr o k).1 i + α (tr o k).2 i ≠ 0 := fun o => by
    obtain ⟨δ, W, oW, nW, hW⟩ := tab_open (μ o) hD2
    have o3 : ∀ x : K o × Fin D, IsOpen {α : (Fin 3 ⊕ μ o) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (tr o x.1).1 x.2 + α (tr o x.1).2 x.2 ≠ 0} := fun s => isOpen_ne_fun (by fun_prop) continuous_const
    have d3 := dense_iInter_of_isOpen o3 fun x : K o × Fin D => trip_dense (tn o x.1).1 (tn o x.1).2 x.2
    obtain ⟨α0, w0, t0'⟩ := d3.inter_open_nonempty W oW nW
    exact ⟨δ, _, α0, oW.inter (isOpen_iInter_of_finite o3), ⟨w0, t0'⟩, fun α h => ⟨hW α h.1, fun k i => Set.mem_iInter.1 h.2 (k, i)⟩⟩
  choose δo W' α0 oW' mW' hW' using tabs
  have : Finite (MulAction.orbitRel.Quotient G L) := Quotient.finite _
  -- one delta for all orbits
  obtain ⟨δ, δ0, δl⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ o, δ ≤ δo o := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ o, δ < δo o := eventually_all.2 fun o => gt_mem_nhds (hW' o _ (mW' o)).1.d0
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos r0, fun o => (hr (y := r / 2) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos r0)]; linarith) o).le⟩
  have hW : ∀ o, ∀ α ∈ W' o, TabR δ α := fun o α h => tab_mono (hW' o α h).1 δ0 (δl o)
  have near : ∀ᶠ T : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ in 𝓝 α0, ∀ o, T o ∈ W' o := by
    rw [eventually_all]; intro o
    exact (continuous_apply o).continuousAt (x := α0) ((oW' o).mem_nhds (mW' o))
  obtain ⟨T0, hT0, Ta, -, TG⟩ := goodTablesX hD2 FH μ (fun v : G × Q => J v.2) C.ax C.q (fun v a => orbO G (C.ed v a)) C.qp (fun v a b h => by
      have h : orbO G (C.ed v a) = orbO G (C.ed v b) := h
      obtain ⟨g, hg⟩ : C.ed v b ∈ MulAction.orbit G (C.ed v a) := Quotient.exact h.symm
      exact orb g v a b hg) δ α0 (near.mono fun T h o => hW _ _ (h o)) _ near
  choose S0 εg εg0 HG using TG
  let Tb : (l : L) → (Fin 3 ⊕ μ (orbO G l)) → Fin D → ℝ := fun l => T0 (orbO G l)
  have hT : ∀ l, TabR δ (Tb l) := fun l => hW _ _ (hT0 _)
  -- the simple polytopes near the limit stars
  choose V fV inc wv shift cont alg ac simp1 fc ev using fun v => starVert hD2 _ (hz D) (LSD (C.q v) fun a => Tb (C.ed v a)) (S0 v)
  have ev' : ∀ v, ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → EV (D + 2), (∀ e a, |p e a - LSD (C.q v) (fun a => Tb (C.ed v a)) e a| < ε) →
      Star (hz D) p ∧ (∀ f, wv v p f ≠ 0 ∧ hz D ⬝ᵥ wv v p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ wv v p f ∧ (p e ⬝ᵥ wv v p f = 0 ↔ inc v f e)) ∧
        ∀ y, hz D ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∃ c : V v → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • wv v p f := fun v => by
    obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 (ev v)
    exact ⟨ε, ε0, fun p hp => h ((dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun a => hp e a)⟩
  choose εv εv0 HV using ev'
  -- the number kappa
  obtain ⟨κ, κ0, κ1, κ2, κ3⟩ : ∃ κ : ℚ, 0 < (κ : ℝ) ∧ (κ : ℝ) ≤ 1 / 2000 ∧ 2 * (κ : ℝ) ≤ δ ∧ ∀ v, (κ : ℝ) < εg v ∧ (κ : ℝ) < εv v := by
    obtain ⟨l⟩ := ‹Nonempty L›
    have h : ∀ᶠ κ : ℝ in 𝓝 0, κ < 1 / 2000 ∧ κ < δ / 2 ∧ ∀ v, κ < εg v ∧ κ < εv v :=
      (gt_mem_nhds (by norm_num)).and ((gt_mem_nhds (half_pos (hT l).d0)).and (eventually_all.2 fun v => (gt_mem_nhds (εg0 v)).and (gt_mem_nhds (εv0 v))))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨κ, a, b⟩ := exists_rat_btwn r0
    obtain ⟨h1, h2, h3⟩ := hr (y := (κ : ℝ)) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos a]; exact b)
    exact ⟨κ, a, h1.le, by linarith, h3⟩
  -- the bound for eps
  obtain ⟨e1, er1, he1⟩ := depth_e (C := C) (s := fun _ => s) Hr sr ur fr R
  have Kp : ∀ y v l, 0 < Kb C (H y) s v (th y l) := fun y v l => (abs_nonneg _).trans_lt (bddE (R y) v (th y l) one_pos le_rfl 0)
  obtain ⟨ε1, εr1, hε1⟩ := fam_low (E0 := E0) (H0 := H0) (ι := Option (L ⊕ ((G × Q) × L)))
    (fun i y => match i with
      | none => e1 y
      | some (.inl l) => e1 y * (Bf (u y) (f y) (th y l))⁻¹
      | some (.inr p) => (Kb C (H y) s p.1 (th y p.2))⁻¹) (by
      rintro (_ | l | ⟨v, l⟩)
      · exact er1
      · exact er1.mul (Reg.inv (Bf_reg Hr ur fr R (Tr l)) fun y => (Bf_pos _).ne')
      · exact Reg.inv (Kb_reg (s := fun _ => s) Hr sr R v (Tr l)) fun y => (Kp y v l).ne') (by
      rintro (_ | l | ⟨v, l⟩) y
      · exact (he1 y).1
      · exact mul_pos (he1 y).1 (inv_pos.2 (Bf_pos _))
      · exact inv_pos.2 (Kp y v l))
  refine ⟨T0, κ, ε1, ⟨fun o r i => ⟨by have := (hW _ _ (hT0 o)).lo r i; linarith, ?_⟩, fun o k i => (hW' o _ (hT0 o)).2 k i, δ, fun o => hW _ _ (hT0 o)⟩,
    ⟨by exact_mod_cast κ0, by have : (κ : ℝ) < 1 := by linarith
                              exact_mod_cast this⟩, ⟨εr1, fun y => (hε1 y).1⟩, fun ε εr hε => ?_⟩
  · obtain ⟨x, hx⟩ := Ta o r i; exact ⟨x, hx.symm⟩
  have e0 := fun y => (hε y).1
  have a1 : ∀ y, ε y ≤ e1 y := fun y => (hε y).2.trans ((hε1 y).2.2 none).le
  have a2 : ∀ y l, ε y * Bf (u y) (f y) (th y l) ≤ e1 y := fun y l => by
    have : ε y ≤ e1 y * (Bf (u y) (f y) (th y l))⁻¹ := (hε y).2.trans ((hε1 y).2.2 (some (.inl l))).le
    rwa [← div_eq_mul_inv, le_div_iff₀ (Bf_pos _)] at this
  have a3 : ∀ y v l, ε y * Kb C (H y) s v (th y l) ≤ 1 := fun y v l => by
    have : ε y ≤ (Kb C (H y) s v (th y l))⁻¹ := (hε y).2.trans ((hε1 y).2.2 (some (.inr ⟨v, l⟩))).le
    rwa [inv_eq_one_div, le_div_iff₀ (Kp y v l)] at this
  have SS : ∀ y, SmJ C (H y) s (f y) (ε y) := fun y => smJ_mono (R y) (he1 y).2.2 (e0 y) (a1 y)
  have PP : ∀ y, LcK C δ (H y) s (ε y) fun l r => ((κ : ℝ) * w y l r) • th y l := fun y => by
    have b1 : ∀ l, 1 ≤ Bf (u y) (f y) (th y l) := fun l => by
      unfold Bf
      have := add_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => mul_self_nonneg (th y l ⬝ᵥ u y v)) (Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => mul_self_nonneg (th y l ⬝ᵥ f y b))
      linarith
    refine lcK_of (R y) (he1 y).2.2 (t0 y) (t1 y) (Mb := fun l => Bf (u y) (f y) (th y l)) b1 (fun l v => ?_) (fun l b => ?_) κ0 κ1 κ2 (w1 y) (e0 y) (a2 y)
    · have := Bf_bd (R y) (th y l) (y := u y v) fun n => ((R y).un n v).1
      rwa [(R y).us, mul_one] at this
    · have := Bf_bd (R y) (th y l) (y := f y b) fun n => ((R y).fn n b).1
      rwa [(R y).fs, mul_one] at this
  -- the frame of a corner
  have dt := fun y v => (R y).Md_det v (e0 y).ne'
  have Mr := fun v i j => Md_reg (C := C) (s := fun _ => s) Hr sr εr e0 v i j
  let ϑ : Basic E0 H0 → G × Q → L → EV (D + 2) := fun y v l => th y l ᵥ* iv (Md C (H y) s v (ε y))
  have hϑ : ∀ j v l y, ϑ j v l ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y) = th j l ⬝ᵥ y := fun j v l y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j v), Matrix.one_mulVec]
  have ϑr : ∀ v l i, Reg E0 H0 fun y => ϑ y v l i := fun v l i => Reg.dot (Tr l) fun j => Reg.iv (Mr v) (fun y => dt y v) j i
  let p' : ∀ (v : G × Q), Basic E0 H0 → Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → EV (D + 2) := fun v j =>
    pF C v Tb (fun l r => (κ : ℝ) * w j l r) (ϑ j v)
  have clo : ∀ v j e a, |p' v j e a - LSD (ρ := fun a => μ (orbO G (C.ed v a))) (C.q v) (fun a => Tb (C.ed v a)) e a| ≤ κ := fun v j e a =>
    pF_near (C := C) (v := v) (ν := fun l => μ (orbO G l)) (Tb := Tb) (ϑ := ϑ j v) κ0 (w1 j) (fun a' i => by
      have tv : |th j (C.ed v a') ⬝ᵥ u j v| ≤ 1 := by
        rcases C.only (C.ed v a') v fun i => ⟨_, C.qt v a' i⟩ with h | h
        · have := t0 j (C.ed v a'); rw [← h] at this; rw [this]; simp
        · have := t1 j (C.ed v a'); rw [← h] at this; rw [this]; simp
      exact bdd2 (R j) v (th j (C.ed v a')) (e0 j) (a3 j v _) tv i) e a
  have capM : ∀ v j y, capJ C (H j) s (ε j) v ⬝ᵥ y = ε j * (hz D ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y)) := fun v j y => by
    rw [hz_dot, capJ_dot, Md_4]
    simp only [Md_c]
    rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
  have cutM : ∀ v j e y, cutS C T0 H s th w κ ε j (rrD C v e) ⬝ᵥ y = ε j * (p' v j e ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y)) := fun v j e y =>
    cut_frame (C := C) (v := v) (ν := fun l => μ (orbO G l)) (Tb := Tb) (c := fun l r => (κ : ℝ) * w j l r) (e0 j) (hϑ j v) e y
  have hv := fun v j => HV v (p' v j) fun e a => (clo v j e a).trans_lt (κ3 v).2
  have St : ∀ y v, Star (capJ C (H y) s (ε y) v) fun i => cutS C T0 H s th w κ ε y (rrD C v i) := fun y v =>
    star_sc (hv v y).1 (eqm (dt y v)) (e0 y) (capM v y) (cutM v y)
  refine ⟨⟨V, fV, fun y v a => (eqm (dt y v)).symm (wv v (p' v y) a), inc, fun y => ?_⟩, fun y v => ⟨St y v, fun z z0 h1 h2 => ⟨((SS y).nc v z z0 (fun m => h2 (.inl m)) h1).1, farL hT (R y) (PP y) (SS y) v z z0 h1 h2⟩⟩, fun v => ?_⟩
  · have ap : ∀ v a, Md C (H y) s v (ε y) *ᵥ (eqm (dt y v)).symm (wv v (p' v y) a) = wv v (p' v y) a := fun v a => (eqm (dt y v)).apply_symm_apply _
    refine pol_K (by omega) hT (R y) (PP y) (SS y) (St y) (fun v a => ⟨?_, ?_, fun i => ?_⟩) (fun v z h1 h2 => ?_) ac
    · exact fun k => ((hv v y).2.1 a).1 ((LinearEquiv.map_eq_zero_iff _).1 k)
    · rw [capM, ap, ((hv v y).2.1 a).2.1, mul_zero]
    · have e := cutM v y i ((eqm (dt y v)).symm (wv v (p' v y) a))
      rw [ap] at e
      have e : cutD C Tb (H y) s (ε y) (fun l r => ((κ : ℝ) * w y l r) • th y l) (rrD C v i) ⬝ᵥ (eqm (dt y v)).symm (wv v (p' v y) a) = _ := e
      obtain ⟨b1, b2⟩ := ((hv v y).2.1 a).2.2 i
      rw [e]
      exact ⟨mul_nonneg (e0 y).le b1, by rw [mul_eq_zero, or_iff_right (e0 y).ne']; exact b2⟩
    · obtain ⟨c, c0, hc⟩ := (hv v y).2.2 (eqm (dt y v) z) ((mul_eq_zero.1 ((capM v y z).symm.trans h1)).resolve_left (e0 y).ne') fun i =>
        nonneg_of_mul_nonneg_right ((h2 i).trans_eq (cutM v y i z)) (e0 y)
      refine ⟨c, c0, ?_⟩
      apply (eqm (dt y v)).injective
      rw [hc, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, LinearEquiv.apply_symm_apply]
  · have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := HG v st E0 H0 hne (fun _ => (hz D)) (p' v) (fun a => reg_rq (by
        refine Fin.lastCases ?_ (fun m => ?_) a
        · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
        · rw [hz_c]; exact one_mem _)) (by
      rintro (m | ⟨a, r⟩) i
      · exact reg_rq (sg _ _)
      · show Reg E0 H0 fun y => LSD (ρ := fun a => μ (orbO G (C.ed v a))) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a, r⟩) i - ((κ : ℝ) * w y (C.ed v a) r) * ϑ y v (C.ed v a) i
        refine Reg.sub (reg_rq ?_) (((Reg.const κ).mul (wr _ r)).mul (ϑr _ _ _))
        simp only [LSD, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact εg0 v)
      fun j e a => (clo v j e a).trans_lt (κ3 v).1
    exact this.gl (M := fun y => Md C (H y) s v (ε y)) (fun y => dt y v) (Mr v) ε (fun y _ => ε y) e0 (fun y _ => e0 y) (fun j y => capM v j y) fun j e y => cutM v j e y


end

section
variable {D : ℕ} {G Q A Φ st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)}

/-- THE STAR LEMMA with good stars in the strong sense.

SOURCE. The paper, Lemma 3.4 (`lem:star`), with hosts from the construction of the companion paper (Sections 2.4 and 4.1).

HAND PROOF. The proof of `lem_star` uses three properties of good stars: they are dense in the families of the host theorem, the property is open, and it stays true under rational linear bijections and rational positive factors. The strong sense has the same three properties (`families_host_own`, `own_open`, `own_tr`), so the proof is the same.

FIDELITY. As for `lem_star`; the only difference is `FServedX` in (b): one shape, the vertex vectors `Γ_y(list)` are hosts for all `N₁, M₁ ≥ L`, and a vertex on `h = 0` or on a `p_e = 0` is an upper cap. -/
theorem lem_starX (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty)
    {x : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2)} {h : Basic E0 H0 → Φ → EV (D + 2)} {Z : Φ → A ⊕ (G × Q) → Prop}
    (TF : TopFam E0 H0 x h Z) (x1 : ∀ y V, x y V 0 = 1) (S : GC Z) :
    ∃ (L : Type) (_ : Fintype L) (_ : MulAction G L) (J : Q → Type) (_ : ∀ q, Fintype (J q)) (C : CombJ D (G × Q) Φ L A fun v => J v.2),
      -- the names: `C.Hv v` the facets at v, L the edges of the graph of V_0, `C.tri l` the d-1 facets that contain the edge l
      ((∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ (∀ l, Edg Z (C.e0 l) (C.e1 l)) ∧ (∀ v w, Edg Z v w → ∃ l, s(v, w) = s(C.e0 l, C.e1 l)) ∧
        (∀ l f, (Z f (.inr (C.e0 l)) ∧ Z f (.inr (C.e1 l))) ↔ ∃ i, C.tri l i = f) ∧ (∀ (g : G) l i, C.tri (g • l) i = g • C.tri l i) ∧
        ∀ (g : G) l, s(C.e0 (g • l), C.e1 (g • l)) = s(sh g (C.e0 l), sh g (C.e1 l))) ∧
      -- for all lists of slopes, one length for each orbit of edges, all forms tau_l and all finite sets of triples of cuts
      ∀ (μ : MulAction.orbitRel.Quotient G L → Type) [∀ o, Fintype (μ o)] (K : MulAction.orbitRel.Quotient G L → Type) [∀ o, Finite (K o)]
        (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (tr : ∀ o, K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)),
        (∀ l a, Reg E0 H0 fun y => th y l a) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e0 l)) = -1) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e1 l)) = 1) →
        (∀ l r, Reg E0 H0 fun y => w y l r) → (∀ y l r, |w y l r| ≤ 1) → (∀ o k, (tr o k).1 ≠ .inl 0 ∧ (tr o k).2 ≠ .inl 0) →
        ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (κ : ℚ) (c m : ℕ),
          ((∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) ∧ (∀ o k i, Tb o (.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧ ∃ δ, ∀ o, TabR δ (Tb o)) ∧
          (0 < κ ∧ κ < 1) ∧ (0 < c ∧ 0 < m) ∧
          ConclX C Tb h (Pi.single 0 1) (fun y a => x y (.inl a)) th w κ fun y => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ := by
  classical
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  have P := TF.pol
  have tab := TF.tab
  obtain ⟨L, iL, aL, J, iJ, C, neL, CH, CZ, g1, g2, g3, orb, ee, eA, co, ge⟩ := namesC (D := D) S TF.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [tab]; exact TF.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [tab]; exact hg.2)
      simp only [tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.P2.1 TF.P2.2
  let s : EV (D + 2) := Pi.single 0 1
  have Xs : ∀ y v, s ⬝ᵥ x y v = 1 := fun y v => by rw [show s ⬝ᵥ x y v = x y v 0 from s0_dot _]; exact x1 y v
  have Xn : ∀ y f v, 0 ≤ h y f ⬝ᵥ x y v ∧ (h y f ⬝ᵥ x y v = 0 ↔ Z f v) := fun y f v => ⟨(P y).nn f v, tab y f v⟩
  have R0 : ∀ y, RlzJ C (h y) s (fun v => x y (.inr v)) fun a => x y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · exact (P y).kv (.inr v) z fun f hf => by rw [tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
    · exact TF.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
    · refine (P y).kf n z fun v hv => ?_
      rw [tab] at hv
      rcases v with a | v
      · exact hz a ((CZ n a).2 hv)
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v), fun a => c (.inl a), fun v => c0 _, fun a => c0 _, ?_⟩
      rw [hc, Fintype.sum_sum_type]; exact add_comm _ _
  refine ⟨L, iL, aL, J, iJ, C, ⟨CH, ee, eA, co, g3, ge⟩, fun μ _ K _ th w tr Tr t0 t1 wr w1 tn => ?_⟩
  obtain ⟨Tb, κ, ε1, hT, hκ, ⟨r1, r0⟩, H⟩ := starX (C := C) (K := K) hD hne orb TF.lr (fun a => reg_single 0 a) (fun v a => TF.xr _ _) (fun b a => TF.xr _ _) R0 Tr t0 t1 wr w1 tr tn
  obtain ⟨c, m, c0, m0, hc⟩ := eps_low cl r1 r0
  refine ⟨Tb, κ, c, m, hT, hκ, ⟨c0, m0⟩, H _ (eps_reg c m c0) fun y => ⟨inv_pos.2 ?_, hc y⟩⟩
  exact mul_pos (by exact_mod_cast c0) (pow_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)) _)

end

end PL.N2.St

end
