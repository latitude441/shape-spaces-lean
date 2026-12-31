/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Defs
public import Library.FacetFamilyDim.Star
public import Library.FacetFamilyEveryType.Good
public import Library.FacetEveryDimension.Good

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Rational tables that are good at all corners, from the host lemma for families, in every dimension.
The user of the host lemma picks the forms p, the numbers c(p) keep the cut without a part at its axis, and the frame of the first D + 1 forms brings the good star back to the normal form; good is open, so the corners are done one after the other, and rational tables are dense.

Notes on the statements. The hypothesis is `FamHostR (D + 2)` only. No cited theorem.

=== STATEMENTS
* good_tablesR : If `FamHostR (D + 2)` holds, D >= 2, then in each non-empty open set of tables there are rational tables, one for each edge, such that the limit star at each corner is good for families (`good_tablesR`).
* gl : a served family stays served under a regular linear change and positive factors
* fgood_tr : a good star stays good under a rational linear change and positive rational factors
-/

/-! # Facet family dim: good

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm

export PT4.Pa (iv)

end PT4.Fdm

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Fp

open PT4.Dm.Ct (hz hz_c hz_l hz_dot QP QP.bij QP.split QP.cases QP.other s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

theorem gl_core {m : ℕ} {K I U S : Type} [Fintype I] [Fintype U] [Fintype S] {h h' : K → EV m} {p p' : K → I → EV m} {x : K → U → EV m} {s : K → S → EV m} {Z : Option I ⊕ S → U → Prop}
    (h1 : ∀ j, Pol (x j) (fct (h' j) (p' j) (s j))) (h2 : ∀ j f u, fct (h' j) (p' j) (s j) f ⬝ᵥ x j u = 0 ↔ Z f u) (h3 : ∀ j y, h' j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p' j e ⬝ᵥ y) → ∀ σ, 0 ≤ s j σ ⬝ᵥ y)
    (L : K → EV m ≃ₗ[ℝ] EV m) (a : K → ℝ) (b : K → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ L j y)) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ L j y)) :
    ∃ s' : K → S → EV m, (∀ j, Pol (fun u => (L j).symm (x j u)) (fct (h j) (p j) (s' j))) ∧ (∀ j f u, fct (h j) (p j) (s' j) f ⬝ᵥ (L j).symm (x j u) = 0 ↔ Z f u) ∧
      ∀ j y, h j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p j e ⬝ᵥ y) → ∀ σ, 0 ≤ s' j σ ⬝ᵥ y := by
  let s' : K → S → EV m := fun j σ => dv ((vd (s j σ)).comp (L j).toLinearMap)
  have hs : ∀ j σ y, s' j σ ⬝ᵥ y = s j σ ⬝ᵥ L j y := fun j σ y => dv_dot _ _
  -- the factor of a facet
  let κ : ∀ _ : K, Option I ⊕ S → ℝ := fun j => fun
    | .inl none => a j
    | .inl (some e) => b j e
    | .inr _ => 1
  have k0 : ∀ j f, 0 < κ j f := by rintro j ((_ | e) | σ); exacts [a0 j, b0 j e, one_pos]
  have val : ∀ j f y, fct (h j) (p j) (s' j) f ⬝ᵥ y = κ j f * (fct (h' j) (p' j) (s j) f ⬝ᵥ L j y) := by
    rintro j ((_ | e) | σ) y
    · show (-h j) ⬝ᵥ y = a j * ((-h' j) ⬝ᵥ L j y)
      rw [neg_dotProduct, neg_dotProduct, hh]; ring
    · exact hp j e y
    · show s' j σ ⬝ᵥ y = 1 * (s j σ ⬝ᵥ L j y)
      rw [hs, one_mul]
  have vx : ∀ j f u, fct (h j) (p j) (s' j) f ⬝ᵥ (L j).symm (x j u) = κ j f * (fct (h' j) (p' j) (s j) f ⬝ᵥ x j u) := fun j f u => by rw [val, LinearEquiv.apply_symm_apply]
  have cL : ∀ j y (c : ℝ) z, L j y = c • z → y = c • (L j).symm z := fun j y c z e => by rw [← map_smul, ← e, LinearEquiv.symm_apply_apply]
  -- a form in the other frame
  have fr : ∀ (j) (y : EV m) z, dv ((vd y).comp (L j).symm.toLinearMap) ⬝ᵥ z = y ⬝ᵥ (L j).symm z := fun j y z => dv_dot _ _
  refine ⟨s', fun j => ?_, fun j f u => ?_, fun j y y1 y2 σ => ?_⟩
  · have P := h1 j
    refine
      { nn := fun f u => by rw [vx]; exact mul_nonneg (k0 j f).le (P.nn f u)
        pos := ?_
        nz := fun f => by obtain ⟨u, hu⟩ := P.nz f; exact ⟨u, by rw [vx]; exact mul_pos (k0 j f) hu⟩
        kv := fun u y hy => ?_
        kf := fun f y hy => ?_
        iv := fun u u' c hc => P.iv u u' c ?_
        jf := fun f g c hc => ?_
        comp := fun y hy => ?_ }
    · obtain ⟨l, hl⟩ := P.pos
      exact ⟨dv ((vd l).comp (L j).toLinearMap), fun u => by rw [dv_dot]; show 0 < l ⬝ᵥ L j ((L j).symm (x j u)); rw [LinearEquiv.apply_symm_apply]; exact hl u⟩
    · obtain ⟨c, hc⟩ := P.kv u (L j y) fun f hf => by
        have := hy f (by rw [vx, hf, mul_zero])
        rw [val] at this; exact (mul_eq_zero.1 this).resolve_left (k0 j f).ne'
      exact ⟨c, cL j y c _ hc⟩
    · obtain ⟨c, hc⟩ := P.kf f (dv ((vd y).comp (L j).symm.toLinearMap)) fun u hu => by
        rw [fr]; exact hy u (by rw [vx, hu, mul_zero])
      refine ⟨c / κ j f, ?_⟩
      have : ∀ z, y ⬝ᵥ z = (c / κ j f) * (fct (h j) (p j) (s' j) f ⬝ᵥ z) := fun z => by
        have e := congrArg (· ⬝ᵥ L j z) hc
        simp only [fr, LinearEquiv.symm_apply_apply, smul_dotProduct, smul_eq_mul] at e
        rw [e, val]; have := (k0 j f).ne'; field_simp
      ext i
      have := this (Pi.single i 1)
      simpa [dotProduct_single] using this
    · have := congrArg (L j) hc
      rwa [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    · refine P.jf f g (c * κ j f / κ j g) ?_
      have : ∀ z, fct (h' j) (p' j) (s j) g ⬝ᵥ z = (c * κ j f / κ j g) * (fct (h' j) (p' j) (s j) f ⬝ᵥ z) := fun z => by
        have e := congrArg (· ⬝ᵥ (L j).symm z) hc
        simp only [smul_dotProduct, smul_eq_mul, val, LinearEquiv.apply_symm_apply] at e
        have := (k0 j g).ne'
        field_simp; linarith
      ext i
      have := this (Pi.single i 1)
      simpa [dotProduct_single] using this
    · obtain ⟨c, c0, hc⟩ := P.comp (L j y) fun f => by
        have := hy f; rw [val] at this; exact nonneg_of_mul_nonneg_right this (k0 j f)
      refine ⟨c, c0, ?_⟩
      have := congrArg (L j).symm hc
      rw [LinearEquiv.symm_apply_apply, map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun u _ => by rw [map_smul]
  · rw [vx, mul_eq_zero, or_iff_right (k0 j f).ne', h2]
  · rw [hs]
    refine h3 j (L j y) ?_ (fun e => ?_) σ
    · have := hh j y; rw [y1] at this; exact (mul_eq_zero.1 this.symm).resolve_left (a0 j).ne'
    · have := y2 e; rw [hp] at this; exact nonneg_of_mul_nonneg_right this (b0 j e)

/-- a served family stays served under a regular linear change and positive factors -/
theorem FServedR.gl {s : Type} {E H : Finset (MvPolynomial s ℚ)} {N m : ℕ} {I : Type} [Fintype I] {h h' : Basic E H → EV m} {p p' : Basic E H → I → EV m} (D : FServedR E H N h' p')
    {M : Basic E H → Matrix (Fin m) (Fin m) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : FServedR E H N h p := by
  obtain ⟨U, S, _, _, x, f, Z, hN, h1, h2, h3, h4, hL, h5⟩ := D
  obtain ⟨f', g1, g2, g3⟩ := gl_core h1 h2 h3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  refine ⟨U, S, inferInstance, inferInstance, _, f', Z, hN, g1, g2, g3, h4, fun u => ?_, fun w t ht => ?_⟩
  · obtain ⟨κ, k0, hk⟩ := hL u
    refine ⟨κ, k0, fun i => ?_⟩
    have : ∀ y, κ y * (eqm (Md y)).symm (x y u) i = iv (M y) i ⬝ᵥ fun a => κ y * x y u a := fun y => by
      have : (fun a => κ y * x y u a) = κ y • x y u := rfl
      rw [this, dotProduct_smul, smul_eq_mul]; rfl
    simp only [this]
    exact Reg.dot (Reg.iv Mr Md i) hk
  · obtain ⟨y, Ψ, c, hc, hy⟩ := h5 w t ht
    exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (hc u).2⟩, hy⟩

/-- a good star stays good under a rational linear change and positive rational factors -/
theorem fgood_tr {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarR h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : FGoodStarR h' p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have c1 : Continuous fun h : EV m => h ᵥ* M := continuous_pi fun j => show Continuous fun h : EV m => ∑ i, h i * M i j by fun_prop
  have c2 : Continuous fun (p : I → EV m) e => b e • (p e ᵥ* M) := by
    refine continuous_pi fun e => ?_
    exact (c1.comp (continuous_apply e)).const_smul (b e)
  have n1 : {q : EV m | ∀ a, |(q ᵥ* M) a - h a| < ε} ∈ 𝓝 h' := by
    have := box_nhds (ι := Unit) (fun _ => h' ᵥ* M) ε0
    have c3 : Continuous fun (q : EV m) (_ : Unit) => q ᵥ* M := continuous_pi fun _ => c1
    refine (c3.continuousAt.eventually this).mono fun q hq a => ?_
    rw [← hh]; exact hq () a
  have n2 : {q : I → EV m | ∀ e a, |(b e • (q e ᵥ* M)) a - p e a| < ε} ∈ 𝓝 p' := by
    have := box_nhds (fun e => b e • (p' e ᵥ* M)) ε0
    refine (c2.continuousAt.eventually this).mono fun q hq e a => ?_
    rw [← hp]; exact hq e a
  obtain ⟨ε1, e1, B1⟩ := box1 n1
  obtain ⟨ε2, e2, B2⟩ := box n2
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne N hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV m), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  have := H s E H' hne N (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV m), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact this.gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]

theorem fgood_open {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarR h p) : ∀ᶠ p' in 𝓝 p, Star h p' → FGoodStarR h p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  filter_upwards [box_nhds p (half_pos ε0)] with p' hp' S
  refine ⟨S, ε / 2, half_pos ε0, fun s _ E H' hne N hj pj ah ap nh np => H s E H' hne N hj pj ah ap (fun j a => (nh j a).trans (half_lt_self ε0)) fun j e a => ?_⟩
  calc |pj j e a - p e a| = |(pj j e a - p' e a) + (p' e a - p e a)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (np j e a) (hp' e a)
    _ = ε := add_halves ε

variable {D : ℕ} {μ : Type} [Fintype μ] {δ : ℝ} {q : Fin D → Fin D → Fin (D + 1)}

theorem LSR_cont : Continuous (LSR (μ := μ) q) := by
  refine continuous_pi fun e => ?_
  rcases e with m | ⟨a, r⟩
  · exact continuous_const
  · unfold LSR; fun_prop

/-- the coordinates of the forms -/
theorem LSR_a (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin D) (r : (Fin 3 ⊕ μ)) : LSR q τ (.inr (a, r)) a.castSucc.castSucc = 0 := by
  have : (a.castSucc.castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun k => Q.ne a i (Fin.castSucc_injective _ k).symm, mul_zero]

theorem LSR_q (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin D) (r : (Fin 3 ⊕ μ)) (i : Fin D) : LSR q τ (.inr (a, r)) (q a i).castSucc = τ a r i := by
  have : ((q a i).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero, Finset.sum_eq_single i (fun i' _ h => by rw [ite_eq_right fun k => h (Q.inj a (Fin.castSucc_injective _ k)).symm, mul_zero]) (by simp)]
  simp

theorem LSR_4 (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin D) (r : (Fin 3 ⊕ μ)) : LSR q τ (.inr (a, r)) (Fin.last (D + 1)) = -1 := by
  have : ∀ m : Fin (D + 1), (Fin.last (D + 1) : Fin (D + 2)) ≠ m.castSucc := fun m => (Fin.castSucc_lt_last _).ne'
  simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (this _), mul_zero]]; simp

/-- the frame of a list of forms -/
noncomputable def Fr (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) ((1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D)) (fun m : Fin (D + 1) => p (.inl m)) i

theorem Fr_c (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (m : Fin (D + 1)) : Fr p m.castSucc = p (.inl m) := by
  unfold Fr; rw [Fin.lastCases_castSucc]

theorem Fr_4 (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : Fr p (Fin.last (D + 1)) = (1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D) := by
  unfold Fr; rw [Fin.lastCases_last]

theorem Fr_cont : Continuous (Fr (D := D) (μ := μ)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : (fun p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p (Fin.last (D + 1)) j) = fun p => (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by
      funext p; rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]; simp
    rw [this]; fun_prop
  · have : (fun p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p m.castSucc j) = fun p => p (.inl m) j := by funext p; rw [Fr_c]
    rw [this]; fun_prop

theorem Fr_hz (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : hz D ᵥ* Fr p = hz D := by
  funext j
  have h4 : Fr p (Fin.last (D + 1)) j = (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by rw [Fr_4]; simp
  show ∑ i, hz D i * Fr p i j = hz D j
  rw [Fin.sum_univ_castSucc, h4, hz_l]
  simp only [hz_c, one_mul, Fr_c]
  ring

theorem Fr_LS (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fr (LSR q τ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · rw [Fr_4]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, LSR, Matrix.one_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [hz_l, Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1]; norm_num
    · rw [hz_c, Finset.sum_eq_single m (fun m' _ h => Pi.single_eq_of_ne (fun k => h (Fin.castSucc_injective _ k).symm) 1) (by simp), Pi.single_eq_same, sub_self, mul_zero, ite_eq_right (Fin.castSucc_lt_last m).ne']
  · rw [Fr_c]; simp [LSR, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- the numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis -/
noncomputable def cc (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → ℝ
  | .inl _ => 0
  | .inr (a, r) => -(p (.inr (a, r)) ⬝ᵥ fun i => iv (Fr p) i a.castSucc.castSucc)

noncomputable def gg (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (e : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) : EV (D + 2) := p e + cc p e • hz D

/-- the table of a list of forms -/
noncomputable def tt (q : Fin D → Fin D → Fin (D + 1)) (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (a : Fin D) (r : (Fin 3 ⊕ μ)) (i : Fin D) : ℝ :=
  -((gg p (.inr (a, r)) ᵥ* iv (Fr p)) (q a i).castSucc / (gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)))

theorem cc_cont {p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) : ContinuousAt cc p := by
  rw [continuousAt_pi]
  rintro (m | ⟨a, r⟩)
  · exact continuousAt_const
  · have c := iv_cont Fr_cont h
    have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
    simp only [cc, dotProduct]
    refine ContinuousAt.neg (s5 fun i => ContinuousAt.mul ?_ (c' i _))
    exact ((continuous_apply i).comp (continuous_apply _)).continuousAt

theorem gv_cont {p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) (e) (j : Fin (D + 2)) : ContinuousAt (fun p => (gg p e ᵥ* iv (Fr p)) j) p := by
  have c := iv_cont Fr_cont h
  have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
  show ContinuousAt (fun p => ∑ i, (p e i + cc p e * hz D i) * iv (Fr p) i j) p
  refine s5 fun i => ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)) (c' i _)
  · exact ((continuous_apply i).comp (continuous_apply e)).continuousAt
  · exact (continuousAt_pi.1 (cc_cont h)) e

theorem cc_LS (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) : cc (LSR q τ) = 0 := by
  funext e
  rcases e with m | ⟨a, r⟩
  · rfl
  · show -(_ ⬝ᵥ _) = (0 : ℝ)
    rw [Fr_LS, iv_one, neg_eq_zero]
    have : (fun i => (1 : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) i a.castSucc.castSucc) = Pi.single a.castSucc.castSucc 1 := by funext i; rw [Matrix.one_apply, Pi.single_apply]
    rw [this, dotProduct_single, mul_one, LSR_a Q]

theorem gv_LS (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (e) : gg (LSR q τ) e ᵥ* iv (Fr (LSR q τ)) = LSR q τ e := by
  rw [Fr_LS, iv_one, Matrix.vecMul_one, gg, cc_LS Q]; simp

/-- one corner -/
theorem good_one (hD : 2 ≤ D) (DH : FamHostR (D + 2)) (Q : QP q) {τ0 : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarR (hz D) (LSR q τ) := by
  set p0 := LSR q τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) (hz D) p0 cc (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc p0 e • (hz D)) = LSR q τ0 := by funext e; rw [hp0, cc_LS Q]; simp
    rw [this]; exact star_LSR Q hD h0.self_of_nhds)
  have t0 : tt q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS Q, LSR_q Q, LSR_4]; ring
  have tc : ContinuousAt (tt q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS Q, LSR_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS Q, LSR_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarR (hz D) (gg p) := interior_subset h4
  refine ⟨tt q p, a1, ?_⟩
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
  have ca : ∀ e, cc p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, (gg p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (gg p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc.castSucc = 0 := fun a r => by
    rw [gg, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc.castSucc + cc p (.inr (a, r)) * (hz D) a.castSucc.castSucc = 0
    have : (hz D) a.castSucc.castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine fgood_tr G (star_LSR Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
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
    · show (-(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSR q (tt q p) (.inr (a, r)) ᵥ* Fr p) = gg p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-(gg p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSR q (tt q p) (.inr (a, r)) = gg p (.inr (a, r)) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSR q (tt q p) (.inr (a, r)) (Fin.last (D + 1)) = -1 from LSR_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSR_a Q, g0, mul_zero]
          · rw [LSR_q Q, tt]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

variable {D : ℕ} {G N L B : Type} {C : Comb D G N L B}

/-- ALL CORNERS -/
theorem good_tablesR [Finite G] [Finite L] (hD : 2 ≤ D) (DH : FamHostR (D + 2)) {W : Set ((Fin 3 ⊕ μ) → Fin D → ℝ)} (oW : IsOpen W) {α0 : (Fin 3 ⊕ μ) → Fin D → ℝ} (tW : α0 ∈ W) (hW : ∀ α ∈ W, TabR δ α) : ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℝ, (∀ l, T l ∈ W) ∧ (∀ l r s, T l r s ∈ RQ) ∧
    ∀ v, FGoodStarR (hz D) (LSR (C.q v) fun a => T (C.ed v a)) := by
  classical
  have := Fintype.ofFinite G
  have ev : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ᶠ T' in 𝓝 T, ∀ l, T' l ∈ W := fun {T} h => by
    rw [eventually_all]; exact fun l => (continuous_apply l).continuousAt.eventually (oW.mem_nhds (h l))
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ v, FGoodStarR (hz D) (LSR (C.q v) fun a => T (C.ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarR (hz D) (LSR (C.q v) fun a => T' (C.ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin D → ℝ => LSR (C.q v) fun a => T' (C.ed v a) := LSR_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (fgood_open g), ev h] with T' h1 h2
    exact h1 (star_LSR (C.qp v) hD fun a => hW _ (h2 _))
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ l, T0 l ∈ W) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarR (hz D) (LSR (C.q v) fun a => T (C.ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (ev h0))).exists
      let Φ : (Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) → L → (Fin 3 ⊕ μ) → Fin D → ℝ := fun τ l => if h : ∃ a, C.ed v a = l then τ h.choose else T1 l
      have Φv : ∀ τ a, Φ τ (C.ed v a) = τ a := fun τ a => by
        have h : ∃ a', C.ed v a' = C.ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h, C.ed_inj v h.choose_spec]
      have Φ1 : Φ (fun a => T1 (C.ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · rw [h.choose_spec]
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact continuous_apply _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, (∀ w ∈ F, FGoodStarR (hz D) (LSR (C.q w) fun a => T (C.ed w a))) ∧ T ∈ U := by
        refine Eventually.and ?_ h2
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have g1 := good_one hD DH (C.qp v) (τ0 := fun a => T1 (C.ed v a)) (by
        rw [eventually_all]; intro a
        have h : ∀ᶠ τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ in 𝓝 (fun a => T1 (C.ed v a)), τ a ∈ W :=
          (continuous_apply a).continuousAt (x := fun a => T1 (C.ed v a)) (oW.mem_nhds (h3 (C.ed v a)))
        exact h.mono fun _ h => hW _ h)
      obtain ⟨τ, t1, t2, t3⟩ := (g1.and_eventually (Φc.continuousAt.eventually e1)).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1⟩ := ((main Finset.univ (fun _ => α0) fun _ => tW).and_eventually (ev fun _ => tW)).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarR (hz D) (LSR (C.q v) fun a => T (C.ed v a))) ∧ ∀ l, T l ∈ W := by
    refine Eventually.and ?_ (ev h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2, h3, (hV h2).1⟩

end PT4.Fdm
