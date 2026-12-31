/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.GoodStar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The host lemma with one more clause: a host is rigid also beside copies of itself.
WORDS. x y: the vertices of the host for the state y; f y: its hidden forms. A CONFIGURATION: at most k copies M_a x(y_a) of hosts of one family and at most B further vectors z, such that (ext) each vector is on a form that is > 0 on all others, (hid) each hidden form of each copy is > 0 on all vectors that are not in this copy. `RigC x f B k`: a linear bijection that carries the vectors of one configuration to positive multiples of the vectors of another one, by ANY bijection of the names, carries each copy to a copy, names kept: y_a = y'_a' and Phi M_a = c M'_a', c > 0. `FServedG b B k`: `FServedR` and, if b holds, RigC. `FamHostG b m`: `FamHostR m` with this word for all B, k. b is a switch: `famG_false`: FamHostG False m follows from FamHostR m; FamHostG True m is not proved in this file.
(`hid_mul`) Two forms with the same zeros on the vertices of a polytope cone are multiples, the factor is > 0. (`RigC.gl`) A linear change L_y of the host goes into the maps M_a.

Notes on the statements. No statement here says that FamHostG True holds. No cited theorem.

=== STATEMENTS
* RigC, FServedG, FamHostG : The host lemma with one more clause: a host is rigid also beside copies of itself. WORDS: x y: the vertices of the host for the state y; f y: its hidden forms. A CONFIGURATION: at most k copies M_a x(y_a) of hosts of one family and at most B further vectors z, such that (ext) each vector is on a form that is > 0 on all others, (hid) each hidden form of each copy is > 0 on all vectors that are not in this copy. `RigC x f B k`: a linear bijection that carries the vectors of one configuration to positive multiples of the vectors of another one, by ANY bijection of the names, carries each copy to a copy, names kept: y_a = y'_a' and Phi M_a = c M'_a', c > 0. `FServedG b B k`: `FServedR` and, if b holds, RigC. `FamHostG b m`: `FamHostR m` with this word for all B, k. b is a switch: `famG_false`: FamHostG False m follows from FamHostR m; FamHostG True m is not proved in this file.
* hid_mul : a facet form in another frame
* gl : The clause under a linear change
* fgood_trG : a good star stays good under a rational linear change and positive rational factors
* good_oneG : Near each list of tables there is a good star
-/

/-! # Symmetry exact any dim: rigid clause

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Fp PT4.Fdm

open PT4.Dm.Ct (dns)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

section

variable {m : ℕ} {K U S A W : Type}

/-- the vectors of a configuration -/
def cv (x : K → U → EV m) (y : A → K) (M : A → EV m ≃ₗ[ℝ] EV m) (z : W → EV m) : (A × U) ⊕ W → EV m := Sum.elim (fun p => M p.1 (x (y p.1) p.2)) z

/-- a configuration of copies of hosts and further vectors -/
structure Cf (x : K → U → EV m) (f : K → S → EV m) (y : A → K) (M : A → EV m ≃ₗ[ℝ] EV m) (z : W → EV m) : Prop where
  ext : ∀ v, ∃ φ : EV m, φ ⬝ᵥ cv x y M z v = 0 ∧ ∀ v', v' ≠ v → 0 < φ ⬝ᵥ cv x y M z v'
  hid : ∀ a s v, (∀ u, v ≠ .inl (a, u)) → 0 < f (y a) s ⬝ᵥ (M a).symm (cv x y M z v)

/-- a host is rigid beside at most k copies of its family and B further vectors -/
def RigC (x : K → U → EV m) (f : K → S → EV m) (B k : ℕ) : Prop :=
  ∀ (A W : Type) [Fintype A] [Fintype W], Fintype.card A ≤ k → Fintype.card W ≤ B → ∀ (y y' : A → K) (M M' : A → EV m ≃ₗ[ℝ] EV m) (z z' : W → EV m), Cf x f y M z → Cf x f y' M' z' →
    ∀ (Φ : EV m ≃ₗ[ℝ] EV m) (σ : (A × U) ⊕ W ≃ (A × U) ⊕ W) (l : (A × U) ⊕ W → ℝ), (∀ v, 0 < l v ∧ Φ (cv x y M z v) = l v • cv x y' M' z' (σ v)) →
      ∀ a, ∃ a', y a = y' a' ∧ ∃ c : ℝ, 0 < c ∧ ∀ e, Φ (M a e) = c • M' a' e

/-- a facet form in another frame -/
theorem hid_mul {φ : Type} [Fintype U] [Fintype φ] {x : U → EV m} {h h' : φ → EV m} (L : EV m ≃ₗ[ℝ] EV m) (P : Pol x h) (P' : Pol (fun u => L.symm (x u)) h') (tab : ∀ g u, h' g ⬝ᵥ L.symm (x u) = 0 ↔ h g ⬝ᵥ x u = 0) (g) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, h' g ⬝ᵥ z = c * (h g ⬝ᵥ L z) := by
  have fr : ∀ z, PT4.Dm.dv ((PT4.Dm.vd (h' g)).comp L.symm.toLinearMap) ⬝ᵥ z = h' g ⬝ᵥ L.symm z := fun z => PT4.Dm.dv_dot _ _
  obtain ⟨c, hc⟩ := P.kf g (PT4.Dm.dv ((PT4.Dm.vd (h' g)).comp L.symm.toLinearMap)) fun u hu => by rw [fr]; exact (tab g u).2 hu
  have key : ∀ z, h' g ⬝ᵥ z = c * (h g ⬝ᵥ L z) := fun z => by
    have := fr (L z)
    rw [hc, LinearEquiv.symm_apply_apply, smul_dotProduct, smul_eq_mul] at this; exact this.symm
  refine ⟨c, ?_, key⟩
  obtain ⟨u, hu⟩ := P'.nz g
  have h1 := key (L.symm (x u))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 := P.nn g u
  by_contra k
  have : c * (h g ⬝ᵥ x u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) h2
  have hu' : 0 < h' g ⬝ᵥ L.symm (x u) := hu
  linarith

/-- the clause under a linear change -/
theorem RigC.gl {x : K → U → EV m} {f f' : K → S → EV m} {B k : ℕ} (R : RigC x f B k) (L : K → EV m ≃ₗ[ℝ] EV m) (hf : ∀ y s, ∃ c : ℝ, 0 < c ∧ ∀ z, f' y s ⬝ᵥ z = c * (f y s ⬝ᵥ L y z)) :
    RigC (fun y u => (L y).symm (x y u)) f' B k := by
  intro A W _ _ hA hW y y' M M' z z' C C' Φ σ l h a
  have tr : ∀ (y : A → K) (M : A → EV m ≃ₗ[ℝ] EV m) (z : W → EV m), Cf (fun y u => (L y).symm (x y u)) f' y M z → Cf x f y (fun a => (L (y a)).symm.trans (M a)) z := fun y M z C =>
    ⟨C.ext, fun a s v hv => by
      have h1 := C.hid a s v hv
      obtain ⟨c, c0, hc⟩ := hf (y a) s
      rw [hc] at h1
      exact pos_of_mul_pos_right h1 c0.le⟩
  obtain ⟨a', e, c, c0, hc⟩ := R A W hA hW y y' _ _ z z' (tr y M z C) (tr y' M' z' C') Φ σ l h a
  refine ⟨a', e, c, c0, fun e' => ?_⟩
  have := hc (L (y a) e')
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, ← e, LinearEquiv.symm_apply_apply] at this
  exact this

end

/-- `FServedR` with one more property of the host -/
def FServedE {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m)
    (Ex : ∀ (U S : Type) (_ : Fintype U), (Basic E H → U → EV m) → (Basic E H → S → EV m) → Prop) : Prop :=
  ∃ (U S : Type) (fU : Fintype U) (_ : Fintype S) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    N ≤ Fintype.card U ∧ (∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y))) ∧
    (∀ y g u, Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    (∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L) ∧ Ex U S fU x f

/-- the served family with the switch b for the clause RigC -/
def FServedG (b : Prop) (B k : ℕ) {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  FServedE E H N h p fun _ _ _ x f => b → RigC x f B k

def FGoodStarG (b : Prop) {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Dm.Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N B k : ℕ) (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedG b B k E H N h p

/-- the host lemma in R^m with the switch b -/
def FamHostG (b : Prop) (m : ℕ) : Prop := ∀ (I : Type) [Fintype I] (h0 : EV m) (p0 : I → EV m) (c : (I → EV m) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Dm.Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → EV m | FGoodStarG b h0 fun e => p e + c p e • h0})

variable {b₀ : Prop}

/-- a served family stays served under a regular linear change and positive factors -/
theorem FServedG.gl {B k : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {N m : ℕ} {I : Type} [Fintype I] {h h' : Basic E H → EV m} {p p' : Basic E H → I → EV m} (D : FServedG b₀ B k E H N h' p')
    {M : Basic E H → Matrix (Fin m) (Fin m) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : FServedG b₀ B k E H N h p := by
  obtain ⟨U, S, _, _, x, f, Z, hN, h1, h2, h3, h4, hL, h5, h6⟩ := D
  obtain ⟨f', g1, g2, g3⟩ := gl_core h1 h2 h3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  refine ⟨U, S, inferInstance, inferInstance, _, f', Z, hN, g1, g2, g3, h4, fun u => ?_, fun w t ht => ?_, fun hb => ?_⟩
  · obtain ⟨κ, k0, hk⟩ := hL u
    refine ⟨κ, k0, fun i => ?_⟩
    have : ∀ y, κ y * (eqm (Md y)).symm (x y u) i = iv (M y) i ⬝ᵥ fun a => κ y * x y u a := fun y => by
      have : (fun a => κ y * x y u a) = κ y • x y u := rfl
      rw [this, dotProduct_smul, smul_eq_mul]; rfl
    simp only [this]
    exact Reg.dot (Reg.iv Mr Md i) hk
  · obtain ⟨y, Ψ, c, hc, hy⟩ := h5 w t ht
    exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (hc u).2⟩, hy⟩
  · exact (h6 hb).gl _ fun y s => hid_mul (eqm (Md y)) (h1 y) (g1 y) (fun g u => (g2 y g u).trans (h2 y g u).symm) (.inr s)

/-- a good star stays good under a rational linear change and positive rational factors -/
theorem fgood_trG {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarG b₀ h p) (S' : Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : FGoodStarG b₀ h' p' := by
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
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne N B k hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV m), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  have := H s E H' hne N B k (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV m), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact this.gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]

theorem fgood_openG {m : ℕ} {I : Type} [Fintype I] {h : EV m} {p : I → EV m} (G : FGoodStarG b₀ h p) : ∀ᶠ p' in 𝓝 p, Star h p' → FGoodStarG b₀ h p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  filter_upwards [box_nhds p (half_pos ε0)] with p' hp' S
  refine ⟨S, ε / 2, half_pos ε0, fun s _ E H' hne N B k hj pj ah ap nh np => H s E H' hne N B k hj pj ah ap (fun j a => (nh j a).trans (half_lt_self ε0)) fun j e a => ?_⟩
  calc |pj j e a - p e a| = |(pj j e a - p' e a) + (p' e a - p e a)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (np j e a) (hp' e a)
    _ = ε := add_halves ε

variable {D : ℕ} {μ : Type} [Fintype μ] {η δ : ℝ}

/-- near each list of tables there is a good star -/
theorem good_oneG (hD : 2 ≤ D) (DH : FamHostG b₀ (D + 2)) {τ0 : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, Fdm.TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarG b₀ (hz D) (LSs τ) := by
  set p0 := LSs τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ)) (hz D) p0 cc (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc p0 e • (hz D)) = LSs τ0 := by funext e; rw [hp0, cc_LS]; simp
    rw [this]; exact star_LSs hD h0.self_of_nhds)
  have t0 : tts p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS, LSR_q, LSR_4]; ring
  have tc : ContinuousAt tts p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS, LSR_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS, LSR_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarG b₀ (hz D) (shifted p) := interior_subset h4
  refine ⟨tts p, a1, ?_⟩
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
  have ga : ∀ e j, (shifted p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (shifted p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc = 0 := fun a r => by
    rw [shifted, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv (Fr p)) a.castSucc + cc p (.inr (a, r)) * (hz D) a.castSucc = 0
    have : (hz D) a.castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine fgood_trG G (star_LSs hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -(shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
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
    · show (-(shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSs (tts p) (.inr (a, r)) ᵥ* Fr p) = shifted p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-(shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSs (tts p) (.inr (a, r)) = shifted p (.inr (a, r)) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSs (tts p) (.inr (a, r)) (Fin.last (D + 1)) = -1 from LSR_4 _ a r]; simp
        · rcases qs_cases a m with rfl | ⟨i, rfl⟩
          · rw [LSR_a, g0, mul_zero]
          · rw [LSR_q, tts]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

/-- ONE LIST OF RATIONAL TABLES -/
theorem good_tabG {J : Type} [Finite J] (tr : J → (Fin 3 ⊕ μ) × (Fin 3 ⊕ μ)) (h1 : ∀ i, (tr i).1 ≠ .inl 0) (h2 : ∀ i, (tr i).2 ≠ .inl 0) (hD : 2 ≤ D) (DH : FamHostG b₀ (D + 2)) :
    ∃ (δ : ℝ) (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ a, Fdm.TabR δ (τ a)) ∧ (∀ a, Trip tr (τ a)) ∧ (∀ a r s, τ a r s ∈ RQ) ∧ FGoodStarG b₀ (hz D) (LSs τ) := by
  obtain ⟨δ, W, oW, nW, hW⟩ := tab_open (μ := μ) hD
  have o3 : ∀ x : J × Fin D, IsOpen {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (tr x.1).1 x.2 + α (tr x.1).2 x.2 ≠ 0} := fun s => isOpen_ne_fun (by fun_prop) continuous_const
  have d3 := dense_iInter_of_isOpen o3 fun x : J × Fin D => trip_dense (h1 x.1) (h2 x.1) x.2
  obtain ⟨α0, w0, t0⟩ := d3.inter_open_nonempty W oW nW
  have oW' := oW.inter (isOpen_iInter_of_finite o3)
  have mW' : α0 ∈ W ∩ ⋂ x : J × Fin D, {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (tr x.1).1 x.2 + α (tr x.1).2 x.2 ≠ 0} := ⟨w0, t0⟩
  set W' := W ∩ ⋂ x : J × Fin D, {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (tr x.1).1 x.2 + α (tr x.1).2 x.2 ≠ 0} with hW'
  have ev : ∀ {τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ a, τ a ∈ W') → ∀ᶠ τ' in 𝓝 τ, ∀ a, τ' a ∈ W' := fun {τ} h => by
    rw [eventually_all]; exact fun a => (continuous_apply a).continuousAt.eventually (oW'.mem_nhds (h a))
  have e0 := ev (τ := fun _ => α0) fun _ => mW'
  obtain ⟨τ1, g1, m1⟩ := ((good_oneG hD DH (e0.mono fun τ h a => hW _ (h a).1)).and_eventually e0).exists
  have op : ∀ᶠ τ in 𝓝 τ1, FGoodStarG b₀ (hz D) (LSs τ) ∧ ∀ a, τ a ∈ W' := by
    filter_upwards [LSR_cont.continuousAt.eventually (fgood_openG g1), ev m1] with τ a1 a2
    exact ⟨a1 (star_LSs hD fun a => hW _ (a2 a).1), a2⟩
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 op
  have dn : Dense {T : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : Fin (D + 1)) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨τ, h3, h4⟩ := dn.inter_open_nonempty V oV ⟨τ1, mV⟩
  obtain ⟨g, m⟩ := hV h3
  exact ⟨δ, τ, fun a => hW _ (m a).1, fun a i s => Set.mem_iInter.1 (m a).2 (i, s), h4, g⟩

end PT4.Syd
