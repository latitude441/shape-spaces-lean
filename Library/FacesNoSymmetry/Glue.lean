/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.SymmetryExactAnyDim.EveryDimension
public import Library.FacesNoSymmetry.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE GLUE WITHOUT A SYMMETRY, IN EVERY DIMENSION.
The proof with `fam_of_realN` in the place of `fam_of_realJ`; the host lemma with the rigid clause is in every dimension (`PT4.Fdm.W.Sy.famHostW`).

Notes on the statements. `GlueOutN` and `GlueThmN` are `GlueOut` and `GlueThm` with one clause more. No cited theorem.

=== STATEMENTS
* glueAllN : For D >= 3 and each open family of (D+1)-polytopes the glue gives polytopes Q_y with all clauses of `GlueOut` and with `NoSym (Q y)`; no hypothesis.
-/

/-! # Faces no symmetry: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc.Ns

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc

open PT4Fin (Eh hom)

open PT4.Pa (iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

variable {s : Type}

/-- `GlueOut` and: no Q_y has an automorphism of its face lattice besides the identity -/
def GlueOutN {D : ℕ} (E H : Finset (MvPolynomial s ℚ)) {A G Φ : Type} (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : A → V), Function.Injective e ∧ N < Fintype.card V ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsProjIso (Q y) w σ → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : A → ℝ), (∀ a, 0 < c a ∧ T (hom w (σ (e a))) = c a • x y (.inl a)) ∧ ∀ f v, 0 ≤ l y f ⬝ᵥ T (hom w (σ v))) ∧
    (∀ ρ : Set A, (∀ v, (∀ f, (∀ a ∈ ρ, Z f (.inl a)) → Z f v) → v ∈ Sum.inl '' ρ) → ∀ y, PU6.IsFace (Q y) (e '' ρ)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, Reg E H fun y => Q y v k) ∧ (∀ y, PT4.G.NoSym (Q y)) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

def GlueThmN (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (A G Φ : Type) [Fintype A] [Fintype G] [Fintype Φ]
  (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop), TopFam E H x l Z → ∀ N : ℕ, GlueOutN E H x l Z N

theorem glueThmN {D : ℕ} (hD : 2 ≤ D) (GT : GoodTablesN D) : GlueThmN D := by
  classical
  intro σ _ E H hne A G Φ _ _ _ x l Z TF M
  let y0 : Basic E H := ⟨_, hne.some_mem⟩
  have P := TF.pol
  obtain ⟨L, _, J, _, C, neL, CH, CZ⟩ := names (D := D) (Z := Z) TF.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [TF.tab]; exact TF.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [TF.tab]; exact hg.2)
      simp only [TF.tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [TF.tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.P2.1 TF.P2.2
  -- the sum of the forms
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sv : ∀ y z, s y ⬝ᵥ z = ∑ f, l y f ⬝ᵥ z := fun y z => sum_dotProduct _ _ _
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (P y).dc.zx v
    rw [sv]; exact Finset.sum_pos' (fun f _ => (P y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((P y).nn f v) hf.symm⟩
  let X : Basic E H → A ⊕ G → EV (D + 2) := fun y v => (s y ⬝ᵥ x y v)⁻¹ • x y v
  have Xv : ∀ y t v, t ⬝ᵥ X y v = (s y ⬝ᵥ x y v)⁻¹ * (t ⬝ᵥ x y v) := fun y t v => by rw [dotProduct_smul, smul_eq_mul]
  have Xn : ∀ y f v, 0 ≤ l y f ⬝ᵥ X y v ∧ (l y f ⬝ᵥ X y v = 0 ↔ Z f v) := fun y f v => by
    rw [Xv]; exact ⟨mul_nonneg (inv_pos.2 (sp y v)).le ((P y).nn f v), by rw [mul_eq_zero, or_iff_right (inv_pos.2 (sp y v)).ne', TF.tab]⟩
  have Xk : ∀ y v z (c : ℝ), z = c • x y v → z = (c * (s y ⬝ᵥ x y v)) • X y v := fun y v z c h => by rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ (sp y v).ne', mul_one]
  have Xs : ∀ y v, s y ⬝ᵥ X y v = 1 := fun y v => by rw [Xv, inv_mul_cancel₀ (sp y v).ne']
  have R0 : ∀ y, RlzJ C (l y) (s y) (fun v => X y (.inr v)) fun a => X y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · obtain ⟨c, hc⟩ := (P y).kv (.inr v) z fun f hf => by rw [TF.tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
      exact ⟨_, Xk _ _ _ _ hc⟩
    · obtain ⟨c, hc⟩ := TF.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
      exact ⟨_, Xk _ _ _ _ hc⟩
    · refine (P y).kf n z fun v hv => ?_
      rw [TF.tab] at hv
      rcases v with a | v
      · have := hz a ((CZ n a).2 hv)
        rw [Xv] at this; exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (sp y _)).ne'
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v) * (s y ⬝ᵥ x y (.inr v)), fun a => c (.inl a) * (s y ⬝ᵥ x y (.inl a)), fun v => mul_nonneg (c0 _) (sp y _).le, fun a => mul_nonneg (c0 _) (sp y _).le, ?_⟩
      refine hc.trans ?_
      rw [Fintype.sum_sum_type]
      refine (add_comm _ _).trans ?_
      exact congrArg₂ _ (Finset.sum_congr rfl fun v _ => Xk y _ _ _ rfl) (Finset.sum_congr rfl fun a _ => Xk y _ _ _ rfl)
  -- the frame of one corner
  let v0 : G := C.e0 (Classical.arbitrary L)
  let W : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => Md C (l y) (s y) v0 1
  have Wd : ∀ y, (W y).det ≠ 0 := fun y => (R0 y).Md_det v0 one_ne_zero
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact Reg.sum _ fun f => TF.lr f a
  have Wr : ∀ i j, Reg E H fun y => W y i j := fun i j => Md_reg (C := C) (H := l) (s := s) TF.lr sr Reg.one (fun _ => one_pos) v0 i j
  have tr : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (t y ᵥ* iv (W y)) a := fun h a => Reg.dot h fun j => Reg.iv Wr Wd j a
  have tu : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (W y *ᵥ t y) a := fun h a => Reg.dot (fun j => Wr a j) h
  have Xr : ∀ v a, Reg E H fun y => X y v a := fun v a => (Reg.inv (Reg.dot sr (TF.xr v)) fun y => (sp y v).ne').mul (TF.xr v a)
  have sc : ∀ y, s y ᵥ* iv (W y) = Pi.single (Fin.last (D + 1)) 1 := fun y => by
    funext i
    have h1 := Md_4 (C := C) (H := l y) (s := s y) v0 1 (iv (W y) *ᵥ Pi.single i 1)
    rw [show Md C (l y) (s y) v0 1 = W y from rfl, Matrix.mulVec_mulVec, mul_iv (Wd y), Matrix.one_mulVec, ← iv_dot, dotProduct_single, mul_one] at h1
    rw [← h1]; simp only [Pi.single_apply, eq_comm]
  obtain ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ns, a11⟩ := fam_of_realN hD GT hne (fun y => (R0 y).tr (Wd y)) (fun n => tr (TF.lr n)) (tr sr) (fun v => tu (Xr _)) (fun b => tu (Xr _)) M fun y y' => by rw [sc, sc]
  refine ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, fun y κ w σ' hw => ?_, fun ρ hρ => a8 ρ (fun b hb => ?_) fun v => ?_, a9, a10, ns, a11⟩
  · obtain ⟨T, c, h1, h2⟩ := a7 y κ w σ' hw
    refine ⟨T.trans (eqm (Wd y)).symm, fun a => c a * (s y ⬝ᵥ x y (.inl a))⁻¹, fun a => ⟨mul_pos (h1 a).1 (inv_pos.2 (sp y _)), ?_⟩, fun n v => ?_⟩
    · rw [LinearEquiv.trans_apply, (h1 a).2, map_smul, mul_smul]
      congr 1
      rw [LinearEquiv.symm_apply_eq, eqm_apply]
    · have := h2 n v
      rw [iv_dot] at this
      rw [LinearEquiv.trans_apply, eqm_symm]; exact this
  · obtain ⟨a, ha, q⟩ := hρ (.inl b) fun f hf => (CZ f b).1 (hb f fun a ha => (CZ f a).2 (hf a ha))
    obtain rfl := Sum.inl.inj q; exact ha
  · by_contra k; push Not at k
    obtain ⟨a, -, q⟩ := hρ (.inr v) fun f hf => (CH v f).2 (k f fun a ha => (CZ f a).2 (hf a ha))
    exact Sum.inl_ne_inr q

/-- the glue without a symmetry in every dimension, with no hypothesis -/
theorem glueAllN (D : ℕ) (hD : 3 ≤ D) : GlueThmN D := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact glueThmN (by omega) (goodTablesN (by omega) (PT4.Fdm.W.Sy.famHostW r))

end PT4.Jc.Ns
