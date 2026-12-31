/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Frame
public import Library.FacetEveryDimension.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The frame lemma in every dimension, any number of rows, depths that depend on the state.
As; the sums over the D forms are moved as a whole.

Notes on the statements. Any D and any space R^m. No cited theorem.

=== STATEMENTS
* frameR : The frame lemma, any dimension D, any number of cuts along one edge, depths that depend on the state: a map that takes the D forms of the edge and all cuts of the state q to positive multiples of those of the state q' has q = q'; with equal depths it is one positive scalar on these forms and on S and t (`frameR`).
* EcR : The cut r along an edge with D forms H_s, E^r = sum_s a^r_s H_s - e (S + c qr_r t).
-/

/-! # Facet family dim: frame

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fdm

open PT4.Dm

open PT4.Fa (qr)

variable {μ : Type}

/-- the cut number r along an edge -/
def EcR {D m : ℕ} (α : Fin 3 ⊕ μ → Fin D → ℝ) (e c : ℝ) (q : μ → ℝ) (H : Fin D → EV m) (S t : EV m) (r : Fin 3 ⊕ μ) : EV m := ∑ s, α r s • H s - e • (S + (c * qr q r) • t)

theorem EcR_dot {D m : ℕ} (α : Fin 3 ⊕ μ → Fin D → ℝ) (e c : ℝ) (q : μ → ℝ) (H : Fin D → EV m) (S t : EV m) (r : Fin 3 ⊕ μ) (y : EV m) :
    EcR α e c q H S t r ⬝ᵥ y = ∑ s, α r s * (H s ⬝ᵥ y) - e * (S ⬝ᵥ y + c * qr q r * (t ⬝ᵥ y)) := by
  unfold EcR
  rw [sub_dotProduct, sum_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]

theorem frameR {D m : ℕ} {α : Fin 3 ⊕ μ → Fin D → ℝ} (dt : ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0) {e c e' c' : ℝ} {q q' : μ → ℝ} (e0 : 0 < e) (e0' : 0 < e') (c0 : 0 < c) (c0' : 0 < c')
    {H H' : Fin D → EV m} {S S' t t' v w : EV m}
    (hv : ∀ s, H s ⬝ᵥ v = 0) (hw : ∀ s, H s ⬝ᵥ w = 0) (Sv : S ⬝ᵥ v = 1) (Sw : S ⬝ᵥ w = 1) (tv : t ⬝ᵥ v = 0) (tw : t ⬝ᵥ w = 1)
    (ind : ∀ d : Fin D → ℝ, (∀ y, ∑ s, d s * (H s ⬝ᵥ y) = 0) → d = 0) (Θ : EV m → EV m)
    (h1 : ∀ s, ∃ l : ℝ, 0 < l ∧ ∀ y, H' s ⬝ᵥ Θ y = l * (H s ⬝ᵥ y))
    (h2 : ∀ r, ∃ m : ℝ, 0 < m ∧ ∀ y, EcR α e' c' q' H' S' t' r ⬝ᵥ Θ y = m * (EcR α e c q H S t r ⬝ᵥ y)) :
    q = q' ∧ (e = e' → c = c' → ∃ m : ℝ, 0 < m ∧ (∀ s y, H' s ⬝ᵥ Θ y = m * (H s ⬝ᵥ y)) ∧ (∀ y, S' ⬝ᵥ Θ y = m * (S ⬝ᵥ y)) ∧ ∀ y, t' ⬝ᵥ Θ y = m * (t ⬝ᵥ y)) := by
  choose l l0 hl using h1
  choose m m0 hm using h2
  have R : ∀ r y, ∑ s, α r s * (l s * (H s ⬝ᵥ y)) - e' * (S' ⬝ᵥ Θ y + c' * qr q' r * (t' ⬝ᵥ Θ y)) = m r * (∑ s, α r s * (H s ⬝ᵥ y) - e * (S ⬝ᵥ y + c * qr q r * (t ⬝ᵥ y))) := fun r y => by
    rw [← EcR_dot, ← hm, EcR_dot]; simp only [hl]
  have Rv : ∀ r, e' * (S' ⬝ᵥ Θ v) + c' * qr q' r * (e' * (t' ⬝ᵥ Θ v)) = e * m r := fun r => by
    have := R r v
    simp only [hv, Sv, tv, mul_zero, Finset.sum_const_zero, zero_sub, add_zero, mul_one] at this
    linear_combination -this
  have Rw : ∀ r, e' * (S' ⬝ᵥ Θ w) + c' * qr q' r * (e' * (t' ⬝ᵥ Θ w)) = e * m r * (1 + c * qr q r) := fun r => by
    have := R r w
    simp only [hw, Sw, tw, mul_zero, Finset.sum_const_zero, zero_sub, mul_one] at this
    linear_combination -this
  have k0 : ∀ q : μ → ℝ, qr q (.inl 0) = 0 := fun _ => rfl
  have k1 : ∀ q : μ → ℝ, qr q (.inl 1) = 1 := fun _ => rfl
  have k2 : ∀ q : μ → ℝ, qr q (.inl 2) = 2 := fun _ => rfl
  have v0 := Rv (.inl 0); have v1 := Rv (.inl 1); have v2 := Rv (.inl 2)
  have w0 := Rw (.inl 0); have w1 := Rw (.inl 1); have w2 := Rw (.inl 2)
  rw [k0] at v0; rw [k1] at v1; rw [k2] at v2
  rw [k0, k0] at w0; rw [k1, k1] at w1; rw [k2, k2] at w2
  have em : 0 < e * m (.inl 0) := mul_pos e0 (m0 _)
  have b0 : e' * (t' ⬝ᵥ Θ v) = 0 := by
    have : c * c' * (e' * (t' ⬝ᵥ Θ v)) = 0 := by
      linear_combination -(1 / 2 : ℝ) * w2 + w1 - (1 / 2 : ℝ) * w0 + (1 / 2 : ℝ) * (1 + 2 * c) * v2 - (1 + c) * v1 + (1 / 2 : ℝ) * v0
    exact (mul_eq_zero.1 this).resolve_left (mul_pos c0 c0').ne'
  have me : ∀ r, e * m r = e * m (.inl 0) := fun r => by rw [← Rv r, ← v0, b0]; ring
  have bm : c' * (e' * (t' ⬝ᵥ Θ w)) = c * (e * m (.inl 0)) := by rw [me] at w1; linear_combination w1 - w0
  have qe : q = q' := funext fun a => by
    have := Rw (.inr a)
    rw [me] at this
    have h : c * (e * m (.inl 0)) * (q' a - q a) = 0 := by
      show c * (e * m (.inl 0)) * (qr q' (.inr a) - qr q (.inr a)) = 0
      linear_combination this - w0 - qr q' (.inr a) * bm
    linarith [(mul_eq_zero.1 h).resolve_left (mul_pos c0 em).ne']
  refine ⟨qe, ?_⟩
  rintro rfl rfl
  subst qe
  have me' : ∀ r, m r = m (.inl 0) := fun r => mul_left_cancel₀ e0.ne' (me r)
  have le : ∀ s, l s = m (.inl 0) := by
    have := ind (fun s => (α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s) * (l s - m (.inl 0))) fun y => by
      have r0 := R (.inl 0) y; have r1 := R (.inl 1) y; have r2 := R (.inl 2) y
      rw [k0] at r0; rw [k1, me' (.inl 1)] at r1; rw [k2, me' (.inl 2)] at r2
      have x : ∑ s, (α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s) * (l s - m (.inl 0)) * (H s ⬝ᵥ y) = (∑ s, α (.inl 0) s * (l s * (H s ⬝ᵥ y)) - 2 * ∑ s, α (.inl 1) s * (l s * (H s ⬝ᵥ y)) + ∑ s, α (.inl 2) s * (l s * (H s ⬝ᵥ y)))
          - m (.inl 0) * (∑ s, α (.inl 0) s * (H s ⬝ᵥ y) - 2 * ∑ s, α (.inl 1) s * (H s ⬝ᵥ y) + ∑ s, α (.inl 2) s * (H s ⬝ᵥ y)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [x]
      linear_combination r0 - 2 * r1 + r2
    intro s
    have := (mul_eq_zero.1 (congrFun this s)).resolve_left (dt s)
    linarith
  have pl : ∀ (r : Fin 3 ⊕ μ) y, ∑ s, α r s * (m (.inl 0) * (H s ⬝ᵥ y)) = m (.inl 0) * ∑ s, α r s * (H s ⬝ᵥ y) := fun r y => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have Se : ∀ y, S' ⬝ᵥ Θ y = m (.inl 0) * (S ⬝ᵥ y) := fun y => by
    have r0 := R (.inl 0) y
    rw [k0] at r0
    simp only [le, pl] at r0
    exact mul_left_cancel₀ e0.ne' (by linear_combination -r0)
  refine ⟨m (.inl 0), m0 _, fun s y => by rw [hl, le], Se, fun y => ?_⟩
  have r1 := R (.inl 1) y
  rw [k1, me' (.inl 1)] at r1
  simp only [le, pl] at r1
  rw [Se] at r1
  exact mul_left_cancel₀ (mul_pos e0 c0).ne' (by linear_combination -r1)

end PT4.Fdm
