/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Cutcone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.5, for the forms with a base that moves with y. Written from the Lean proof.

bas_ex. The number of the forms h_i, s, t at an edge is the dimension of the space, and only the zero vector is 0 on all of them, so they are a basis.
frameG. Let the edge join v = (a, q) and w = (b, q'). (1) In the bases of bas_ex for y and for y' the forms of the edge have the normal form with depth 1 and slope factor 1. (2) Some number o_k at y' is not 0. If all are 0, then q = q', and the images of y' under the inverses of a and of b have the same coordinates, so they are equal; then g = b a^(-1) takes v to w and fixes y', and this is excluded. (3) The lemma on one edge applies. It uses the rows with the slopes 0, o/2, o, o^3 and o m, and the condition that A(0) - 2 A(o/2) + A(o) is not 0 in each coordinate. It gives that the sums of the coefficients and the numbers m are equal, and one of two cases. (4) First case: the numbers o are equal, and the map is a positive multiple of the identity in the bases. The numbers m and o determine the coordinates of the point, so y = y'. (5) Second case: the numbers o have opposite signs, and the map changes only the sign of t. Then q = q', and g = b a^(-1) takes v to w. The equations for m and o give y' = gy. The isometry g keeps the h_i and s and changes the sign of t. So the map is a positive multiple of the map of g, because both agree on a basis of forms.

=== STATEMENTS
* frameG : Let an edge of the graph of the corners join v and w, and let a linear bijection take the facet forms and cuts at this edge for the point y to positive multiples of those for the point y'. Then y = y' and the bijection is a positive multiple of the identity, or there is g in G with gv = w and y' = gy and the bijection is a positive multiple of the map of g.
* bas_ex : The D common forms of an edge, s and t are a basis of the linear forms if only the zero vector is 0 on all of them.
-/

/-! # Group with marked faces: frame

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Syd

/-- the basis of the forms at one edge -/
theorem bas_ex {D : ℕ} (h : Fin D → EV (D + 2)) (s t : EV (D + 2)) (hk : ∀ z, (∀ k, h k ⬝ᵥ z = 0) → s ⬝ᵥ z = 0 → t ⬝ᵥ z = 0 → z = 0) :
    ∃ b : Basis (Fin D ⊕ Bool) ℝ (EV (D + 2)), (∀ k, b (.inl k) = h k) ∧ b (.inr false) = s ∧ b (.inr true) = t := by
  let w : Fin D ⊕ Bool → EV (D + 2) := Sum.elim h fun b => if b then t else s
  have li : LinearIndependent ℝ w := li_of_ker w (by simp) fun y hy => hk y (fun k => hy (.inl k)) (hy (.inr false)) (hy (.inr true))
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' w li (by simp), fun k => ?_, ?_, ?_⟩ <;> rw [coe_basisOfLinearIndependentOfCardEqFinrank'] <;> rfl

variable {D : ℕ} {G Q Y ν : Type} [Group G] [Fintype G] [Fintype Q] [MulAction G Y] {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)}

/-- THE FRAME LEMMA FOR FORMS THAT MOVE WITH THE STATE: one state and one frame, or the reflection of the edge -/
theorem frameG {ze : Y → ν → ℝ} (zi : Function.Injective ze) (hD : 0 < D) {τ : (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (tr : Trip trS τ) {v w : G × Q} (nf : ∀ g, sh g v = w → ∀ y : Y, g • y ≠ y)
    {h : Y → Fin D → EV (D + 2)} {s : EV (D + 2)} {t : Y → EV (D + 2)} {e c : Y → ℝ} (e0 : ∀ y, 0 < e y) (c0 : ∀ y, 0 < c y)
    (hk : ∀ y z, (∀ k, h y k ⬝ᵥ z = 0) → s ⬝ᵥ z = 0 → t y ⬝ᵥ z = 0 → z = 0)
    (Th : ∀ g, sh g v = w → ∀ y k z, h (g • y) k ⬝ᵥ T g z = h y k ⬝ᵥ z) (Ts : ∀ g z, s ⬝ᵥ T g z = s ⬝ᵥ z) (Tt : ∀ g, sh g v = w → ∀ y z, t (g • y) ⬝ᵥ T g z = -(t y ⬝ᵥ z))
    (ei : ∀ g : G, ∀ y, e (g • y) = e y) (ci : ∀ g : G, ∀ y, c (g • y) = c y) (y y' : Y) (Θ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (m1 : ∀ k, ∃ a : ℝ, 0 < a ∧ ∀ z, h y' k ⬝ᵥ Θ z = a * (h y k ⬝ᵥ z))
    (m2 : ∀ r, ∃ a : ℝ, 0 < a ∧ ∀ z, EcG τ (e y') (fun r => c y' * slo ze y' v w r) (h y') s (t y') r ⬝ᵥ Θ z = a * (EcG τ (e y) (fun r => c y * slo ze y v w r) (h y) s (t y) r ⬝ᵥ z)) :
    (y = y' ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Θ z = a • z) ∨ ∃ g, sh g v = w ∧ y' = g • y ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Θ z = a • T g z := by
  classical
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have bb := fun y => bas_ex (h y) (e y • s) ((e y * c y) • t y) fun z h1 h2 h3 => hk y z h1 (by
      rw [smul_dotProduct, smul_eq_mul] at h2; exact (mul_eq_zero.1 h2).resolve_left (e0 y).ne') (by
      rw [smul_dotProduct, smul_eq_mul] at h3; exact (mul_eq_zero.1 h3).resolve_left (mul_pos (e0 y) (c0 y)).ne')
  choose b b1 b2 b3 using bb
  let A0 : EV (D + 2) →ₗ[ℝ] EV (D + 2) := (LinearMap.toMatrix' Θ.toLinearMap).vecMulLinear
  have hA0 : ∀ t z, A0 t ⬝ᵥ z = t ⬝ᵥ Θ z := fun t z => by
    show (t ᵥ* LinearMap.toMatrix' Θ.toLinearMap) ⬝ᵥ z = _
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]; rfl
  have ext0 : ∀ {t t' : EV (D + 2)}, (∀ z, t ⬝ᵥ z = t' ⬝ᵥ z) → t = t' := fun {t t'} h => by
    ext a; have := h (Pi.single a 1); simpa [dotProduct_single] using this
  have iA0 : Function.Injective A0 := fun t t' h => ext0 fun z => by
    have := congrArg (· ⬝ᵥ Θ.symm z) h
    simpa only [hA0, LinearEquiv.apply_symm_apply] using this
  let ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := (b y).equiv (b y') (Equiv.refl _)
  have hψ : ∀ i, ψ (b y i) = b y' i := fun i => (b y).equiv_apply i (b y') (Equiv.refl _)
  let A : EV (D + 2) →ₗ[ℝ] EV (D + 2) := ψ.toLinearMap ∘ₗ A0
  have iA : Function.Injective A := ψ.injective.comp iA0
  have Ee : ∀ y r, EcG τ (e y) (fun r => c y * slo ze y v w r) (h y) s (t y) r = Ecut (b y) τ 1 1 (slo ze y v w) r := fun y r => by
    unfold EcG Ecut; simp only [b1, b2, b3, one_mul, one_smul, smul_add, smul_smul]
    congr 3; ring
  have Eψ : ∀ u r, ψ (Ecut (b y) τ 1 1 u r) = Ecut (b y') τ 1 1 u r := fun u r => by
    simp only [Ecut, map_sub, map_sum, map_smul, map_add, hψ]
  have ne : ∃ m, oo ze y' v w m ≠ 0 := by
    by_contra hc
    push Not at hc
    have q : v.2 = w.2 := sg_zero (hc none)
    have h1 : sh (w.1 * v.1⁻¹) v = w := Prod.ext (inv_mul_cancel_right _ _) q
    refine nf _ h1 y' ?_
    have h2 : ze (v.1⁻¹ • y') = ze (w.1⁻¹ • y') := funext fun j => by
      have : (ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2 = 0 := hc (some j)
      linarith
    have h3 : v.1⁻¹ • y' = w.1⁻¹ • y' := zi h2
    rw [mul_smul, h3, smul_inv_smul]
  obtain ⟨ee, a, a0, h⟩ := edge_mirror (b := b y') (a := τ) (ep := 1) (ka := 1) one_ne_zero one_ne_zero iA (u := slo ze y' v w) (u' := slo ze y v w) (fun k => by
      obtain ⟨a, a0, ha⟩ := m1 k
      refine ⟨a, a0, ?_⟩
      have : A0 (b y' (.inl k)) = a • b y (.inl k) := ext0 fun z => by rw [hA0, b1, b1, ha, smul_dotProduct, smul_eq_mul]
      show ψ (A0 _) = _
      rw [this, map_smul, hψ]) (fun r => by
      obtain ⟨a, a0, ha⟩ := m2 r
      refine ⟨a, a0, ?_⟩
      have : A0 (Ecut (b y') τ 1 1 (slo ze y' v w) r) = a • Ecut (b y) τ 1 1 (slo ze y v w) r := ext0 fun z => by rw [hA0, ← Ee, ← Ee, ha, smul_dotProduct, smul_eq_mul]
      show ψ (A0 _) = _
      rw [this, map_smul, Eψ])
    (o := oo ze y' v w) (o' := oo ze y v w) (e := ev' ze y' v w) (e' := ev' ze y v w) (z := .inl 0) (hf := fun m => .inr (.inl (m, 0))) (id' := fun m => .inr (.inl (m, 1))) (cu := fun m => .inr (.inl (m, 2)))
    (pr := fun m j => .inr (.inr (m, j))) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun m k => tr m k) ne
  have ee' : ∀ j, (ze (v.1⁻¹ • y) j + ze (w.1⁻¹ • y) j) / 2 = (ze (v.1⁻¹ • y') j + ze (w.1⁻¹ • y') j) / 2 := fun j => congrFun ee (some j)
  have back : ∀ (i) (d : ℝ), A (b y' i) = d • b y' i → ∀ z, b y' i ⬝ᵥ Θ z = d * (b y i ⬝ᵥ z) := fun i d hd z => by
    have : A0 (b y' i) = d • b y i := ψ.injective (by rw [map_smul, hψ]; exact hd)
    rw [← hA0, this, smul_dotProduct, smul_eq_mul]
  -- a vector is fixed by the forms at y'
  have fin : ∀ z z' : EV (D + 2), (∀ i, b y' i ⬝ᵥ z = b y' i ⬝ᵥ z') → z = z' := fun z z' hz => by
    have key : ∀ t : EV (D + 2), t ⬝ᵥ z = t ⬝ᵥ z' := fun t => by
      have : (dotProductBilin ℝ ℝ).flip z = ((dotProductBilin ℝ ℝ).flip z' : EV (D + 2) →ₗ[ℝ] ℝ) := (b y').ext hz
      exact LinearMap.congr_fun this t
    ext a; have := key (Pi.single a 1); simpa [single_dotProduct] using this
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have o1 : ∀ j, (ze (v.1⁻¹ • y) j - ze (w.1⁻¹ • y) j) / 2 = (ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2 := fun j => congrFun h1 (some j)
    have yy : y = y' := smul_left_cancel _ (zi (funext fun j => by have := o1 j; have := ee' j; linarith) : v.1⁻¹ • y = v.1⁻¹ • y')
    subst yy
    refine ⟨rfl, a, a0, fun z => fin _ _ fun i => ?_⟩
    rw [back i a (by rw [h2]; rfl), dotProduct_smul, smul_eq_mul]
  · right
    have o1 : ∀ j, (ze (v.1⁻¹ • y) j - ze (w.1⁻¹ • y) j) / 2 = -((ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2) := fun j => congrFun h1 (some j)
    have q : v.2 = w.2 := sg_zero (by have : sg v.2 w.2 = -sg v.2 w.2 := congrFun h1 none; linarith)
    have g1 : sh (w.1 * v.1⁻¹) v = w := Prod.ext (inv_mul_cancel_right _ _) q
    have yy : y' = (w.1 * v.1⁻¹) • y := by
      have : w.1⁻¹ • y' = v.1⁻¹ • y := zi (funext fun j => by have := o1 j; have := ee' j; linarith)
      rw [mul_smul, ← this, smul_inv_smul]
    refine ⟨w.1 * v.1⁻¹, g1, yy, a, a0, fun z => fin _ _ fun i => ?_⟩
    rw [dotProduct_smul, smul_eq_mul]
    rcases i with k | (_ | _)
    · rw [back (.inl k) a (by rw [h2, LinearMap.smul_apply, flp, Basis.constr_basis])]
      rw [b1, b1, yy, Th _ g1]
    · rw [back (.inr false) a (by rw [h2, LinearMap.smul_apply, flp, Basis.constr_basis])]
      rw [b2, b2, yy, ei, smul_dotProduct, smul_dotProduct, Ts]
    · rw [back (.inr true) (-a) (by rw [h2, LinearMap.smul_apply, flp, Basis.constr_basis, smul_neg, neg_smul])]
      rw [b3, b3, yy, ei, ci, smul_dotProduct, smul_dotProduct, Tt _ g1]; simp only [smul_eq_mul]; ring

end PT4.Gf
