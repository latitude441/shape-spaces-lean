/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetK.Polar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

FURTHER CONSTANT VERTICES. A finite family of cones x^s in R^5 with k classes, locked by cell forms, stays a type with k classes after one adds constant vectors W_o that are known from the cell forms and from constant forms Y_j.
(1) x^s u W is in convex position: the sum of the forms (cells and Y) that are 0 at a vector is 0 at no other vector, because a second one would be a multiple of the first. (2) The lattices agree by the hypothesis `lat`.
(3) Let w realize the lattice. The cell forms give facets of w; by `rig` a linear isomorphism Psi carries them to the cell forms of one s'. The vectors x^s'_v are known from the cells, so Psi(w_v) is a positive multiple of x^s'_v. The form of w for Y_j is 0 at the v with Y_j(x_v) = 0, so it is a positive multiple of Y_j. So the vectors w_o are 0 at the cells and the Y_j at which W_o is 0, and Psi(w_o) is a positive multiple of W_o. (4) An equivalence of two members restricts to the x^s, so the classes stay different.

Notes on the statements. All hypotheses are explicit fields of `Conf`; no field speaks of realizations near one. No cited theorem, no table.

=== STATEMENTS
* pts_of : a homogeneous polytope gives a polytope
-/

/-! # Facet k: conf

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fk

open PT4Fin PT4.Fv PT4.Sm2

/-- a form as a vector -/
def dv (φ : Dual ℝ E5) : E5 := fun a => φ (Pi.single a 1)

theorem dv_dot (φ : Dual ℝ E5) (x : E5) : dv φ ⬝ᵥ x = φ x := by
  conv_rhs => rw [show x = ∑ i, x i • (Pi.single i (1 : ℝ) : E5) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, dv, mul_comm]

/-- a vector as a form -/
def vd (z : E5) : Dual ℝ E5 := dotProductBilin ℝ ℝ z

theorem vd_apply (z x : E5) : vd z x = z ⬝ᵥ x := rfl

/-- a homogeneous polytope gives a polytope -/
theorem pts_of {U : Type} [Fintype U] [Nonempty U] {x : U → E5} (h : PU6.HPoly x) :
    ∃ (T : Eh 4 ≃ₗ[ℝ] E5) (v : U → Fin 4 → ℝ) (c : U → ℝ), IsPolytope v ∧ (∀ i, 0 < c i) ∧ ∀ i, T (hom v i) = c i • x i := by
  obtain ⟨φ, hφ⟩ := h.pos
  have hl : ∀ i, 0 < dv φ ⬝ᵥ x i := fun i => by rw [dv_dot]; exact hφ i
  have l0 : dv φ ≠ 0 := by
    intro e
    have := hl (Classical.arbitrary U)
    rw [e, zero_dotProduct] at this; exact lt_irrefl _ this
  obtain ⟨T, hT⟩ := chart (dv φ) l0
  let v : U → Fin 4 → ℝ := fun i => (dv φ ⬝ᵥ x i)⁻¹ • (T.symm (x i)).2
  have hv : ∀ i, T (hom v i) = (dv φ ⬝ᵥ x i)⁻¹ • x i := by
    intro i
    have e : hom v i = (dv φ ⬝ᵥ x i)⁻¹ • T.symm (x i) := by
      apply Prod.ext
      · show (1 : ℝ) = (dv φ ⬝ᵥ x i)⁻¹ * (T.symm (x i)).1
        rw [← hT, LinearEquiv.apply_symm_apply, inv_mul_cancel₀ (hl i).ne']
      · rfl
    rw [e, map_smul, LinearEquiv.apply_symm_apply]
  refine ⟨T, v, _, ?_, fun i => inv_pos.2 (hl i), hv⟩
  refine PT4.Arith.poly_chart T x h v (fun i => dv φ ⬝ᵥ x i) hl fun i => ?_
  have := hv i
  show x i = _ • T (hom v i)
  rw [this, smul_smul, mul_inv_cancel₀ (hl i).ne', one_smul]

end PT4.Fk
