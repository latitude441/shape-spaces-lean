/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.PairsDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

From a cone with both descriptions to a 4-polytope in the words, with the number of facets.
Take l > 0 on the rays and a linear isomorphism T of R x R^4 with R^5 with l(T(t,y)) = t; v_i is the point with T(1,v_i) = x_i / l(x_i). Faces of v are the zero sets of the forms H >= 0 on the rays. H = sum of the facet forms at x_i shows that {i} is a face, so v is in convex position. A second realization w gives rays (1,w), and HU gives the projective map. If Z is a facet with form H = sum c_f h_f, c_f >= 0, then some c_f > 0, Z is in the zero set of h_f, so equal to it. If H vanishes on the zero set of h_f, then H = c h_f; so this zero set is a maximal proper face. Different f have different zero sets.

Notes on the statements. The end theorem `real` has the definitions only.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Polytopes: pairs real

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fv

/-- an affine chart -/
theorem chart (l : E5) (l0 : l ≠ 0) : ∃ T : PT4Fin.Eh 4 ≃ₗ[ℝ] E5, ∀ p, l ⬝ᵥ T p = p.1 := by
  let L : E5 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ l
  have hL : ∀ y, L y = l ⬝ᵥ y := fun y => rfl
  have ll : l ⬝ᵥ l ≠ 0 := fun h => l0 (dotProduct_self_eq_zero.1 h)
  obtain ⟨e0, he0⟩ : ∃ e0 : E5, L e0 = 1 := ⟨(l ⬝ᵥ l)⁻¹ • l, by rw [hL, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ll]⟩
  have hs : Function.Surjective L := fun t => ⟨t • e0, by rw [map_smul, he0, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hk
  let φ : LinearMap.ker L ≃ₗ[ℝ] (Fin 4 → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] E5 := (LinearMap.toSpanSingleton ℝ E5 e0).coprod ((LinearMap.ker L).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e0 + (φ.symm u : E5) := fun t u => by simp [Ψ]
  have hlΨ : ∀ t u, L (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he0, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hlΨ t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin 4 → ℝ)) = finrank ℝ E5 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have surΨ : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injΨ
  exact ⟨LinearEquiv.ofBijective Ψ ⟨injΨ, surΨ⟩, fun p => hlΨ p.1 p.2⟩

end PT4.Fv
