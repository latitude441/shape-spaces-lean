/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs
public import Library.Polar.SpaceDc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE TABLE LEMMA, R1.
Let M(i, Z) = N_Z(x_i). The rows of M are the images of the x_i under the linear map N = (N_Z)_Z, so their span R has dimension <= d + 1. M has the zero pattern of the facets of the polytope v, so by the pattern lemma its rank is d + 1 exactly; so N is injective on E1 = span(x_i). The realization lemma gives a polytope w with the face lattice of v and with M as a slack matrix: N_Z(x_i) = k_i a_Z(1, w_i). The map (1, w_i) -> k_i^-1 x_i is linear: both sides have the same values under all N_Z, and N is injective on E1. The facets of w are the facets of v, and these are the zero sets of the N_Z. (cone) Let y in E1 with N_Z(y) >= 0 for all Z. Then y = Psi(z), and a_Z(z) >= 0 for the forms a_Z of all facets of w; each form that is >= 0 at all (1, w_i) is a combination of the a_Z with coefficients >= 0 (`Pat.cone`), so it is >= 0 at z, and by the lemma of Farkas z is such a combination of the (1, w_i).

Notes on the statements. F is any finite-dimensional real space and x spans a subspace of dimension d + 1 in it (in the text F is R^5 and d = 4, or a face). The table is the one of the facets: N_Z(x_i) >= 0, and = 0 exactly for i in Z.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: table

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.GConv

open PT4Fin (Eh hom)

variable {d : ℕ} {V : Type} [Fintype V] {v : V → Fin d → ℝ} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

theorem tableLemma : TableLemma := by
  classical
  intro d V _ v hv F _ _ _ x N hx hN
  let M : V × Fac v → ℝ := fun p => N p.2 (x p.1)
  have hM : Pos v M := ⟨fun i Z hi => (hN Z i).2.2 hi, fun i Z hi => lt_of_le_of_ne (hN Z i).1 fun k => hi ((hN Z i).2.1 k.symm)⟩
  let E1 := Submodule.span ℝ (Set.range x)
  let A : F →ₗ[ℝ] (Fac v → ℝ) := LinearMap.pi N
  have mp : E1.map A = R M := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hd : finrank ℝ (R M) ≤ d + 1 := by rw [← mp, ← hx]; exact Submodule.finrank_map_le A E1
  have hd' := pat_dim hv hM hd
  -- A is injective on E1
  have Ainj : ∀ y ∈ E1, A y = 0 → y = 0 := by
    let B : E1 →ₗ[ℝ] (Fac v → ℝ) := A.comp E1.subtype
    have rB : LinearMap.range B = R M := by rw [← mp, LinearMap.range_comp, Submodule.range_subtype]
    have kB : LinearMap.ker B = ⊥ := by
      have := LinearMap.finrank_range_add_finrank_ker B
      rw [rB, hd', hx] at this
      exact Submodule.finrank_eq_zero.1 (by omega)
    intro y hy h
    have : (⟨y, hy⟩ : E1) ∈ LinearMap.ker B := h
    rw [kB, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨w1, w2, k, a, hk, hs⟩ := real_of hv hz hM hd
  set w := ch z M
  -- the inverse of A on E1
  let B : E1 →ₗ[ℝ] R M := (A.comp E1.subtype).codRestrict (R M) fun y => by rw [← mp]; exact ⟨y.1, y.2, rfl⟩
  have Bi : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro y h
    exact Subtype.ext (Ainj y.1 y.2 (congrArg Subtype.val h))
  let Be : E1 ≃ₗ[ℝ] R M := LinearEquiv.ofInjectiveOfFinrankEq B Bi (by rw [hd', hx])
  let a' : Eh d →ₗ[ℝ] (Fac v → ℝ) := LinearMap.pi a
  have a'v : ∀ i, a' (hom w i) = (k i)⁻¹ • fun Z => M (i, Z) := fun i => by
    funext Z
    show a Z (1, w i) = (k i)⁻¹ * M (i, Z)
    rw [hs, inv_mul_cancel_left₀ (hk i).ne']
  have sp : Submodule.span ℝ (Set.range (hom w)) = ⊤ := Submodule.eq_top_of_finrank_eq (by have := rk_univ w1; rw [rk, Set.image_univ] at this; rw [this, PT4Fin.finrank_Eh])
  have a'R : ∀ y, a' y ∈ R M := fun y => by
    have : y ∈ Submodule.span ℝ (Set.range (hom w)) := by rw [sp]; trivial
    induction this using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [a'v]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  let Ψ1 : Eh d →ₗ[ℝ] E1 := Be.symm.toLinearMap.comp (a'.codRestrict (R M) a'R)
  let Ψ : Eh d →ₗ[ℝ] F := E1.subtype.comp Ψ1
  have AΨ : ∀ y, A (Ψ y) = a' y := fun y => by
    have : B (Ψ1 y) = ⟨a' y, a'R y⟩ := Be.apply_symm_apply _
    exact congrArg Subtype.val this
  have ΨE : ∀ y, Ψ y ∈ E1 := fun y => (Ψ1 y).2
  have Ψv : ∀ i, Ψ (hom w i) = (k i)⁻¹ • x i := fun i => by
    have := Ainj (Ψ (hom w i) - (k i)⁻¹ • x i) (sub_mem (ΨE _) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (by rw [map_sub, AΨ, a'v, map_smul]; exact sub_self _)
    exact sub_eq_zero.1 this
  have rng : LinearMap.range Ψ = E1 := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩; exact ΨE y
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨k i • hom w i, by rw [map_smul, Ψv, smul_smul, mul_inv_cancel₀ (hk i).ne', one_smul]⟩
  have Ψi : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    have := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [rng, hx, PT4Fin.finrank_Eh] at this
    exact Submodule.finrank_eq_zero.1 (by omega)
  have fw : ∀ Z : Set V, PT4Fin.IsFacet w Z ↔ PT4Fin.IsFacet v Z := fun Z => fac_real ⟨w, w1, w2⟩ Z
  have Zf : ∀ Z : Fac v, {i | N Z (x i) = 0} = Z.1 := fun Z => Set.ext fun i => (hN Z i).2
  refine ⟨w, Ψ, fun i => (k i)⁻¹, w1, w2, Ψi, fun i => ⟨inv_pos.2 (hk i), Ψv i⟩, fun Z => ?_, fun y hy hy' => ?_⟩
  · rw [fw]
    constructor
    · exact fun h => ⟨⟨Z, h⟩, (Zf ⟨Z, h⟩).symm⟩
    · rintro ⟨f, rfl⟩; rw [Zf]; exact f.2
  · -- the cone
    have P := pat hv hM hd
    -- each form that is >= 0 at the x_i is >= 0 at y
    have key : ∀ f : Dual ℝ (R M), (∀ i, 0 ≤ f (xr M i)) → 0 ≤ f (B ⟨y, hy⟩) := fun f hf => by
      obtain ⟨c, c0, hc⟩ := P.cone _ {i | f (xr M i) = 0} rfl ((P.faces _).1 ⟨f, fun i hi => hi, fun i hi => lt_of_le_of_ne (hf i) fun q => hi q.symm⟩) f (fun i hi => hi) fun _ _ _ _ j _ => hf j
      rw [hc]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun Z _ => mul_nonneg (c0 Z) (hy' Z)
    let b := (finBasisOfFinrankEq ℝ (R M) hd')
    let e := b.equivFun
    obtain ⟨c, c0, hc⟩ := PT4.Du.farkas (fun i => e (xr M i)) (fun j => ∑ Z, fr M Z (b j)) (fun i => by
        have : (fun j => ∑ Z, fr M Z (b j)) ⬝ᵥ e (xr M i) = ∑ Z, M (i, Z) := by
          have h1 : ∀ y : R M, (fun j => ∑ Z, fr M Z (b j)) ⬝ᵥ e y = ∑ Z, fr M Z y := fun y => by
            conv_rhs => rw [← b.sum_equivFun y]
            simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [h1]; rfl
        rw [this]; exact row_pos hM i) (e (B ⟨y, hy⟩)) fun g hg => by
      let f : Dual ℝ (R M) := (∑ j, g j • LinearMap.proj j : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ).comp e.toLinearMap
      have fg : ∀ y, f y = g ⬝ᵥ e y := fun y => by simp [f, dotProduct]
      rw [← fg]; exact key f fun i => by rw [fg]; exact hg i
    refine ⟨c, c0, ?_⟩
    have h2 : B ⟨y, hy⟩ = ∑ i, c i • xr M i := by
      apply e.injective; rw [hc, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have h3 := Ainj (y - ∑ i, c i • x i) (sub_mem hy (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (by
      rw [map_sub, map_sum, sub_eq_zero]
      have := congrArg Subtype.val h2
      rw [show (B ⟨y, hy⟩ : R M).1 = A y from rfl] at this
      rw [this]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_smul]; rfl)
    exact sub_eq_zero.1 h3

end PT4.Jc
