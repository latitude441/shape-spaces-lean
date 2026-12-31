/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Subgroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let Q be a polytope with 0 as an inner point, let Z_1 < ... < Z_d be a complete flag of its faces and let b_i be the mean of the vertices in Z_i. The library theorem `flag_ind` says that b_1, ..., b_d are independent, so they are a basis. Let A be a linear bijection that takes the vertex a to the vertex s(a). If s keeps Z_i, then A permutes the vertices in Z_i, so it fixes b_i (`lE_mean`).
free_lin. If s keeps all Z_i, then A fixes a basis, so A = 1.
hyper_lin. If s keeps all Z_i but one, Z_o, then A fixes all b_i with i not o. Let n be the coordinate of b_o in this basis. It is a linear form that is not 0, because n(b_o) = 1. If n(x) = 0, then x is a combination of the b_i with i not o, so A x = x. No inner product is used.

=== STATEMENTS
* FixesHyperplane A : A is not the identity, and for some row a that is not 0 A fixes each x with a_1 x_1 + ... + a_d x_d = 0. For an element of finite order of the orthogonal group this says that A is a reflection.
* free_lin : A linear bijection that permutes the vertices of a polytope around 0 and keeps each face of a complete flag is the identity.
* hyper_lin : A linear bijection, not the identity, that permutes the vertices of a polytope around 0 and keeps each face of a complete flag with one exception fixes each point of a hyperplane through 0.
-/

/-! # Fields of realization with a group: elements that fix a hyperplane -/

open Module PT4.Syd

namespace NamelessShapes.Fields

/-- A linear bijection A of R^d, not the identity, that fixes each point of a hyperplane through 0: the hyperplane is the set of the zeros of the linear form with the coefficients a, a ≠ 0. This is the word "reflection" for a finite group of matrices that need not be orthogonal. -/
def FixesHyperplane {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  A ≠ 1 ∧ ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∀ x : Fin d → ℝ, ∑ k, a k * x k = 0 → A x = x

/-- the map A on the Euclidean space with the same coordinates -/
noncomputable def lE {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Ed d →ₗ[ℝ] Ed d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ A.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

section

variable {V : Type} [Fintype V] {d : ℕ} {Q : V → Fin d → ℝ} {A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)} {σ : Equiv.Perm V}

/-- If A permutes the vertices by σ and σ keeps the set Z of names, then A fixes the mean of the vertices in Z. Hand proof: A permutes the terms of the sum. -/
theorem lE_mean (h : ∀ a, A (Q a) = Q (σ a)) {Z : Set V} (hZ : σ '' Z = Z) : lE A (bc Q Z) = bc Q Z := by
  classical
  unfold bc
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun a _ => σ a) (fun a ha => ?_) (fun a _ b _ e => σ.injective e) (fun b hb => ?_) fun a _ => ?_
  · rw [Set.mem_toFinset] at ha ⊢; rw [← hZ]; exact Set.mem_image_of_mem _ ha
  · rw [Set.mem_toFinset, ← hZ] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, Set.mem_toFinset.2 ha, rfl⟩
  · show pE (A (Q a)) = pE (Q (σ a)); rw [h]

/-- A LINEAR MAP THAT KEEPS A COMPLETE FLAG IS 1. Let Q be a polytope around 0 and let the linear bijection A take the vertex a to the vertex σ(a). If σ keeps each face of a complete flag, then A = 1. Hand proof: A fixes the means of the faces of the flag, and these are a basis. -/
theorem free_lin (h0 : In0 Q) {Z : Fin d → Set V} (hZ : Flag Q d Z) (h : ∀ a, A (Q a) = Q (σ a)) (hk : ∀ i, σ '' Z i = Z i) : A = 1 := by
  have li := flag_ind h0 hZ
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have e : lE A = LinearMap.id := LinearMap.ext_on sp (by rintro _ ⟨i, rfl⟩; exact lE_mean h (hk i))
  exact LinearEquiv.ext fun x => (WithLp.toLp_injective 2) (LinearMap.congr_fun e (pE x))

/-- A LINEAR MAP THAT KEEPS A COMPLETE FLAG BUT ONE FACE FIXES A HYPERPLANE. Let Q be a polytope around 0 and let the linear bijection A ≠ 1 take the vertex a to the vertex σ(a). If σ keeps each face of a complete flag with the exception of the one at the place i₀, then A fixes each point of a hyperplane through 0. Hand proof: the means b_i of the faces are a basis, A fixes b_i for i ≠ i₀, and the hyperplane is the set of the points whose coordinate at b_(i₀) is 0. -/
theorem hyper_lin (h0 : In0 Q) {Z : Fin d → Set V} (hZ : Flag Q d Z) (h : ∀ a, A (Q a) = Q (σ a)) (i₀ : Fin d) (hk : ∀ i, i ≠ i₀ → σ '' Z i = Z i) (g1 : A ≠ 1) : FixesHyperplane A := by
  classical
  have li := flag_ind h0 hZ
  have : Nonempty (Fin d) := ⟨i₀⟩
  let B := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have Bi : ∀ i, B i = bc Q (Z i) := fun i => by simp [B]
  let n : (Fin d → ℝ) →ₗ[ℝ] ℝ := B.coord i₀ ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have nx : ∀ x, ∑ k, n (Pi.single k 1) * x k = n x := fun x => by
    conv_rhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin d → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨g1, fun k => n (Pi.single k 1), fun e => ?_, fun x hx => ?_⟩
  · have h1 := nx (B i₀).ofLp
    have h2 : n (B i₀).ofLp = 1 := by show B.coord i₀ (B i₀) = 1; simp
    have h3 : ∀ k, n (Pi.single k 1) = 0 := fun k => congrFun e k
    rw [h2] at h1
    simp only [h3, zero_mul, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  · rw [nx] at hx
    have hx : B.repr (pE x) i₀ = 0 := hx
    have h1 : lE A (pE x) = pE x := by
      conv_lhs => rw [← B.sum_repr (pE x), map_sum]
      conv_rhs => rw [← B.sum_repr (pE x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      by_cases hi : i = i₀
      · rw [hi, hx, zero_smul, zero_smul]
      · rw [Bi, lE_mean h (hk i hi)]
    exact (WithLp.toLp_injective 2) h1

end

end NamelessShapes.Fields
