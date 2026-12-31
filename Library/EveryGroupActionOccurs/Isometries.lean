/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Main
public import Library.RestrictNoNames.Free
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem C, and the cyclic groups in the proof of Corollary 1.1. Written from the Lean proof.

ext1 is the map A -> diag(det A, A) from the linear isometries of R^n to those of R^(n+1). The determinant is 1 or -1, so the norm is kept. The determinant is multiplicative, so the map is a homomorphism. The other coordinates show A, so it is injective. The determinant of the value is (det A)^2 = 1. A reflection has the determinant -1. So no value is a reflection.
small_rep. The group G acts on itself by left products, and only 1 acts as the identity. Number the elements by some of 1, .., n and permute the coordinates of R^n.
cyc_rep. For n = 2 the residue a goes to the rotation by the angle 2 pi a / m, and different residues give different rotations. From n to n+1 compose with ext1.

=== STATEMENTS
* ext1_not : For each linear isometry A of R^n the linear isometry diag(det A, A) of R^(n+1) is not the orthogonal reflection in a hyperplane.
* ext1_inj : The homomorphism A -> diag(det A, A) from the linear isometries of R^n to those of R^(n+1) is injective.
* small_rep : A finite group with at most n elements has an injective homomorphism into the group of the linear isometries of R^n.
* cyc_rep : The cyclic group of order m >= 1 has an injective homomorphism into the group of the linear isometries of R^n, for each n >= 2.
-/

/-! # Every group action occurs: isometries

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G

namespace PT4.Cor

open PT4.Syd (Ed)

section

variable {n : ℕ}

/-- the determinant of a linear isometry -/
noncomputable def dt : (Ed n ≃ₗᵢ[ℝ] Ed n) →* ℝ where
  toFun A := LinearMap.det (A.toLinearEquiv : Ed n →ₗ[ℝ] Ed n)
  map_one' := LinearMap.det_id
  map_mul' A B := LinearMap.det_comp (A.toLinearEquiv : Ed n →ₗ[ℝ] Ed n) (B.toLinearEquiv : Ed n →ₗ[ℝ] Ed n)

theorem dt_abs (A : Ed n ≃ₗᵢ[ℝ] Ed n) : |dt A| = 1 := by
  have h := A.toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_eq_abs_det] at h
  exact h

theorem dt_sq (A : Ed n ≃ₗᵢ[ℝ] Ed n) : dt A * dt A = 1 := by
  rw [← abs_mul_abs_self, dt_abs, one_mul]

/-- the first coordinate and the others -/
def co (n : ℕ) : Ed (n + 1) ≃ₗ[ℝ] ℝ × Ed n where
  toFun x := (x 0, WithLp.toLp 2 fun i => x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1 fun i => p.2 i)
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  right_inv p := by
    refine Prod.ext (by simp) ?_
    ext i; simp

theorem co_norm (x : Ed (n + 1)) : ‖x‖ ^ 2 = (co n x).1 ^ 2 + ‖(co n x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- diag(A, det A) in the coordinates (first one, others) -/
noncomputable def bk (A : Ed n ≃ₗᵢ[ℝ] Ed n) : (ℝ × Ed n) ≃ₗ[ℝ] (ℝ × Ed n) where
  toFun p := (dt A * p.1, A p.2)
  invFun p := (dt A * p.1, A.symm p.2)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_left_comm]
  left_inv p := by simp [← mul_assoc, dt_sq]
  right_inv p := by simp [← mul_assoc, dt_sq]

/-- A goes to diag(det A, A), a linear isometry of R^(n+1) -/
noncomputable def ext1 (n : ℕ) : (Ed n ≃ₗᵢ[ℝ] Ed n) →* (Ed (n + 1) ≃ₗᵢ[ℝ] Ed (n + 1)) where
  toFun A :=
    { toLinearEquiv := ((co n).trans (bk A)).trans (co n).symm
      norm_map' := fun x => by
        have h : ‖(((co n).trans (bk A)).trans (co n).symm) x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [co_norm, co_norm x]
          simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          show (dt A * _) ^ 2 + ‖A _‖ ^ 2 = _
          rw [mul_pow, pow_two (dt A), dt_sq, one_mul, A.norm_map]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h }
  map_one' := by
    ext1 x
    show (co n).symm (bk 1 (co n x)) = x
    rw [LinearEquiv.symm_apply_eq]
    show (dt (1 : Ed n ≃ₗᵢ[ℝ] Ed n) * _, _) = _
    rw [map_one, one_mul]; rfl
  map_mul' A B := by
    ext1 x
    show (co n).symm (bk (A * B) (co n x)) = (co n).symm (bk A (co n ((co n).symm (bk B (co n x)))))
    rw [LinearEquiv.apply_symm_apply]
    congr 1
    show (dt (A * B) * _, _) = (dt A * (dt B * _), _)
    rw [map_mul, mul_assoc]; rfl

theorem ext1_apply (A : Ed n ≃ₗᵢ[ℝ] Ed n) (x : Ed (n + 1)) : co n (ext1 n A x) = (dt A * (co n x).1, A (co n x).2) := by
  show co n ((co n).symm (bk A (co n x))) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem ext1_inj (n : ℕ) : Function.Injective (ext1 n) := fun A B h => by
  ext1 x
  have h1 := ext1_apply A ((co n).symm (0, x))
  have h2 := ext1_apply B ((co n).symm (0, x))
  rw [h, h2] at h1
  simpa using (congrArg Prod.snd h1).symm

/-- the determinant of diag(det A, A) is 1 -/
theorem ext1_dt (A : Ed n ≃ₗᵢ[ℝ] Ed n) : dt (ext1 n A) = 1 := by
  have h : (((ext1 n A).toLinearEquiv : Ed (n + 1) →ₗ[ℝ] Ed (n + 1))) =
      ((co n).symm : (ℝ × Ed n) →ₗ[ℝ] Ed (n + 1)) ∘ₗ (LinearMap.prodMap (LinearMap.mulLeft ℝ (dt A)) (A.toLinearEquiv : Ed n →ₗ[ℝ] Ed n)) ∘ₗ ((co n).symm.symm : Ed (n + 1) →ₗ[ℝ] (ℝ × Ed n)) := rfl
  show LinearMap.det ((ext1 n A).toLinearEquiv : Ed (n + 1) →ₗ[ℝ] Ed (n + 1)) = 1
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_mulLeft]
  exact dt_sq A

/-- a reflection has the determinant -1 -/
theorem mirror_dt {r : Ed n ≃ₗᵢ[ℝ] Ed n} (h : PT4.Syd.IsMirror r) : dt r = -1 := by
  obtain ⟨v, hv, rfl⟩ := h
  have h1 := Submodule.det_reflection (K := (Submodule.span ℝ {v})ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1

/-- diag(det A, A) is not a reflection -/
theorem ext1_not (A : Ed n ≃ₗᵢ[ℝ] Ed n) : ¬ PT4.Syd.IsMirror (ext1 n A) := fun h => by
  have h1 := mirror_dt h
  rw [ext1_dt] at h1
  norm_num at h1

end

/-! ## 2. Two families of homomorphisms -/
/-- permutations of the coordinates -/
noncomputable def pm (n : ℕ) : Equiv.Perm (Fin n) →* (Ed n ≃ₗᵢ[ℝ] Ed n) where
  toFun σ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  map_one' := by ext x i; rfl
  map_mul' σ τ := by ext x i; rfl

theorem pm_inj (n : ℕ) : Function.Injective (pm n) := fun σ τ h => by
  refine Equiv.ext fun i => ?_
  have h1 : pm n σ (EuclideanSpace.single i 1) = pm n τ (EuclideanSpace.single i 1) := by rw [h]
  have h2 : ∀ ρ : Equiv.Perm (Fin n), pm n ρ (EuclideanSpace.single i 1) = EuclideanSpace.single (ρ i) (1 : ℝ) := fun ρ => LinearIsometryEquiv.piLpCongrLeft_single ρ i 1
  rw [h2, h2] at h1
  by_contra hne
  have h3 := congrArg (fun x : Ed n => x (σ i)) h1
  simp [hne] at h3

/-- a finite group of order at most n is a group of linear isometries of R^n -/
theorem small_rep {n : ℕ} (G : Type) [Group G] [Finite G] (h : Nat.card G ≤ n) : ∃ r : G →* (Ed n ≃ₗᵢ[ℝ] Ed n), Function.Injective r := by
  have := Fintype.ofFinite G
  obtain ⟨e⟩ : Nonempty (G ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact h)
  exact ⟨(pm n).comp ((Equiv.Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G)), (pm_inj n).comp ((Equiv.Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective)⟩

/-- the finite cyclic groups are groups of linear isometries of R^n, n >= 2 -/
theorem cyc_rep (m : ℕ) [NeZero m] (n : ℕ) (hn : 2 ≤ n) : ∃ r : Multiplicative (ZMod m) →* (Ed n ≃ₗᵢ[ℝ] Ed n), Function.Injective r := by
  induction n, hn using Nat.le_induction with
  | base =>
    let e : ℂ ≃ₗᵢ[ℝ] Ed 2 := Complex.orthonormalBasisOneI.repr
    let c : Multiplicative (ZMod m) →* Circle := AddChar.toMonoidHom ZMod.toCircle
    have hc : Function.Injective c := ZMod.injective_toCircle
    let f : (ℂ ≃ₗᵢ[ℝ] ℂ) →* (Ed 2 ≃ₗᵢ[ℝ] Ed 2) :=
      { toFun := fun A => (e.symm.trans A).trans e
        map_one' := by
          ext1 x
          show e (e.symm x) = x
          exact e.apply_symm_apply x
        map_mul' := fun A B => by
          ext1 x
          show e (A (B (e.symm x))) = e (A (e.symm (e (B (e.symm x)))))
          rw [e.symm_apply_apply] }
    have hf : Function.Injective f := fun A B h => by
      ext1 x
      have h1 : f A (e x) = f B (e x) := by rw [h]
      have h2 : ∀ C : ℂ ≃ₗᵢ[ℝ] ℂ, f C (e x) = e (C x) := fun C => by
        show e (C (e.symm (e x))) = _
        rw [e.symm_apply_apply]
      rw [h2, h2] at h1
      exact e.injective h1
    exact ⟨f.comp (rotation.comp c), hf.comp (rotation_injective.comp hc)⟩
  | succ n _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨(ext1 n).comp r, (ext1_inj n).comp hr⟩

end PT4.Cor
