/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.PairsDefs
public import Library.FacetAllDim.Thm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Small tools on real algebraic numbers and matrices.

The real algebraic numbers form a field A; sums, products, determinants, adjugates and inverses of matrices over A have entries in A. Rational points are dense.

Notes on the statements. No cited theorem.

=== STATEMENTS
* RA : The real algebraic numbers are a subfield (`RA`); determinants, adjugates and inverses of matrices with algebraic entries have algebraic entries; rational points are dense.
* box : a neighbourhood of a list of vectors holds a box
-/

/-! # Facet every type: alg

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pa

/-- real algebraic numbers -/
noncomputable abbrev RA : IntermediateField ℚ ℝ := PT4.Dim.AA

theorem raI {x : ℝ} : x ∈ RA ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

theorem ra_rat (q : ℚ) : (q : ℝ) ∈ RA := raI.2 (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

theorem ra_dot {n : Type} [Fintype n] {u v : n → ℝ} (hu : ∀ i, u i ∈ RA) (hv : ∀ i, v i ∈ RA) : u ⬝ᵥ v ∈ RA := sum_mem fun i _ => mul_mem (hu i) (hv i)

section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem ra_det {A : Matrix n n ℝ} (h : ∀ i j, A i j ∈ RA) : A.det ∈ RA := by
  let A' : Matrix n n RA := fun i j => ⟨A i j, h i j⟩
  have e : A = (algebraMap RA ℝ).mapMatrix A' := rfl
  rw [e, ← RingHom.map_det]; exact (A'.det).2

theorem ra_adj {A : Matrix n n ℝ} (h : ∀ i j, A i j ∈ RA) (i j : n) : A.adjugate i j ∈ RA := by
  let A' : Matrix n n RA := fun i j => ⟨A i j, h i j⟩
  have e : A = (algebraMap RA ℝ).mapMatrix A' := rfl
  rw [e, ← RingHom.map_adjugate]; exact (A'.adjugate i j).2

/-- the inverse, as a formula -/
noncomputable def iv (A : Matrix n n ℝ) : Matrix n n ℝ := A.det⁻¹ • A.adjugate

theorem iv_mul {A : Matrix n n ℝ} (h : A.det ≠ 0) : iv A * A = 1 := by rw [iv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem mul_iv {A : Matrix n n ℝ} (h : A.det ≠ 0) : A * iv A = 1 := by rw [iv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem ra_iv {A : Matrix n n ℝ} (h : ∀ i j, A i j ∈ RA) (i j : n) : iv A i j ∈ RA := by
  rw [iv, Matrix.smul_apply, smul_eq_mul]; exact mul_mem (inv_mem (ra_det h)) (ra_adj h i j)

theorem iv_one : iv (1 : Matrix n n ℝ) = 1 := by simp [iv]

theorem iv_cont {X : Type} [TopologicalSpace X] {f : X → Matrix n n ℝ} (hf : Continuous f) {x : X} (h : (f x).det ≠ 0) : ContinuousAt (fun x => iv (f x)) x :=
  (hf.matrix_det.continuousAt.inv₀ h).smul hf.matrix_adjugate.continuousAt

/-- a matrix with an inverse as a linear bijection -/
noncomputable def eqm {A : Matrix n n ℝ} (h : A.det ≠ 0) : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' (iv A)) (by rw [← Matrix.toLin'_mul, mul_iv h, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, iv_mul h, Matrix.toLin'_one])

theorem eqm_apply {A : Matrix n n ℝ} (h : A.det ≠ 0) (y : n → ℝ) : eqm h y = A *ᵥ y := rfl

theorem eqm_symm {A : Matrix n n ℝ} (h : A.det ≠ 0) (y : n → ℝ) : (eqm h).symm y = iv A *ᵥ y := rfl

end

/-- a neighbourhood of a list of vectors holds a box -/
theorem box {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → κ → ℝ} {U : Set (ι → κ → ℝ)} (hU : U ∈ 𝓝 p) : ∃ ε : ℝ, 0 < ε ∧ ∀ p', (∀ i a, |p' i a - p i a| < ε) → p' ∈ U := by
  obtain ⟨ε, ε0, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε, ε0, fun p' hp => h ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff ε0]
  intro i; rw [dist_pi_lt_iff ε0]; intro a; rw [Real.dist_eq]; exact hp i a

theorem box1 {κ : Type} [Fintype κ] {p : κ → ℝ} {U : Set (κ → ℝ)} (hU : U ∈ 𝓝 p) : ∃ ε : ℝ, 0 < ε ∧ ∀ p', (∀ a, |p' a - p a| < ε) → p' ∈ U := by
  obtain ⟨ε, ε0, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε, ε0, fun p' hp => h ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff ε0]; intro a; rw [Real.dist_eq]; exact hp a

theorem box_nhds {ι κ : Type} [Finite ι] [Finite κ] (p : ι → κ → ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ p' in 𝓝 p, ∀ i a, |p' i a - p i a| < ε := by
  rw [eventually_all]; intro i; rw [eventually_all]; intro a
  have : Continuous fun p' : ι → κ → ℝ => |p' i a - p i a| := by fun_prop
  exact this.continuousAt.eventually_lt continuousAt_const (by simpa using ε0)

end PT4.Pa
