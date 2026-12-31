/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Frames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`Ok C`: a 5 x 5 matrix with det /= 0 that fixes the last unit vector. `Nl C`: a map S -> Ok that is homotopic, inside Ok, to a constant diagonal matrix. `Rel U U'`: U' = U C with Nl C. `Rel.trans`, `slide` (a homotopy of frames with a fixed last column), `move` (a homotopy of two frames with the same last column).

A frame map that is null-homotopic in GL_4 is null-homotopic in so(3).
SO(3) is a retract of GL_4: read the rows 0..3 as quaternions, the real part in row 2. For three independent quaternions u, v, w the vectors a = Im(u* v), b = Im(u* w) are independent: if a x b = 0, then z = a_k w - b_k v has Im(u* z) = 0, so |u|^2 z = <u, z> u, so a_k = b_k = 0 for each k, so v is a multiple of u. `gs a b` is the matrix with the columns a/|a|, n x a/|a|, n = (a x b)/|a x b|; it is in SO(3). For u = 1, v = (0, D M e_0), w = (0, D M e_1), D = diag(1,1,a), a^2 = 1, it is D M D. So the homotopy goes to D gs(..) D = M at the start. At the end the matrix is diagonal, and `gs` of it is diagonal, so D gs D = gs is constant.

Notes on the statements. Nullhomotopic is that of Mathlib (one constant on all of S). No cited theorem.

=== STATEMENTS
* so3_cof : a rotation is its own matrix of cofactors
-/

/-! # Two polygons joint: null homotopy

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval

namespace PT4.Jo

open PT4.Jc (SO3)

abbrev M5 : Type := Matrix (Fin 5) (Fin 5) ℝ

structure Ok (C : M5) : Prop where
  d : C.det ≠ 0
  c : ∀ i, C i 4 = (1 : M5) i 4

theorem ok_div {U U' : M5} (h : U.det ≠ 0) (h' : U'.det ≠ 0) (e : ∀ i, U' i 4 = U i 4) : Ok (U⁻¹ * U') := by
  have hu : IsUnit U.det := isUnit_iff_ne_zero.2 h
  refine ⟨?_, fun i => ?_⟩
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']; exact mul_ne_zero (inv_ne_zero h) h'
  · rw [← nonsing_inv_mul U hu, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [e]

theorem Ok.mul {A B : M5} (hA : Ok A) (hB : Ok B) : Ok (A * B) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero hA.d hB.d, fun i => ?_⟩
  have : (A * B) i 4 = (A * 1) i 4 := by rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hB.c]
  rw [this, mul_one, hA.c]

theorem ok_one : Ok 1 := ⟨by rw [det_one]; exact one_ne_zero, fun _ => rfl⟩

theorem Ok.inv {A : M5} (hA : Ok A) : Ok A⁻¹ := by
  have := ok_div hA.d ok_one.d fun i => (hA.c i).symm
  rwa [mul_one] at this

variable {S : Type} [TopologicalSpace S]

/-! ## 2. The retraction to SO(3) -/
/-- the matrix with the columns a, n x a, n -/
def fr3 (a n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a 0, n 1 * a 2 - n 2 * a 1, n 0; a 1, n 2 * a 0 - n 0 * a 2, n 1; a 2, n 0 * a 1 - n 1 * a 0, n 2]

theorem fr3_mem {a n : Fin 3 → ℝ} (h1 : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1) (h2 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1) (h3 : a 0 * n 0 + a 1 * n 1 + a 2 * n 2 = 0) : fr3 a n ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [fr3, transpose_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val, one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne, one_ne_zero, zero_ne_one]
    · linear_combination h1
    · ring
    · linear_combination h3
    · ring
    · linear_combination (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * h1 + h2 - (a 0 * n 0 + a 1 * n 1 + a 2 * n 2) * h3
    · ring
    · linear_combination h3
    · ring
    · linear_combination h2
  · rw [det_fin_three]
    simp only [fr3, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val]
    linear_combination (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) * h1 + h2 - (a 0 * n 0 + a 1 * n 1 + a 2 * n 2) * h3

def nq (a : Fin 3 → ℝ) : ℝ := a 0 * a 0 + a 1 * a 1 + a 2 * a 2

def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

noncomputable def nm (a : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (Real.sqrt (nq a))⁻¹ * a i

theorem nq_pos {a : Fin 3 → ℝ} (h : a ≠ 0) : 0 < nq a := by
  have : nq a = a ⬝ᵥ a := by simp [nq, dotProduct, Fin.sum_univ_three]
  rw [this]; exact PT4.Jl.self_pos h

theorem nm_one {a : Fin 3 → ℝ} (h : a ≠ 0) : nm a 0 * nm a 0 + nm a 1 * nm a 1 + nm a 2 * nm a 2 = 1 := by
  have p := nq_pos h
  have q := Real.sqrt_pos.2 p
  have r := Real.mul_self_sqrt p.le
  simp only [nm]
  have e : (Real.sqrt (nq a))⁻¹ * Real.sqrt (nq a) = 1 := inv_mul_cancel₀ q.ne'
  have u : nq a = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := rfl
  calc _ = (Real.sqrt (nq a))⁻¹ * (Real.sqrt (nq a))⁻¹ * nq a := by rw [u]; ring
    _ = ((Real.sqrt (nq a))⁻¹ * Real.sqrt (nq a)) * ((Real.sqrt (nq a))⁻¹ * Real.sqrt (nq a)) := by rw [← r]; simp only [Real.sqrt_mul_self q.le]; ring
    _ = 1 := by rw [e, one_mul]

noncomputable def gs (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fr3 (nm a) (nm (cr a b))

theorem cr_ne {a b : Fin 3 → ℝ} (h : cr a b ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun i => by fin_cases i <;> simp [cr])

theorem gs_mem {a b : Fin 3 → ℝ} (h : cr a b ≠ 0) : gs a b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine fr3_mem (nm_one (cr_ne h)) (nm_one h) ?_
  simp only [nm, cr, cons_val_zero, cons_val_one, cons_val]; ring

/-- Im(u* v) -/
def qn (u v : Fin 4 → ℝ) : Fin 3 → ℝ := ![u 0 * v 1 - u 1 * v 0 - u 2 * v 3 + u 3 * v 2, u 0 * v 2 - u 2 * v 0 - u 3 * v 1 + u 1 * v 3, u 0 * v 3 - u 3 * v 0 - u 1 * v 2 + u 2 * v 1]

theorem qn_zero {u z : Fin 4 → ℝ} (h : qn u z = 0) (i) : (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3) * z i = (u 0 * z 0 + u 1 * z 1 + u 2 * z 2 + u 3 * z 3) * u i := by
  have h0 : u 0 * z 1 - u 1 * z 0 - u 2 * z 3 + u 3 * z 2 = 0 := congrFun h 0
  have h1 : u 0 * z 2 - u 2 * z 0 - u 3 * z 1 + u 1 * z 3 = 0 := congrFun h 1
  have h2 : u 0 * z 3 - u 3 * z 0 - u 1 * z 2 + u 2 * z 1 = 0 := congrFun h 2
  fin_cases i
  · show _ * z 0 = _ * u 0; linear_combination -u 1 * h0 - u 2 * h1 - u 3 * h2
  · show _ * z 1 = _ * u 1; linear_combination u 0 * h0 - u 3 * h1 + u 2 * h2
  · show _ * z 2 = _ * u 2; linear_combination u 3 * h0 + u 0 * h1 - u 1 * h2
  · show _ * z 3 = _ * u 3; linear_combination -u 2 * h0 + u 1 * h1 + u 0 * h2

theorem cont_vec3 {X : Type} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) : Continuous fun x => ![f x, g x, h x] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [hf, hg, hh]

/-- a rotation is its own matrix of cofactors -/
theorem so3_cof (M : SO3) : M.1ᵀ = M.1.adjugate := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 M.2
  have h1 : M.1ᵀ * M.1 = 1 := by exact (Matrix.mem_orthogonalGroup_iff' _ _).1 h.1
  calc M.1ᵀ = M.1ᵀ * (M.1 * M.1.adjugate) := by rw [mul_adjugate, h.2, one_smul, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, one_mul]

theorem nm_unit {a : Fin 3 → ℝ} (h : nq a = 1) : nm a = a := funext fun i => by simp [nm, h]

end PT4.Jo
