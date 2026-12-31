/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyNameless.Same
public import Library.RestrictNoNames.Sym

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A LINEAR MAP THAT PERMUTES THE VERTEX RAYS OF ONE POLYTOPE THAT CONTAINS A WIDE HOST IS A FACTOR TIMES THE IDENTITY; and a vertex of such a polytope is not in the plane of the column sides.

Notes on the statements. No polytope is needed. No cited theorem, no table.

=== STATEMENTS
* pos_in : A linear map that permutes the vertex rays of ONE such list is a positive factor times the identity, if the forms of the used cells are >= 0 on all vectors. Let f_0 < .. < f_(n-1), n >= 3. A linear form on the quadratic polynomials that is > 0 on all sides (x - f_t)(x - f_(t+1)) and on the closing side is > 0 at each quadratic polynomial that is > 0 at all f_t (`pos_in`). So a vertex of the list that is > 0 at one cell of each column is not in the plane of the column sides.
-/

/-! # Facet family nameless: sym

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls PT4.Ng

open PT4.Cls (VV gv)

namespace PT4.Fw

/-- a quadratic polynomial that is > 0 at all corners is > 0 at each form that is > 0 on all sides -/
theorem pos_in {n : ℕ} {f : ℕ → ℝ} (hn : 3 ≤ n) (mono : ∀ i j, i < j → j < n → f i < f j) (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ t < n, 0 < φ (side n f t))
    {q : Fin 3 → ℝ} (hq : ∀ t < n, 0 < q 0 + q 1 * f t + q 2 * f t ^ 2) : 0 < φ q := by
  obtain ⟨a0, a1, a2, ha⟩ : ∃ a0 a1 a2 : ℝ, ∀ w, φ w = w 0 * a0 + w 1 * a1 + w 2 * a2 := by
    refine ⟨φ (Pi.single 0 1), φ (Pi.single 1 1), φ (Pi.single 2 1), fun w => ?_⟩
    have e : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
  have S : ∀ t, t + 1 < n → 0 < f t * f (t + 1) * a0 - (f t + f (t + 1)) * a1 + a2 := fun t ht => by
    have := hφ t (by omega)
    rw [ha] at this
    simp only [side, ht, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have Cl : 0 < -(f (m + 2) * f 0) * a0 + (f (m + 2) + f 0) * a1 - a2 := by
    have := hφ (m + 2) (by omega)
    rw [ha] at this
    simp only [side, show ¬ (m + 2 + 1 < m + 3) by omega, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have o1 := mono 0 1 (by omega) (by omega)
  have o2 := mono 1 (m + 2) (by omega) (by omega)
  have o3 := mono 0 (m + 1) (by omega) (by omega)
  have o4 := mono (m + 1) (m + 2) (by omega) (by omega)
  have L0 : 0 < a1 - f 0 * a0 := by
    have := S 0 (by omega)
    refine pos_of_mul_pos_right (a := f (m + 2) - f 1) ?_ (by linarith)
    have e : (f (m + 2) - f 1) * (a1 - f 0 * a0) = (f 0 * f (0 + 1) * a0 - (f 0 + f (0 + 1)) * a1 + a2) + (-(f (m + 2) * f 0) * a0 + (f (m + 2) + f 0) * a1 - a2) := by rw [zero_add]; ring
    rw [e]; linarith
  have R0 : 0 < f (m + 2) * a0 - a1 := by
    have := S (m + 1) (by omega)
    refine pos_of_mul_pos_right (a := f (m + 1) - f 0) ?_ (by linarith)
    have e : (f (m + 1) - f 0) * (f (m + 2) * a0 - a1) = (f (m + 1) * f (m + 1 + 1) * a0 - (f (m + 1) + f (m + 1 + 1)) * a1 + a2) + (-(f (m + 2) * f 0) * a0 + (f (m + 2) + f 0) * a1 - a2) := by rw [show m + 1 + 1 = m + 2 by omega]; ring
    rw [e]; linarith
  have A0 : 0 < a0 := by
    refine pos_of_mul_pos_right (a := f (m + 2) - f 0) ?_ (by linarith)
    have e : (f (m + 2) - f 0) * a0 = (a1 - f 0 * a0) + (f (m + 2) * a0 - a1) := by ring
    rw [e]; linarith
  have q0 := hq 0 (by omega)
  have qe := hq (m + 2) (by omega)
  rw [ha]
  rcases le_or_gt (q 2) 0 with k | k
  · refine pos_of_mul_pos_right (a := f (m + 2) - f 0) ?_ (by linarith)
    have e : (f (m + 2) - f 0) * (q 0 * a0 + q 1 * a1 + q 2 * a2) = (f (m + 2) - f 0) * (-q 2) * (-(f (m + 2) * f 0) * a0 + (f (m + 2) + f 0) * a1 - a2)
        + (q 0 + q 1 * f (m + 2) + q 2 * f (m + 2) ^ 2) * (a1 - f 0 * a0) + (q 0 + q 1 * f 0 + q 2 * f 0 ^ 2) * (f (m + 2) * a0 - a1) := by ring
    rw [e]
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ f (m + 2) - f 0) (by linarith : 0 ≤ -q 2)) Cl.le
    have := mul_pos qe L0; have := mul_pos q0 R0
    linarith
  by_cases s0 : 0 ≤ q 1 + q 2 * (f 0 + f 1)
  · have e : q 0 * a0 + q 1 * a1 + q 2 * a2 = q 2 * (f 0 * f (0 + 1) * a0 - (f 0 + f (0 + 1)) * a1 + a2) + (q 0 + q 1 * f 0 + q 2 * f 0 ^ 2) * a0 + (q 1 + q 2 * (f 0 + f 1)) * (a1 - f 0 * a0) := by rw [zero_add]; ring
    rw [e]
    have := mul_pos k (S 0 (by omega)); have := mul_pos q0 A0; have := mul_nonneg s0 L0.le
    linarith
  push Not at s0
  by_cases ex : ∃ t, t + 1 < m + 3 ∧ 0 ≤ q 1 + q 2 * (f t + f (t + 1))
  · classical
    obtain ⟨h1, h2⟩ := Nat.find_spec ex
    have mn := fun i hi => Nat.find_min ex (m := i) hi
    obtain ⟨t, ht⟩ : ∃ t, t = Nat.find ex := ⟨_, rfl⟩
    rw [← ht] at h1 h2 mn
    rcases t with _ | t
    · rw [zero_add] at h2; linarith
    have h3 : q 1 + q 2 * (f t + f (t + 1)) < 0 := by
      by_contra c; exact mn t (by omega) ⟨by omega, not_lt.1 c⟩
    have m1 := mono t (t + 1) (by omega) (by omega)
    have m2 := mono (t + 1) (t + 1 + 1) (by omega) h1
    refine pos_of_mul_pos_right (a := f (t + 1 + 1) - f t) ?_ (by linarith)
    have e : (f (t + 1 + 1) - f t) * (q 0 * a0 + q 1 * a1 + q 2 * a2) = (q 1 + q 2 * (f (t + 1) + f (t + 1 + 1))) * (f t * f (t + 1) * a0 - (f t + f (t + 1)) * a1 + a2)
        + (-(q 1 + q 2 * (f t + f (t + 1)))) * (f (t + 1) * f (t + 1 + 1) * a0 - (f (t + 1) + f (t + 1 + 1)) * a1 + a2) + (f (t + 1 + 1) - f t) * ((q 0 + q 1 * f (t + 1) + q 2 * f (t + 1) ^ 2) * a0) := by ring
    rw [e]
    have := mul_nonneg h2 (S t (by omega)).le
    have := mul_pos (neg_pos.2 h3) (S (t + 1) h1)
    have := mul_pos (by linarith : 0 < f (t + 1 + 1) - f t) (mul_pos (hq (t + 1) (by omega)) A0)
    linarith
  · push Not at ex
    have h1 := ex (m + 1) (by omega)
    have e : q 0 * a0 + q 1 * a1 + q 2 * a2 = q 2 * (f (m + 1) * f (m + 1 + 1) * a0 - (f (m + 1) + f (m + 1 + 1)) * a1 + a2) + (q 0 + q 1 * f (m + 2) + q 2 * f (m + 2) ^ 2) * a0
        + (-(q 1 + q 2 * (f (m + 1) + f (m + 1 + 1)))) * (f (m + 2) * a0 - a1) := by rw [show m + 1 + 1 = m + 2 by omega]; ring
    rw [e]
    have := mul_pos k (S (m + 1) (by omega)); have := mul_pos qe A0; have := mul_pos (neg_pos.2 h1) R0
    linarith

end PT4.Fw
