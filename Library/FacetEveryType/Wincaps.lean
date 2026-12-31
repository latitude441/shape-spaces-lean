/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Window

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE EXPLICIT WINDOW WITH VECTORS W THAT NEED NOT BE 0 AT THE MARKED POINT. W_g = (x^2-1) + (z^2-18) + g0 x + g1 (x^2-1) + g2 z + g3 with four small numbers. `exp_win4`: rows, columns, caps and pins with these vectors are a window (`Win`) if each W is >= 0 at the pins with constant zeros, each W is 0 at four pins in general position, and condition (6) (`lat`) holds.

The rim cells of all caps are in rows |z| >= 5, where W > 0 also with g3 >= -1/100.

Notes on the statements. For all K, gap, a, b in the ranges of `Ex`. No cited theorem, no table.

=== STATEMENTS
* Wc4, Wv4 : Take the explicit window (rows, columns, caps and pins), and vectors W_g = (x^2-1) + (z^2-18) + g0 x + g1 (x^2-1) + g2 z + g3 with four small numbers g. It is a window in the sense if each W is non-negative at the pins with constant zeros, each W is 0 at four pins in general position, and the windows for all parameters have the same zero sets of non-negative forms.
-/

/-! # Facet every type: wincaps

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Pb

export PT4.Red (T)

end PT4.Pb

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_pt sv_reg sv_cl T_A T_B T_C pg_pt)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Fb

noncomputable def Wc4 (g : Fin 4 → ℝ) : Ell :=
  { la := 1 + g 1, mu := 1, c := -(g 0) / (2 * (1 + g 1)), d := -(g 2) / 2, rho := (1 + g 1) * (-(g 0) / (2 * (1 + g 1))) ^ 2 + (-(g 2) / 2) ^ 2 + 19 + g 1 - g 3 }

/-- the vector of W, without a quotient -/
def Wv4 (g : Fin 4 → ℝ) : E5 := ![-19 - g 1 + g 3, g 0, 1 + g 1, g 2, 1]

theorem Wv4_eq {g : Fin 4 → ℝ} (h : 1 + g 1 ≠ 0) : (Wc4 g).vec = Wv4 g := by
  ext i
  fin_cases i <;> simp [Ell.vec, Wc4, Wv4] <;> field_simp <;> ring

theorem Wv4_T (g : Fin 4 → ℝ) (p q : ℝ × ℝ) : T p q (Wv4 g) = (p.2 - 1) + (q.2 - 18) + g 0 * p.1 + g 1 * (p.2 - 1) + g 2 * q.1 + g 3 := by
  simp only [T, Wv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem Wc4_T {g : Fin 4 → ℝ} (h : 1 + g 1 ≠ 0) (p q : ℝ × ℝ) : T p q (Wc4 g).vec = (p.2 - 1) + (q.2 - 18) + g 0 * p.1 + g 1 * (p.2 - 1) + g 2 * q.1 + g 3 := by
  rw [Wv4_eq h, Wv4_T]

theorem Wc4_F {g : Fin 4 → ℝ} (h : 1 + g 1 ≠ 0) (x z : ℝ) : (Wc4 g).F x z = (x ^ 2 - 1) + (z ^ 2 - 18) + g 0 * x + g 1 * (x ^ 2 - 1) + g 2 * z + g 3 := by
  rw [← T_vec, Wc4_T h]; rfl

section one

variable {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ}

theorem W_pos4 {g : Fin 4 → ℝ} (hg : ∀ i, |g i| ≤ 1 / 100) {x v : ℝ} (hx : |x| ≤ 5) (hv : |v| ≤ 8) (h : x ^ 2 = 25 ∨ 25 ≤ v ^ 2) : 0 < (Wc4 g).F x v := by
  have g1 := abs_le.1 (hg 1)
  rw [Wc4_F (by linarith [g1.1])]
  have a1 : |g 0 * x| ≤ 1 / 100 * 5 := by rw [abs_mul]; exact mul_le_mul (hg 0) hx (abs_nonneg _) (by norm_num)
  have a2 : |g 2 * v| ≤ 1 / 100 * 8 := by rw [abs_mul]; exact mul_le_mul (hg 2) hv (abs_nonneg _) (by norm_num)
  have a1 := abs_le.1 a1; have a2 := abs_le.1 a2; have g3 := abs_le.1 (hg 3)
  rcases h with h | h
  · rw [h]; nlinarith [sq_nonneg v, a1.1, a2.1, g1.1, g3.1]
  · nlinarith [mul_nonneg (by linarith [g1.1] : 0 ≤ 1 + g 1) (sq_nonneg x), a1.1, a2.1, g1.2, g3.1]

end one

theorem kw_four4 {g : Fin 4 → ℝ} (h1 : 1 + g 1 ≠ 0) (e : E5) {x z Z : Fin 4 → ℝ} (hW : ∀ i, T (pt (x i)) (z i, Z i) (Wc4 g).vec = 0) (he : ∀ i, T (pt (x i)) (z i, Z i) e = 0)
    (n01 : x 0 ≠ x 1) (n02 : x 0 ≠ x 2) (n12 : x 1 ≠ x 2) (z1 : z 1 = z 0) (z2 : z 2 = z 0) (z3 : z 3 ≠ z 0) : ∃ l : ℝ, e = l • (Wc4 g).vec := by
  refine ⟨e 4, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : E5, c = e - e 4 • (Wc4 g).vec := ⟨_, rfl⟩
  have c4 : c 4 = 0 := by rw [hc]; simp [Ell.vec, Wc4]
  have q : ∀ i, c 0 + x i * c 1 + x i ^ 2 * c 2 + z i * c 3 = 0 := fun i => by
    have : T (pt (x i)) (z i, Z i) c = 0 := by
      have a1 := hW i; have a2 := he i
      have : T (pt (x i)) (z i, Z i) c = T (pt (x i)) (z i, Z i) e - e 4 * T (pt (x i)) (z i, Z i) (Wc4 g).vec := by
        rw [hc]; simp only [T, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, a1, a2]; ring
    simp only [T, pt, c4] at this; linarith
  have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3
  rw [z1] at q1; rw [z2] at q2
  have d1 : c 1 + (x 0 + x 1) * c 2 = 0 := (mul_eq_zero.1 (by linear_combination q0 - q1 : (x 0 - x 1) * (c 1 + (x 0 + x 1) * c 2) = 0)).resolve_left (sub_ne_zero.2 n01)
  have d2 : c 1 + (x 0 + x 2) * c 2 = 0 := (mul_eq_zero.1 (by linear_combination q0 - q2 : (x 0 - x 2) * (c 1 + (x 0 + x 2) * c 2) = 0)).resolve_left (sub_ne_zero.2 n02)
  have c2 : c 2 = 0 := (mul_eq_zero.1 (by linear_combination d1 - d2 : (x 1 - x 2) * c 2 = 0)).resolve_left (sub_ne_zero.2 n12)
  have c1 : c 1 = 0 := by rw [c2] at d1; linarith
  rw [c1, c2] at q0 q3
  have c3 : c 3 = 0 := (mul_eq_zero.1 (by linear_combination q3 - q0 : (z 3 - z 0) * c 3 = 0)).resolve_left (sub_ne_zero.2 z3)
  have c0 : c 0 = 0 := by rw [c3] at q0; linarith
  have : c = 0 := by ext i; fin_cases i <;> assumption
  rw [this] at hc
  exact (sub_eq_zero.1 hc.symm)

end PT4.Pb
