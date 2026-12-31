/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Face.System

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A HOST WITH A WINDOW. Finitely many given caps D_i, each known from finitely many valid zero cells (t,m) with t algebraic and m an integer, are, after a translation by integers (b,k), caps of a rigid system SysW whose other caps are positive around the window.
Let R be so large that each D_i is > 0 at (t,w) if |t| >= R or |w| >= R, and that R is larger than all numbers |t|, |m| of the given cells. Let Q >= R + 2, q and apply `columns` to the algebraic numbers t + Q > 1: there is an arithmetic system in rows <= M0 with an integer column b0 that has all columns b0 + Q + t. Put b = b0 + Q. Put the caps D_i with the centre column b and the centre row k = M0 + R + q + 1. In the rows <= M0 all D_i are > 0, and in the rows >= M0 all old caps are > 0. So the zero cells of the old caps stay valid, and (I3), (I4) stay true for them; (I4) needs only them. The cells (b+t, k+m) are valid: there the old caps are > 0 and no D_j is < 0. They determine D_i up to a factor, by hypothesis; so (I3) holds for D_i. No two caps are proportional: two old caps because of the holes; D_i, D_j by hypothesis; an old cap and D_i because D_i has a zero cell in a row > M0, and there the old cap is > 0.

Notes on the statements. All bounds can be made as large as one likes (the number q). The hypothesis `hker` asks for the determination of D_i by its own cells; `hS` asks that no D_j is negative there. No cited theorem, no table.

=== STATEMENTS
* ell_bound : a cap is positive outside a bounded disc
-/

/-! # Facet 3: window

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Lock

open PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off

/-- the cap w, moved by (b,k) -/
def shift (w : Ell) (b k : ℝ) : Ell := ⟨w.la, w.mu, w.rho, w.c + b, w.d + k⟩

theorem shift_F (w : Ell) (b k x z : ℝ) : (shift w b k).F x z = w.F (x - b) (z - k) := by
  simp only [shift, Ell.F]; ring

/-- a cap is positive outside a bounded disc -/
theorem ell_bound (w : Ell) (h1 : 0 < w.la) (h2 : 0 < w.mu) : ∃ r : ℝ, ∀ x z : ℝ, r ≤ |x| ∨ r ≤ |z| → 0 < w.F x z := by
  have key : ∀ (l u v ρ : ℝ), 0 < l → |u| + (|ρ| / l + 1) ≤ |v| → |ρ| < l * (v - u) ^ 2 := by
    intro l u v ρ hl h
    have a0 : 0 ≤ |ρ| / l := div_nonneg (abs_nonneg _) hl.le
    have a1 : |ρ| / l + 1 ≤ |v - u| := by
      have := abs_sub_abs_le_abs_sub v u
      linarith
    have a2 : |ρ| / l + 1 ≤ (v - u) ^ 2 := by
      rw [← sq_abs]; nlinarith
    have a3 : l * (|ρ| / l) = |ρ| := by field_simp
    nlinarith
  refine ⟨max (|w.c| + (|w.rho| / w.la + 1)) (|w.d| + (|w.rho| / w.mu + 1)), fun x z h => ?_⟩
  have r1 := le_abs_self w.rho
  simp only [Ell.F]
  rcases h with h | h
  · have := key w.la w.c x w.rho h1 ((le_max_left _ _).trans h)
    have := mul_nonneg h2.le (sq_nonneg (z - w.d))
    linarith
  · have := key w.mu w.d z w.rho h2 ((le_max_right _ _).trans h)
    have := mul_nonneg h1.le (sq_nonneg (x - w.c))
    linarith

end PT4.Lock
