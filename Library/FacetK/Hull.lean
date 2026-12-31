/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetK.Conf
public import Library.Classes.Lattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE FURTHER CAPS W OF A BOX. A box is a list of columns and a list of rows with finitely many caps D whose holes are inside. K = the valid cells of the box and finitely many points (P_j,Q_j), each known from the caps D that are 0 there.
K is the vertex set of a 4-polytope: (x-a)^2 + (z-b)^2 is 0 only at the cell (a,b), the sum of the caps that are 0 at (P_j,Q_j) only there. Let H_F be its facet forms. W = the H_F that are < 0 at some cell of the box and are no multiple of a cap D. Such a form is a cap: in the row of that cell it is >= 0 at both ends, so the coefficient of x^2 is > 0; the same for z^2.
(g) If (p,q) is in the box polygon product, and all W and D are >= 0 at (p,q), then all H_F are >= 0 at (p,q): the other H_F are >= 0 at all cells of the box. So (p,q) is a nonnegative combination of K.
(h) A cap w0 that is >= 0 on K and is known from its zeros in K is a nonnegative combination of the H_F; one of them has the zeros of w0, so it is a multiple of w0.

Notes on the statements. The number of caps W is not computed. No cited theorem, no table.

=== STATEMENTS
* pg_conv : a function that is affine in p and >= 0 at the vertices is >= 0 on the polygon
-/

/-! # Facet k: hull

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Red PT4.Arith PT4.Cls

namespace PT4.Fk

open PT4.Fv hiding pt

open PT4.Sm2

open PT4Fin (hom)

/-- a function that is affine in p and >= 0 at the vertices is >= 0 on the polygon -/
theorem pg_conv {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PG n f p) (a0 a1 a2 : ℝ) (ha : ∀ t < n, 0 ≤ a0 + a1 * f t + a2 * f t ^ 2) : 0 ≤ a0 + a1 * p.1 + a2 * p.2 := by
  obtain ⟨t, a, ht, a00, a01, e1, e2⟩ := pg_chord hf hn h
  have x0 := ha t (by omega)
  have x1 := ha (t + 1) ht
  rcases le_total 0 a2 with s | s
  · have h1 := mul_le_mul_of_nonneg_left e2 s
    have h2 := mul_nonneg (sub_nonneg.2 a01) x0
    have h3 := mul_nonneg a00 x1
    rw [e1]; nlinarith
  · have cl := h (n - 1) (by omega)
    rw [sv_cl (by omega)] at cl
    have b := pg_box hf hn h
    have d : 0 < f (n - 1) - f 0 := sub_pos.2 (hf 0 (n - 1) (by omega) (by omega))
    have y0 := ha 0 (by omega)
    have y1 := ha (n - 1) (by omega)
    have h1 := mul_nonneg (neg_nonneg.2 s) cl
    have h2 := mul_nonneg (sub_nonneg.2 b.2) y0
    have h3 := mul_nonneg (sub_nonneg.2 b.1) y1
    have key : (f (n - 1) - f 0) * (a0 + a1 * p.1 + a2 * p.2) = (f (n - 1) - f 0) * (-a2 * (-p.2 + (f (n - 1) + f 0) * p.1 - f (n - 1) * f 0)) +
        (f (n - 1) - p.1) * (a0 + a1 * f 0 + a2 * f 0 ^ 2) + (p.1 - f 0) * (a0 + a1 * f (n - 1) + a2 * f (n - 1) ^ 2) := by ring
    have : 0 ≤ (f (n - 1) - f 0) * (a0 + a1 * p.1 + a2 * p.2) := by rw [key]; have := mul_nonneg d.le h1; linarith
    exact nonneg_of_mul_nonneg_right this d

end PT4.Fk
