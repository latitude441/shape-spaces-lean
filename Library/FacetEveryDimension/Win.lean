/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Cap
public import Library.FacetEveryDimension.Local

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE WINDOW AT A PIN AND AT A POINT WELL INSIDE: the table of the pins (`pin_tab`), all vectors of the core are > 0 at the point of a second facet (`inn_pos`), the list depends continuously on the heights (`wv_c`).
(1) The pin j has p = (u, u^2) with an integer column u, and q = (v, v^2 + D) with an integer row v, 0 < D < hh^2 - v^2. So the zeros on the sides are the two sides at the column u; all row sides are > 0; the levels are in (0,1); the own caps are 0; the caps of the other pins are > 0 because |u - u'| >= 3 (`ycap_far`); the linking caps are > 0 because M - u > 2.
(2) Well inside, X - x^2 > 1, Z - z^2 > 1, X, Z < W^2 <= hh^2: neighbouring columns differ by at most 1 because all integers are columns, so each side is > 1 - 1/4; the caps are > 0 by `ycap_far`.
(3) The columns are constants or square roots of heights.

Notes on the statements. For all heights in (0, Δ). No cited theorem.

=== STATEMENTS
* lnk_in : a linking cap is > 0 at a point that is not near its place
* tab_ne : Each pin has a zero on the core
-/

/-! # Facet every dimension: win

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp lnk slp_sum)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG sv_pt)

open PT4.Arith (pt side)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

theorem gw_inc : Inc1 (2 * A.hh + 1) (gw A) := fun a b ab _ => by unfold gw; have : (a : ℝ) < b := (by exact_mod_cast ab); linarith

theorem row_in {p : ℝ × ℝ} (h2 : p.2 < (A.hh : ℝ) ^ 2) (h1 : ∀ c < 2 * A.hh, 0 < p.2 - (gw A c + gw A (c + 1)) * p.1 + gw A c * gw A (c + 1)) {t : ℕ} (ht : t < 2 * A.hh + 1) : 0 < sv (2 * A.hh + 1) (gw A) t p := by
  by_cases h : t + 1 < 2 * A.hh + 1
  · rw [sv_reg h]; exact h1 t (by omega)
  · rw [sv_cl h, show t = 2 * A.hh by omega]
    have e1 : gw A (2 * A.hh) = A.hh := by unfold gw; push_cast; ring
    have e0 : gw A 0 = -A.hh := by unfold gw; simp
    rw [e0, e1]; nlinarith

theorem gw_s (c : ℕ) : gw A (c + 1) = gw A c + 1 := by unfold gw; push_cast; ring

/-- a linking cap is > 0 at a point that is not near its place -/
theorem lnk_in {m : ℝ} {l : Fin r} {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (hτ : 0 ≤ τ l) (h : 2 < m - p.1) : 0 < pnt p q τ (lnk m l) := by
  rw [pnt_apply]
  have : ∑ i, τ i * (lnk m l).2 i = 3 * τ l := by
    rw [Finset.sum_eq_single l]
    · simp [lnk]; ring
    · intro i _ h; simp [lnk, h]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [this]
  simp only [lnk, PT4.Red.T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg q.1]

theorem ne_first {n t' i : ℕ} : (t' = i ∨ t' = i + 1 ∨ (t' = 0 ∧ i + 1 = n)) → t' ≠ 0 → (i = t' ∨ i + 1 = t') := by omega

/-- each pin has a zero on the core -/
theorem tab_ne {q : J → C} (j : J) : ∃ k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C), ¬ IsG k ∧ Tab d q A j k := ⟨.l (.inl (.inl (j, ⟨0, by omega⟩))), fun h => h, rfl⟩

end

end PT4.Dm.W
