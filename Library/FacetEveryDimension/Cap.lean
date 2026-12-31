/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.WinDefs
public import Library.FacetEveryDimension.Whole

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE EXPLICIT CAPS AND COLUMNS: values, signs, rim cells.
Put xi = ka (x - u), zeta = z - v, C = i + 1. On the region X >= x^2, Z >= z^2 the cap is >= (xi - rho C)^2 + (zeta - rho (C^2-1)/2)^2 + ka^2 (X - x^2) + (Z - z^2) - K with K <= K0 = n^4 rho^2, n = r + 3 (`ycap_low`). So it is > 0 if |x - u| >= 1/2 or X - x^2 >= 1, because ka >= 100 K0; and where it is <= 0 all coordinates are bounded (`ycap_place`). In the row zeta = -rho + e the cap i is (xi - rho C)^2 - (D + slp i . s - slp i . 1_S + rho (C^2+1) e - e^2). So it is 0 at the column with xi = rho C + root, root <= rho/4. There another cap i' of the same pin has the value rho^2 (C'-C)^2 - 2 rho (C'-C) root - rho (C'^2-C^2) e + (a number > -2) > 0.

Notes on the statements. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: cap

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

open PT4.Red (T)

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp slp_sum lnk)

section

variable {r nb : ℕ} {J : Type} {d : Pd r J}

theorem ss_le {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) : 0 ≤ ∑ l, slp r i l * d.s j l ∧ ∑ l, slp r i l * d.s j l ≤ 1 := by
  rcases slp_sum i (fun l => d.s j l) with e | ⟨l, e⟩
  · rw [e]; norm_num
  · rw [e]; have := h l; constructor <;> linarith

theorem place_num {ka K0 hh x X z Z u v t : ℝ} (K1 : 1 ≤ K0) (k2 : 100 * K0 ≤ ka) (hh1 : 10 * ka ≤ hh) (bu : |u| ≤ ka) (bv : |v| ≤ ka) (ku : |x - u| < 1 / 2) (kX : X < x ^ 2 + 1) (t2 : t ^ 2 ≤ K0)
    (z1 : (z - v - t) ^ 2 ≤ K0) (z2 : Z - z ^ 2 ≤ K0) : X < hh ^ 2 ∧ Z < hh ^ 2 := by
  have bu := abs_le.1 bu; have bv := abs_le.1 bv; have ku := abs_lt.1 ku
  have KK : K0 ≤ K0 ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left (by linarith) K1
  have a1 := abs_le.1 (abs_le_of_sq_le_sq (t2.trans KK) (by linarith))
  have a2 := abs_le.1 (abs_le_of_sq_le_sq (z1.trans KK) (by linarith))
  have ka1 : 100 ≤ ka := by linarith
  have h3 : (10 * ka) ^ 2 ≤ hh ^ 2 := pow_le_pow_left₀ (by linarith) hh1 2
  have h4 : ka * 1 ≤ ka * ka := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b1 : x ^ 2 ≤ (2 * ka) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have b2 : z ^ 2 ≤ (2 * ka) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have e1 : (10 * ka) ^ 2 = 100 * (ka * ka) := by ring
  have e2 : (2 * ka) ^ 2 = 4 * (ka * ka) := by ring
  rw [e1] at h3; rw [e2] at b1 b2
  constructor <;> linarith

def dk (k : Fin 6) : ℕ := if (k : ℕ) = 5 then 1 else 0

end

end PT4.Dm.W
