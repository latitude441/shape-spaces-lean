/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Caps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE EXPLICIT WINDOW IS A WINDOW. `exp_win`: all fields of `Win` for the columns, rows, caps and pins; the only hypotheses are signs of the vectors W at the pins, four pins in general position for each W, and condition (6) (`lat`). `exp_mark`: the point (0,1), (0,18) is a marked point and the vectors W are a linear image of the points of F.

`lock_p`, `lock_m`: a form that is 0 at the four cells (u,-7), (u-d,-6), (u+d,-6), (u+d',-5) is a multiple of Y+. `kw_four`: a form that is 0 at four pins with three different u at one height z and one more height is a multiple of W. The point (0,1) is strictly over all chords, because two columns of pins are in (-1,0) and (0,1).

Notes on the statements. For all K, gap in the ranges of `Ex`. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet generic: window

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_pt sv_reg sv_cl T_A T_B T_C pg_pt)

namespace PT4.Fb

open PT4.Fv (E5)

section one

variable {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ}

theorem cl_le (E : Ex K γ u a b) {t : ℕ} (ht : t < 7 * m + 2) : |cl K u a b t| ≤ 5 := by
  rcases cl_cases (K := K) (u := u) (a := a) (b := b) ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨j, i, rfl⟩
  · rw [e]; norm_num
  · rw [e]; norm_num
  · have h0 : 7 * (j : ℕ) + i + 1 - 1 < 7 * m := by have := j.2; have := i.2; omega
    have := E.rng ⟨_, h0⟩
    have e : cl K u a b (7 * j + i + 1) = cx K u a b ⟨_, h0⟩ := by unfold cl bx; rw [ite_eq_right (by omega), dite_eq_left h0]
    rw [e]; linarith

end one

end PT4.Fb
