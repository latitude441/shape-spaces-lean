/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Windef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A facet of the window sees at most one pin that serves a vector.
`loc`: let T(p,q) be a form that is >= 0 on the sides and rows of the explicit window. The sides and caps at which it is 0 use columns and caps of at most two neighbouring pins. `loc1`: so there is one pin j0 such that these sides and caps do not change when the shapes g move with the height of the pin j0 fixed (between two pins that serve a vector there is a free pin, whose height is constant).

Put x = p.1. If a cap of the pin j is 0 then K (x - u_j)^2 <= 24, so |x - u_j| <= gap/4. If the side between the columns t, t+1 is 0 then x is between these columns, and each column of the pin j is at most gap/5 from u_j. Count the columns (seven for each pin).

Notes on the statements. For all good shapes and all forms, extreme or not. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: local

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Fb

variable {O : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g g' : O → Fin 4 → ℝ}

/-- the pins whose numbers a name uses -/
def Tch : Nm m O → Fin m → Prop
  | .inl t, j => t.val + 1 < 7 * m + 2 ∧ ((1 ≤ t.val ∧ (t.val - 1) / 7 = j) ∨ (t.val < 7 * m ∧ t.val / 7 = j))
  | .inr (.inl _), _ => False
  | .inr (.inr (.inl k)), j => k.1 = j
  | .inr (.inr (.inr _)), _ => False

def IsW : Nm m O → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

theorem side_btw {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) {p : ℝ × ℝ} (hp : p.1 ^ 2 ≤ p.2) {t : ℕ} (ht : t + 1 < n) (e : sv n f t p = 0) : f t ≤ p.1 ∧ p.1 ≤ f (t + 1) := by
  rw [sv_reg ht] at e
  have lt := hf t (t + 1) (by omega) ht
  have k : (p.1 - f t) * (p.1 - f (t + 1)) ≤ 0 := by nlinarith
  constructor
  · by_contra c; have := mul_pos_of_neg_of_neg (by linarith : p.1 - f t < 0) (by linarith : p.1 - f (t + 1) < 0); linarith
  · by_contra c; have := mul_pos (by linarith : 0 < p.1 - f t) (by linarith : 0 < p.1 - f (t + 1)); linarith

end PT4.Pb
