/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.WinDefs
public import Library.FacetEveryDimension.Whole
public import Library.FacetAllDim.Steep
public import Library.FacetEveryType.Local

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

WORDS. `IsG k`: k is the name of a vector of the facet. `Tch k j`: the vector k of the window (not one of the facet) is written with the height of the pin j: a side of the polygon of the columns that has a moving column of j as an end, or a cap of j.
Let T = (r+3)^2 ρ. Then ρ C <= T and ρ (C^2 + 1) <= T for C = i + 1, Δ + 1 <= T, B + 1 <= T, 100 T <= ka. (1) The number under the root is <= 6 T, so the root is <= 3 T and the moving column is u + (<= 4 T)/ka < u + 1.
(2) The integers u j and u j + 1 are columns. So the side that has a moving column of j as an end lies between them, and it is no closing chord. A side is 0 only for p.1 between its ends.
(3) If a cap of j is 0 at the point, then with x = ka (p.1 - u): (x - ρ C)^2 + (..)^2 <= (ρ C)^2 + (ρ (C^2 - 1)/2)^2 + D + 1 <= 4 T^2; for |p.1 - u| >= 1 the left side is >= (99 T)^2. (4) Two pins have |u - u'| >= 3, so all zero sides and caps with a height belong to one pin.

Notes on the statements. For all lists of heights in (0,Δ), all φ, extreme or not. D', D'' are any numbers. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: local

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (FF Ix one)

open PT4.Dim.Lay (slp lnk slp_sum)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG)

open PT4.Arith (side)

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

/-- the name of a vector of the facet -/
def IsG : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C) → Prop
  | .l (.inr _) => True
  | _ => False

/-- the column number s is a moving column of the pin j -/
def Mv (A : Dat r J nb) (j : J) (s : ℕ) : Prop := ∃ (h : s < nb) (x : J × Fin (r + 2) × Fin 6), A.e ⟨s, h⟩ = .inr x ∧ x.1 = j

/-- the vector is written with the height of the pin j -/
def Tch : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C) → J → Prop
  | .v t, j => Mv A j t.val ∨ (t.val + 1 < nb ∧ Mv A j (t.val + 1)) ∨ (¬ t.val + 1 < nb ∧ Mv A j 0)
  | .l (.inl (.inl p)), j => p.1 = j
  | _, _ => False

theorem slp01 (i : Fin (r + 2)) {h : Fin r → ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1) : 0 ≤ ∑ j, slp r i j * h j ∧ ∑ j, slp r i j * h j ≤ 1 := by
  rcases slp_sum i h with e | ⟨j, e⟩
  · rw [e]; exact ⟨le_refl _, zero_le_one⟩
  · rw [e]; exact hh j

theorem inc_le {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) {a b : ℕ} (h : a ≤ b) (hb : b < n) : f a ≤ f b :=
  h.eq_or_lt.elim (fun e => (congrArg f e).le) fun e => (hf a b e hb).le

theorem pnt_one (p q : ℝ × ℝ) (τ : Fin r → ℝ) : pnt p q τ (one, 0) = 1 := by rw [pnt_base, T_one]

end PT4.Dm.W
