/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.CutDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Part 6, the limit star at a corner in every dimension.
WORDS. Coordinates y_0, .., y_D, y_(D+1) (= s). h0 = y_0 + .. + y_D - 40 y_(D+1). Forms: y_0, .., y_D and, for each axis a < D and r = 1..4, sum_i t^a_(r i) y_(q a i) - y_(D+1), where q a lists the D numbers of 0..D without a.
(up) y_m = 1, y_(D+1) = D/2: h0 = D + 1 - 20 D < 0, each cut is >= 4/5 D - D/2 > 0. (facets) y_m = 0: all other y = 1, y_(D+1) = D/40; each cut is >= 4/5 (D - 1) - D/40 > 0. A cut (a, r): y_(q a i) = z_i with the point z of `Tab.fac`, y_(D+1) = 1, y_a = 40 - sum z >= 38. (independence) If no cut is 0, the zeros are some of the y_m, not all, and h0 has the part y_(D+1). If a cut of the axis a is 0, then sum_i y_(q a i) <= 5/4 y_(D+1), so y_a >= 38 y_(D+1), so no cut of another axis is 0 (it has the part y_a). So h0 has the coefficient 0 (part y_a), and the D + 4 forms y_(q a i), cuts of a are left; at most D of them are 0 (`Tab.four`): the p tight cuts have p <= the number of the coordinates that are not 0, and on these coordinates the rows are independent (`Tab.gp`).

Notes on the statements. For all tables with `Tab η`, one for each axis. The number 40 serves for each D. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: limit star

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Dm.Ct

variable {D : ℕ} {η : ℝ}

theorem hz_c (m : Fin (D + 1)) : hz D m.castSucc = 1 := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem hz_l : hz D (Fin.last (D + 1)) = -40 := Fin.snoc_last (α := fun _ => ℝ) _ _

theorem hz_dot (y : EV (D + 2)) : hz D ⬝ᵥ y = ∑ m : Fin (D + 1), y m.castSucc - 40 * y (Fin.last (D + 1)) := by
  rw [dotProduct, Fin.sum_univ_castSucc, hz_l]; simp only [hz_c, one_mul]; ring

/-- the names of the other forms at each axis -/
structure QP (q : Fin D → Fin D → Fin (D + 1)) : Prop where
  inj : ∀ a, Function.Injective (q a)
  ne : ∀ a i, q a i ≠ a.castSucc

variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)

include Q

theorem QP.bij (a : Fin D) : Function.Bijective (fun o : Option (Fin D) => o.elim a.castSucc (q a)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (_ | i) (_ | j) e
  · rfl
  · exact absurd e.symm (Q.ne a j)
  · exact absurd e (Q.ne a i)
  · exact congrArg some (Q.inj a e)

theorem QP.split (a : Fin D) (g : Fin (D + 1) → ℝ) : ∑ m, g m = g a.castSucc + ∑ i, g (q a i) := by
  rw [← (Equiv.ofBijective _ (Q.bij a)).sum_comp, Fintype.sum_option]; rfl

theorem QP.cases (a : Fin D) (m : Fin (D + 1)) : m = a.castSucc ∨ ∃ i, q a i = m := by
  obtain ⟨(_ | i), h⟩ := (Q.bij a).2 m
  exacts [.inl h.symm, .inr ⟨i, h⟩]

theorem QP.other {a a' : Fin D} (h : a' ≠ a) : ∃ i, q a' i = a.castSucc := by
  rcases Q.cases a' a.castSucc with k | k
  · exact absurd (Fin.castSucc_injective _ k).symm h
  · exact k

end PT4.Dm.Ct
