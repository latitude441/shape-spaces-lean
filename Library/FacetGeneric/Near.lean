/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Window
public import Library.Classes.Cone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE EXPLICIT WINDOW FOR SHAPES NEAR ONE SHAPE. Pins `Pn` (numbers u j, z j, and the vertex q j that the pin j serves) are fixed; a shape F gives the vectors W o with g o = (l^2 F o 0, l F o 1, l F o 2) and the heights Z of the pins at which W (q j) = 0. `Good`: |g| < 1/100 and all other W are > 0 at the pin j (an open condition on F). `fam_win`: a family of good shapes for which all 5x5 determinants of the window vectors have equal signs is a window (condition (6) included). `det_cont`: these determinants are continuous in F.

Put Z = 19 - u^2 - (g0 u + g1 (u^2-1) + g2 z) for the vertex q j; then W o at the pin is (g o - g (q j)).(u, u^2-1, z). The numbers a = (Z+7z)/(7+z), b = (Z-7z)/(7-z) are in [5/2, 8/3], because u^2 is near 1 and z, g are small. Two more pins (q = none, u^2 = 81/100, z = 0, Z = 92/5) lie under all W. Then `exp_win`, `exp_mark` and `chir`.

Notes on the statements. No cited theorem, no table.

=== STATEMENTS
* Pn, Good : The pins (`Pn`) are fixed numbers, each for one vertex of a 3-polytope. A 3-polytope F is good for them (`Good`) if its scaled points are small and at the pin of the vertex f all other vertices are strictly above f. This is an open condition on F (`good_open`), and the determinants of the window vectors are continuous in F. A family of good 3-polytopes for which all determinants of five window vectors have constant signs gives a marked window.
-/

/-! # Facet generic: near

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv T_A T_B T_C)

namespace PT4.Fb

open PT4.Fv (E5)

/-- fixed pins -/
structure Pn {O : Type} {m : ℕ} (l K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) : Prop where
  l0 : l ≠ 0
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  K1 : 400 ≤ K * γ ^ 2
  gap : ∀ i j, i < j → u i + γ ≤ u j
  z1 : ∀ j, |z j| ≤ 1 / 20
  so : ∀ j f, q j = some f → |u j ^ 2 - 1| ≤ 1 / 8
  no : ∀ j, q j = none → u j ^ 2 = 81 / 100 ∧ z j = 0
  four : ∀ o, ∃ j : Fin 4 → Fin m, (∀ i, q (j i) = some o) ∧ u (j 0) ≠ u (j 1) ∧ u (j 0) ≠ u (j 2) ∧ u (j 1) ≠ u (j 2) ∧ z (j 1) = z (j 0) ∧ z (j 2) = z (j 0) ∧ z (j 3) ≠ z (j 0)
  lo : ∃ j, -1 < u j ∧ u j < 0
  hi : ∃ j, 0 < u j ∧ u j < 1

variable {O : Type} {m : ℕ}

/-- the small image of the shape -/
def gg (l : ℝ) (F : O → Fin 3 → ℝ) (o : O) : Fin 3 → ℝ := ![l ^ 2 * F o 0, l * F o 1, l * F o 2]

/-- g.(u, u^2-1, z) -/
def gm (g : Fin 3 → ℝ) (u z : ℝ) : ℝ := g 0 * u + g 1 * (u ^ 2 - 1) + g 2 * z

/-- the open condition on F -/
def Good (l : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (F : O → Fin 3 → ℝ) : Prop :=
  (∀ o i, |gg l F o i| < 1 / 100) ∧ ∀ j f, q j = some f → ∀ o, o ≠ f → 0 < gm (gg l F o) (u j) (z j) - gm (gg l F f) (u j) (z j)

end PT4.Fb
