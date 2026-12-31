/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Wincaps
public import Library.FacetGeneric.Near

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE EXPLICIT WINDOW AS A FUNCTION OF THE VECTORS W (four numbers each). Pins `Pn4`: as `PT4.Fb.Pn`, but with free pins (q = none) near columns +-1 between any two pins that serve a vector (`sep`); a free pin has the height 19 - u^2 + 1/20, under all W. `Good4`: |g| < 1/100 and at each pin only its own W is 0. `win4`: a family of good shapes with one lattice is a window. `x4_cont`: the vectors are continuous in g.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Pn4, Good4 : Pins with a free pin between any two pins that serve a vector (`Pn4`), and lists of vectors W, four numbers each, that are good for the pins (`Good4`). A family of good lists of vectors with one lattice gives a window (`win4`). The window vectors are continuous in the four numbers (`x4_cont`).
-/

/-! # Facet every type: windef

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv T_A T_B T_C)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Fb

structure Pn4 {O : Type} {m : ℕ} (K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  K1 : 400 ≤ K * γ ^ 2
  gap : ∀ i j, i < j → u i + γ ≤ u j
  z1 : ∀ j, |z j| ≤ 1 / 20
  so : ∀ j f, q j = some f → |u j ^ 2 - 1| ≤ 1 / 8
  no : ∀ j, q j = none → |u j ^ 2 - 1| ≤ 1 / 4 ∧ z j = 0
  four : ∀ o, ∃ j : Fin 4 → Fin m, (∀ i, q (j i) = some o) ∧ u (j 0) ≠ u (j 1) ∧ u (j 0) ≠ u (j 2) ∧ u (j 1) ≠ u (j 2) ∧ z (j 1) = z (j 0) ∧ z (j 2) = z (j 0) ∧ z (j 3) ≠ z (j 0)
  lo : ∃ j, -1 < u j ∧ u j < 0
  hi : ∃ j, 0 < u j ∧ u j < 1
  sep : ∀ i j : Fin m, q i ≠ none → q j ≠ none → (i : ℕ) + 1 ≠ j

variable {O : Type} {m : ℕ}

def gm4 (g : Fin 4 → ℝ) (u z : ℝ) : ℝ := g 0 * u + g 1 * (u ^ 2 - 1) + g 2 * z + g 3

noncomputable def Z4 (u z : Fin m → ℝ) (q : Fin m → Option O) (g : O → Fin 4 → ℝ) (j : Fin m) : ℝ :=
  (q j).elim (19 - u j ^ 2 + 1 / 20) fun f => 19 - u j ^ 2 - gm4 (g f) (u j) (z j)

noncomputable def a4 (u z : Fin m → ℝ) (q : Fin m → Option O) (g : O → Fin 4 → ℝ) (j : Fin m) : ℝ := (Z4 u z q g j + 7 * z j) / (7 + z j)

noncomputable def b4 (u z : Fin m → ℝ) (q : Fin m → Option O) (g : O → Fin 4 → ℝ) (j : Fin m) : ℝ := (Z4 u z q g j - 7 * z j) / (7 - z j)

def Good4 (u z : Fin m → ℝ) (q : Fin m → Option O) (g : O → Fin 4 → ℝ) : Prop :=
  (∀ o i, |g o i| < 1 / 100) ∧ ∀ j f, q j = some f → ∀ o, o ≠ f → 0 < gm4 (g o) (u j) (z j) - gm4 (g f) (u j) (z j)

abbrev Nm (m : ℕ) (O : Type) : Type := ZMod (7 * m + 2) ⊕ ZMod 17 ⊕ ((Fin m × Bool) ⊕ O)

section

variable {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g : O → Fin 4 → ℝ}

theorem Good4.g1 (h : Good4 u z q g) (o : O) : 1 + g o 1 ≠ 0 := by
  have := abs_lt.1 (h.1 o 1); intro k; linarith [this.1]

theorem gm4_le {g : Fin 4 → ℝ} (hg : ∀ i, |g i| < 1 / 100) {x y : ℝ} (hx : |x| ≤ 3 / 2) (hx2 : |x ^ 2 - 1| ≤ 1 / 4) (hy : |y| ≤ 1 / 20) : |gm4 g x y| ≤ 3 / 100 := by
  have a1 : |g 0 * x| ≤ 1 / 100 * (3 / 2) := by rw [abs_mul]; exact mul_le_mul (hg 0).le hx (abs_nonneg _) (by norm_num)
  have a2 : |g 1 * (x ^ 2 - 1)| ≤ 1 / 100 * (1 / 4) := by rw [abs_mul]; exact mul_le_mul (hg 1).le hx2 (abs_nonneg _) (by norm_num)
  have a3 : |g 2 * y| ≤ 1 / 100 * (1 / 20) := by rw [abs_mul]; exact mul_le_mul (hg 2).le hy (abs_nonneg _) (by norm_num)
  have a1 := abs_le.1 a1; have a2 := abs_le.1 a2; have a3 := abs_le.1 a3; have a4 := abs_lt.1 (hg 3)
  unfold gm4; rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-! ## Continuity -/
theorem gm4_cont (x y : ℝ) (o : O) : Continuous fun g : O → Fin 4 → ℝ => gm4 (g o) x y := by unfold gm4; fun_prop

theorem Z4_cont (u z : Fin m → ℝ) (q : Fin m → Option O) (j : Fin m) : Continuous fun g : O → Fin 4 → ℝ => Z4 u z q g j := by
  unfold Z4
  rcases q j with _ | f
  · exact continuous_const
  · exact continuous_const.sub (gm4_cont _ _ f)

theorem a4_cont (u z : Fin m → ℝ) (q : Fin m → Option O) (j : Fin m) : Continuous fun g : O → Fin 4 → ℝ => a4 u z q g j :=
  ((Z4_cont u z q j).add continuous_const).div_const _

theorem b4_cont (u z : Fin m → ℝ) (q : Fin m → Option O) (j : Fin m) : Continuous fun g : O → Fin 4 → ℝ => b4 u z q g j :=
  ((Z4_cont u z q j).sub continuous_const).div_const _

theorem good4_open [Finite O] (h : Good4 u z q g) : ∀ᶠ g' in nhds g, Good4 u z q g' := by
  have h1 : ∀ᶠ g' : O → Fin 4 → ℝ in nhds g, ∀ o i, |g' o i| < 1 / 100 := Filter.eventually_all.2 fun o => Filter.eventually_all.2 fun i =>
    ((show Continuous fun g : O → Fin 4 → ℝ => |g o i| by fun_prop).tendsto g).eventually (gt_mem_nhds (h.1 o i))
  have h2 : ∀ᶠ g' : O → Fin 4 → ℝ in nhds g, ∀ j f, q j = some f → ∀ o, o ≠ f → 0 < gm4 (g' o) (u j) (z j) - gm4 (g' f) (u j) (z j) :=
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun f => by
      by_cases k : q j = some f
      · refine (Filter.eventually_all.2 fun o => ?_ : ∀ᶠ g' : O → Fin 4 → ℝ in nhds g, ∀ o, o ≠ f → 0 < gm4 (g' o) (u j) (z j) - gm4 (g' f) (u j) (z j)).mono fun g' h _ => h
        by_cases k' : o = f
        · exact Filter.Eventually.of_forall fun g' h => absurd k' h
        · exact ((((gm4_cont (u j) (z j) o).sub (gm4_cont (u j) (z j) f)).tendsto g).eventually (lt_mem_nhds (h.2 j f k o k'))).mono fun g' h _ => h
      · exact Filter.Eventually.of_forall fun g' h => absurd h k
  exact h1.and h2

end

end PT4.Pb
