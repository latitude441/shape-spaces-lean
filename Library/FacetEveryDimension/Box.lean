/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Known
public import Library.FacetEveryDimension.Whole
public import Library.FacetEveryDimension.Base
public import Library.FacetAllDim.Arc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE FAMILY OF BASES FOR A FINITE LIST: the family of part 7 with the moving columns, its box -hh..hh is the window of part 10, and the whole lists have one lattice (part 8).
The columns are x s a = the moving column a = (pin, cap, k) of the member s. They are algebraic (a square root of an algebraic number), each lies between u and u + 1, and their order does not depend on s (`Par.mono`). `familyList` gives bases with these columns and all integers up to 2 hh + 3. The columns with values in [-hh, hh] are exactly the values of `fw`; both are listed in increasing order, so the lists agree (`enum_uniq`). The same for the rows. So the window list of part 8 is `wl`; it has one lattice by hypothesis; `whole` gives one lattice of the whole lists.

Notes on the statements. For each finite list of algebraic vectors with the strict conditions. No cited theorem.

=== STATEMENTS
* enum_uniq : Two increasing lists with the same values are equal
-/

/-! # Facet every dimension: box

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.Lay (slp lnk)

open PT4.Cls (Inc1 PG Grid)

open PT4.Arith (pt side Ell)

open PT4.Fb (Emb)

/-- two increasing lists with the same values are equal -/
theorem enum_uniq {a b n1 n2 : ℕ} {f g : ℕ → ℝ} (hf : ∀ s t, s < t → t < n1 → f (a + s) < f (a + t)) (hg : ∀ s t, s < t → t < n2 → g (b + s) < g (b + t))
    (h1 : ∀ t < n1, ∃ s < n2, g (b + s) = f (a + t)) (h2 : ∀ s < n2, ∃ t < n1, f (a + t) = g (b + s)) : n1 = n2 ∧ ∀ t < n1, f (a + t) = g (b + t) := by
  let F : Fin n1 → ℝ := fun t => f (a + t)
  let Γ : Fin n2 → ℝ := fun t => g (b + t)
  have mF : StrictMono F := fun s t h => hf s t h t.2
  have mG : StrictMono Γ := fun s t h => hg s t h t.2
  have R : Set.range F = Set.range Γ := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; obtain ⟨s, hs, e⟩ := h1 t t.2; exact ⟨⟨s, hs⟩, e⟩
    · rintro ⟨t, rfl⟩; obtain ⟨s, hs, e⟩ := h2 t t.2; exact ⟨⟨s, hs⟩, e⟩
  have c : n1 = n2 := by
    have a1 := Nat.card_congr (Equiv.ofInjective F mF.injective)
    have a2 := Nat.card_congr (Equiv.ofInjective Γ mG.injective)
    rw [R, ← a2] at a1
    simpa using a1
  subst c
  exact ⟨rfl, fun t ht => congrFun ((mF.range_inj mG).1 R) ⟨t, ht⟩⟩

theorem side_congr {n : ℕ} {f f' : ℕ → ℝ} (hn : 1 ≤ n) (h : ∀ t < n, f t = f' t) {t : ℕ} (ht : t < n) : side n f t = side n f' t := by
  unfold side
  by_cases k : t + 1 < n
  · simp only [k, ite_true, h t ht, h (t + 1) k]
  · simp only [k, ite_false, h t ht, h 0 (by omega)]

theorem gbase_congr {n m r : ℕ} {Λ : Type} {f f' g g' : ℕ → ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : ∀ t < n, f t = f' t) (h' : ∀ t < m, g t = g' t) (L : Λ → FF r) (ok) :
    (gbase n m f g (fun e : Empty => (e.elim : Ell)) ok).vec L = (gbase n m f' g' (fun e : Empty => (e.elim : Ell)) ok).vec L := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  funext i
  rcases i with i | i | k | j | j | i
  · refine Prod.ext ?_ rfl
    show ![side n f i.val 0, side n f i.val 1, side n f i.val 2, 0, 0] = ![side n f' i.val 0, side n f' i.val 1, side n f' i.val 2, 0, 0]
    rw [side_congr hn h (ZMod.val_lt i)]
  · refine Prod.ext ?_ rfl
    show ![side m g i.val 0, 0, 0, side m g i.val 1, side m g i.val 2] = ![side m g' i.val 0, 0, 0, side m g' i.val 1, side m g' i.val 2]
    rw [side_congr hm h' (ZMod.val_lt i)]
  · exact k.elim
  · rfl
  · rfl
  · rfl

end PT4.Dm.W
