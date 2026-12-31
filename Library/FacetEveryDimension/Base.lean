/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseHost
public import Library.FacetEveryDimension.BaseGhost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Part 7, the base with a moving window (`familyBase : FamilyBase`, `familyList : FamilyList`).
Let R = (2q+3)^2. Join the integers j, |j| <= R, with the functions x a and sort them (`sortc`); the order does not depend on y, because each x a stays in one open unit interval. The columns -(R+1), these, R+1, the rows -(R+1), .., R+1 and the ghost cap x^2 + z^2 = R^2 are a window (`ghost_win`): at a column x a and a row r the cap is < 0 if |r| < R, because (x a)^2 < (2q+3)^2 <= 2R - 1, and > 0 if |r| >= R, because x a is not 0. At an integer column nothing depends on y. `family_host` puts this window into a host with a core; the columns of the window are changed by one affine map. `Host_pre` gives the family of bases without the ghost cap; `Pre.tr` with the inverse map brings the window back to its place; `Pre.comap` gives the classes the names of the points of the basic set. (av): the ghost cap is < 0 at the cells with |x|, |z| <= q, because 2 q^2 < R^2, so none of them is a cell of ok. (caps): all caps of the core are > 0 at the window (`Host.freeE`). (int), (mov), (onlyc), (row), (onlyr): the list of the columns and rows of the window. (bdc), (bdr): the window does not touch the border of the host. For a finite list use `list_set`.

Notes on the statements. The number of columns is over each N. No cited theorem.

=== STATEMENTS
* in_win : An index with a value between the border values is in the window
-/

/-! # Facet every dimension: base

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (VV EE gvec okc okc_same Same Grid Inc1)

open PT4.Dim (Base F5)

open PT4.Dim.K (GoodK bv)

open PT4.Fb (Host Etr Etr_F bx)

open PT4.Fp (Reg)

namespace PT4.Dm

theorem Pre.comap {S S' κ : Type} {n m : ℕ} {f : S → ℕ → ℝ} {g : ℕ → ℝ} {E : S → κ → Ell} {ok : ZMod n → ZMod m → Prop} (H : Pre n m f g E ok) (e : S' ≃ S) :
    Pre n m (fun s => f (e s)) g (fun s => E (e s)) ok where
  grid s := H.grid _
  same s s' := H.same _ _
  good s := H.good _
  dist s := H.dist _
  rig s V _ _ _ hV y F hF := by
    obtain ⟨s', Ψ, h⟩ := H.rig (e s) V hV y F hF
    exact ⟨e.symm s', Ψ, by rw [e.apply_symm_apply]; exact h⟩
  ne s s' h := H.ne _ _ fun k => h (e.injective k)

/-- an index with a value between the border values is in the window -/
theorem in_win {n nb t0 : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) (hn : 1 ≤ nb) (h : t0 + nb ≤ n) {t : ℕ} (ht : t < n) (h1 : f t0 ≤ f t) (h2 : f t ≤ f (t0 + (nb - 1))) : ∃ i, i < nb ∧ t = t0 + i := by
  have a : t0 ≤ t := by
    by_contra k
    exact absurd (hf t t0 (by omega) (by omega)) (not_lt.2 h1)
  have b : t ≤ t0 + (nb - 1) := by
    by_contra k
    exact absurd (hf _ _ (not_le.1 k) ht) (not_lt.2 h2)
  exact ⟨t - t0, by omega, by omega⟩

end PT4.Dm
