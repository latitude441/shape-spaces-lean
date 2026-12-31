/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Definitions only.

Notes on the statements. A vector (A,B,C,D,E) of E5 is the function A s^2 + B s + C r^2 + D r + E; `pt t r` is the evaluation at the cell (t,r); the pairing is the dot product. `Pol x h`: x lists the extreme rays of a pointed cone of dimension 5 and h its facet forms (double description), one time each. `HU x`: every realization in R^5 of the face lattice (only one direction of the correspondence of faces is used) is a linear image up to positive factors. `Occ f0 f3`: such a cone with f0 rays and f3 facets.

=== STATEMENTS
* Pol : The definitions of this part in plain words: `Pol`, `HU`, `Occ`, `IsPair`, the kinds of caps `Kd` with their values, boxes and numbers, the admissible sets `Adm`, the forced sets `Forced`. `IsPair f0 f3`: there is a projectively unique 4-polytope with exactly f0 vertices and exactly f3 facets. `Occ f0 f3`: there is a pair (x,h) with `Pol x h` and `HU x`, f0 rays and f3 facet forms. Words of this file. E5 = R^5; a vector (A,B,C,D,E) is the function A s^2 + B s + C r^2 + D r + E of a column s and a row r; `pt t r` is the evaluation at the cell (t,r). `Pol x h`: the finite families x (rays) and h (facet forms) are the two descriptions of one pointed cone of dimension 5, each ray and each form listed once. `HU x`: every realization of the face lattice of x in R^5 is a linear image of x up to positive factors. A cap (kind, a, b) is an integer quadratic function on the grid, for example the circle (s-a)^2 + (r-b)^2 - R^2; its hole is the set of the cells where it is < 0, its rim the set where it is 0; a cell is open if it is in no hole.
-/

/-! # Polytopes: pairs defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4Fin

export PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

end PT4Fin

open Module Matrix

namespace PT4.Fv

abbrev E5 := Fin 5 → ℝ

/-! ## 1. Cones with both descriptions -/
structure Pol {ι φ : Type} [Fintype ι] [Fintype φ] (x : ι → E5) (h : φ → E5) : Prop where
  nn : ∀ f i, 0 ≤ h f ⬝ᵥ x i
  pos : ∃ l : E5, ∀ i, 0 < l ⬝ᵥ x i
  nz : ∀ f, ∃ i, 0 < h f ⬝ᵥ x i
  kv : ∀ i y, (∀ f, h f ⬝ᵥ x i = 0 → h f ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x i
  kf : ∀ f y, (∀ i, h f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ c : ℝ, y = c • h f
  iv : ∀ i j, ∀ c : ℝ, x j = c • x i → j = i
  jf : ∀ f g, ∀ c : ℝ, h g = c • h f → g = f
  comp : ∀ y, (∀ f, 0 ≤ h f ⬝ᵥ y) → ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i

/-- the evaluation at the point (t,r) -/
def pt (t r : ℝ) : E5 := ![t ^ 2, t, r ^ 2, r, 1]

end PT4.Fv
