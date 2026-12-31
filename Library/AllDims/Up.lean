/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Base
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE TRANSFER THEOREM. What holds for polytopes of dimension d with k classes and with marked faces of a given shape holds in each dimension ≥ d.

Let v be a d-polytope with marked faces e_j. In pyr v mark the faces some ∘ e_j. Induction on the dimension.

Notes on the statements. `transfer` has the numbers k and k0 of classes with and without names, a face shape F of ANY dimension r, and any starting dimension d0. In dimension d the marked face has still the dimension of F: a facet of a 4-polytope becomes a face of codimension d - 3, not a facet.

=== STATEMENTS
* transfer_count : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class WITH NAMES if a projective map that is defined on the whole first polytope (positive factors) carries each vertex to the vertex with the same name; in one class WITHOUT NAMES if a projective map that is defined on the whole first polytope carries its vertices to those of the other in some matching. Reflections are allowed. A class is over a subfield L of R if SOME member has all coordinates in L. An algebraic polygon is a convex polygon in R^2 with real algebraic coordinates. "A list e of vertices is a face, projectively equivalent to F" means: e has each vertex once, its vertices are the vertex set of a face, and an injective linear map carries each (1,F_i) to a positive multiple of (1,w_e(i)). `Shape d F k k0 N`: there is a d-polytope with more than N vertices, with exactly k classes with names and k0 classes without names (0 stands for infinitely many), and with a list e of its vertices that is a face, projectively equivalent to F, in EVERY realization.
-/

/-! # All dims: up

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- the same without a marked face -/
theorem transfer_count {d0 d : ℕ} (hd : d0 ≤ d) {k k0 N : ℕ}
    (h : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d0 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Nat.card (Cls0 v) = k0) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Nat.card (Cls0 v) = k0 := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    obtain ⟨V, fV, v, h1, h2, h3, h4⟩ := ih
    exact ⟨Option V, inferInstance, pyr v, by rw [Fintype.card_option]; omega, poly_pyr h2, (card_pyr h2).1.trans h3, (card_pyr h2).2.trans h4⟩

end PT4.G
