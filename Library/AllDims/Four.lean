/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Imp
public import Library.DimThree.Main
public import Library.Classes.Nl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

`g5`: let v be a d-polytope, d <= 3, with finitely many classes. By PT4.Dim3.finite_unique it is projectively unique: each realization w with the same names is projectively equivalent to v with names. So each class is the class of v, and the number of classes is 1. `kClasses`: PT4.Nls.k_classes_nameless gives 4-polytopes Q_1, .., Q_k with one face lattice and the same names such that each polytope with this face lattice is projectively equivalent with names to exactly one Q_j, and without names to exactly one Q_j. Take v = Q_1; the Q_j are realizations of v. The map j to the class of Q_j is a bijection with the classes with names and also with the classes without names.

=== STATEMENTS
* kClasses : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class WITH NAMES if a projective map that is defined on the whole first polytope (positive factors) carries each vertex to the vertex with the same name; in one class WITHOUT NAMES if a projective map that is defined on the whole first polytope carries its vertices to those of the other in some matching. Reflections are allowed. A class is over a subfield L of R if SOME member has all coordinates in L. An algebraic polygon is a convex polygon in R^2 with real algebraic coordinates. "A list e of vertices is a face, projectively equivalent to F" means: e has each vertex once, its vertices are the vertex set of a face, and an injective linear map carries each (1,F_i) to a positive multiple of (1,w_e(i)).
-/

/-! # All dims: four

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

theorem kClasses (k : ℕ) (hk : 1 ≤ k) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (Cls v) = k ∧ Nat.card (Cls0 v) = k := by
  obtain ⟨V, fV, Q, h1, h2, h3, -, h5, h6⟩ := PT4.Nls.k_classes_nameless k hk N
  let i0 : Fin k := ⟨0, hk⟩
  let Q' : Fin k → Real (Q i0) := fun i => ⟨Q i, h2 i, h3 i0 i⟩
  refine ⟨V, fV, Q i0, h1, h2 i0, card_of_list Q' fun c => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := cl_surj c
    obtain ⟨j, hj, hj'⟩ := h5 i0 V w.1 w.2.1 (Equiv.refl V) w.2.2
    exact ⟨j, cl_eq.2 hj, fun j' h => hj' j' (cl_eq.1 h)⟩
  · have hb : Function.Bijective fun j : Fin k => (Quotient.mk (setoid0 (Q i0)) (Q' j) : Cls0 (Q i0)) := by
      have key : ∀ (w : Real (Q i0)), ∃! j, PU6.ProjEquiv (Q j) w.1 := fun w => h6 i0 V w.1 w.2.1 ⟨_, w.2.2⟩
      constructor
      · intro i j hij
        have h7 : PU6.ProjEquiv (Q i) (Q j) := Quotient.exact (s := setoid0 (Q i0)) hij
        exact (key (Q' j)).unique h7 ⟨_, proj_refl _⟩
      · intro c
        obtain ⟨w, rfl⟩ := Quotient.exists_rep c
        obtain ⟨j, hj, -⟩ := key w
        exact ⟨j, Quotient.sound (s := setoid0 (Q i0)) hj⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

end PT4.G
