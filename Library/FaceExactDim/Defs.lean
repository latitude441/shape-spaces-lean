/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.FacetExact
public import Library.FacetEveryDimension.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE STATEMENTS of the facet theorem and of the face theorem in every dimension.

Notes on the statements. No clause of `OneFacet` is weakened: `oneFacetDim_three` says that `OneFacetDim 3` IS `OneFacet`, by definition. `OneFace j d`: one marked face of dimension j of a d-polytope, any natural numbers j and d, with the same clauses: a homeomorphism that is regular over ℚ in both directions, the fields, more than N vertices, and the shape in EVERY realization. The only difference to the facet form is the word: "is the set of the vertices of a face" (`FaceAs`) in the place of "of a facet".

=== STATEMENTS
* OneFacetDim, IsFacetMapD, IsFaceMap, FaceOccurs, FaceOnly, OneFace, FacetTheorem, FaceTheorem : Definitions and statements for one marked facet and one marked face in every dimension; one theorem, `oneFacetDim_three`: for D = 3 the statement `OneFacetDim 3` is the statement `OneFacet`, by definition.
-/

/-! # Face exact dim: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Module

namespace PT4.Hd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.GConv

/-- `IsFacetMap` for a D-polytope g and a (D+1)-polytope v: Th is regular over ℚ in both directions, it keeps the fields, and in EVERY realization w of v the list e is a facet of w that is projectively F (Th (class of w)) -/
def IsFacetMapD {D : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {g : I → Fin D → ℝ} (F : S → Real g) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Th : Cls v ≃ₜ S) : Prop :=
  Biregular Th.toEquiv ∧ (∀ (c : Cls v) (L : Subfield ℝ), Over c L ↔ ∀ n, (Th c).1 n ∈ L) ∧ ∀ w : Real v, PT4.Dm.FacetProj (F (Th (cl w))).1 w.1 e

/-- ONE FACET, EXACT, IN DIMENSION D + 1. For each D-polytope g with a finite set of names the restriction maps of (D+1)-polytopes to one marked facet of the type of g are exactly the regular maps over ℚ from non-empty basic
sets to the shapes of g. (i) each regular map occurs, with more than N vertices; (ii) nothing else occurs. -/
def OneFacetDim (D : ℕ) : Prop := ∀ (I : Type) [Finite I] (g : I → Fin D → ℝ), IsPolytope g →
  (∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : S → Real g), Basic S → S.Nonempty → (∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Th : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ IsFacetMapD F v e Th) ∧
  ∀ (V : Type) [Finite V] (v : V → Fin (D + 1) → ℝ) (e : I → V), IsPolytope v → (∃ G : Real g, PT4.Dm.FacetProj G.1 v e) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : S → Real g) (Th : Cls v ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) ∧ IsFacetMapD F v e Th

/-- the same clauses for a marked face of dimension j of a d-polytope -/
def IsFaceMap {j d : ℕ} {ν I V : Type} {S : Set (ν → ℝ)} {g : I → Fin j → ℝ} (F : S → Real g) (v : V → Fin d → ℝ) (e : I → V) (Th : Cls v ≃ₜ S) : Prop :=
  Biregular Th.toEquiv ∧ (∀ (c : Cls v) (L : Subfield ℝ), Over c L ↔ ∀ n, (Th c).1 n ∈ L) ∧ ∀ w : Real v, FaceAs (F (Th (cl w))).1 w.1 e

/-- (i) EVERY regular map from a non-empty basic set to the shapes of g is the restriction map of a d-polytope with more than N vertices to one marked face -/
def FaceOccurs (j d : ℕ) : Prop := ∀ (I : Type) [Finite I] (g : I → Fin j → ℝ), IsPolytope g →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : S → Real g), Basic S → S.Nonempty → (∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : I → V) (Th : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ IsFaceMap F v e Th

/-- (ii) NOTHING ELSE occurs -/
def FaceOnly (j d : ℕ) : Prop := ∀ (I : Type) [Finite I] (g : I → Fin j → ℝ), IsPolytope g →
  ∀ (V : Type) [Finite V] (v : V → Fin d → ℝ) (e : I → V), IsPolytope v → (∃ G : Real g, FaceAs G.1 v e) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : S → Real g) (Th : Cls v ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) ∧ IsFaceMap F v e Th

/-- ONE MARKED FACE OF DIMENSION j IN DIMENSION d, EXACT -/
def OneFace (j d : ℕ) : Prop := FaceOccurs j d ∧ FaceOnly j d

/-- (1): the facet theorem for each D ≥ 3 -/
def FacetTheorem : Prop := ∀ D, 3 ≤ D → OneFacetDim D

/-- (2) and (3): the face theorem with its exact range: it holds for the dimensions j < d with d ≥ 4 (also for edges, j = 1, and vertices, j = 0) and for no other pair (j, d) -/
def FaceTheorem : Prop := ∀ j d : ℕ, OneFace j d ↔ j < d ∧ 4 ≤ d

end PT4.Hd
