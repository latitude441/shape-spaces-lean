/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE STATEMENTS of Theorem A in every dimension: finitely many separate marked faces.

Notes on the statements. `FacesOccur d`: J is any finite set (it can be empty); g j is a polytope of dimension r j with r j < d, a finite set I j of names; F j is a family of realizations of g j over ONE non-empty basic set S over Q with coordinates that are regular over Q. The conclusion: a d-polytope v with more than N vertices, lists e j of its vertices that are pairwise disjoint, and a homeomorphism Th from the space of ALL classes of realizations of v to S, regular over Q in both directions, that keeps the fields; in EVERY realization w of v and for each j the list e j is a face of w that is projectively F j (Th (class of w)). `FacesOnly d`: each d-polytope with marked faces of the types g j gives such data; the marked faces can have common vertices and any dimension. `TheoremA` is both for each d >= 4.

=== STATEMENTS
* FacesOccur, FacesOnly, TheoremA : THE STATEMENTS of Theorem A in every dimension: finitely many separate marked faces.
-/

/-! # Faces any dim: definitions

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dma

export PT4.G (Real)

end PT4.Dma

open MvPolynomial

namespace PT4.Dma

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-- Th is regular over ℚ in both directions, it keeps the fields, and in EVERY realization w of v each list e j is a face of w that is projectively F j (Th (class of w)) -/
def IsFacesMap {d : ℕ} {ν J : Type} {I : J → Type} {r : J → ℕ} {g : ∀ j, I j → Fin (r j) → ℝ} {S : Set (ν → ℝ)} (F : ∀ j, S → Real (g j)) {V : Type} (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (Th : Cls v ≃ₜ S) : Prop :=
  Biregular Th.toEquiv ∧ (∀ (c : Cls v) (L : Subfield ℝ), Over c L ↔ ∀ n, (Th c).1 n ∈ L) ∧ ∀ (w : Real v) j, FaceAs (F j (Th (cl w))).1 w.1 (e j)

/-- (i) for the dimensions in R: EVERY finite list of regular families occurs on pairwise disjoint marked faces of one d-polytope with more than N vertices -/
def FacesOccurR (R : ℕ → Prop) (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, R (r j)) → (∀ j, IsPolytope (g j)) →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : ∀ j, S → Real (g j)), Basic S → S.Nonempty → (∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (Th : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ Apart e ∧ IsFacesMap F v e Th

/-- (i) for all dimensions smaller than d -/
def FacesOccur (d : ℕ) : Prop := FacesOccurR (· < d) d

/-- (ii) NOTHING ELSE occurs; the marked faces can overlap -/
def FacesOnly (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (g j)) →
  ∀ (V : Type) [Finite V] (v : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope v → (∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : ∀ j, S → Real (g j)) (Th : Cls v ≃ₜ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) ∧ IsFacesMap F v e Th

/-- THEOREM A: in each dimension d ≥ 4 the restriction maps to finite lists of disjoint marked faces of dimensions < d are exactly the lists of regular families over non-empty basic sets -/
def TheoremA : Prop := ∀ d, 4 ≤ d → FacesOccur d ∧ FacesOnly d

/-- with the exact range of d -/
def TheoremARange : Prop := ∀ d, FacesOccur d ↔ 4 ≤ d

end PT4.Dma
