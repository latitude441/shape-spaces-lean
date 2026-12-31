/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.FacetExact
public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.Restrict.Main
public import Library.Universal.Imp
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Restriction.Defs
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Lattice
public import Library.Universal.Main
public import Library.PerClass.Lay
public import Library.PerClass.Copy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

(i) S a non-empty basic set, F a regular family of realizations of g. This is an input of `g1_free` with one marked face. It gives v, e and a biregular Θ : Cls v → S; e has the shape F (Θ c) in every realization of c. A marked face of dimension 3 of a 4-polytope is a facet: the span of its points (1, w x) has dimension 4 of 5, so a face that is strictly larger has a span of dimension 5 and is everything. (ii) `G2_all 4` for one marked face gives S, a regular family G and a biregular Θ. At the class of v itself G is projectively the marked facet, and this one is projectively a realization of g; so G has the type of g there, and at all points because the family has one type (`typ`).

THE PROOFS of the headline theorem, of its sharpness and of the simulation theorem, and of the strong form that keeps the arithmetic. `G1F` (the statement of `g1_free`) is an explicit hypothesis;

(1) => (3): let v be a d-polytope with the restriction map f. `down` (the converse theorem in dimension d; it has no condition on the marked faces among themselves) gives a non-empty basic S, regular families G j of realizations of g j and a homeomorphism Θ : Cls v → S so that in every realization w the face e j is projectively G j (Θ (class of w)). Take h = Θ after the inverse of Th. For t in T take a realization w of the class Th⁻¹ t. Its face e j has the shape f j t and is projectively G j (h t); a marked face has one shape (`FaceAs.unique`). So f j t is the class of G j (h t).
(3) => (2): `up` for S and G gives v, e, Θ; Th = h⁻¹ after Θ. (2) => (1): d = 4, N = 0.
Sharpness: for d ≥ 4 this is (3) => (2). For d ≤ 3 take J empty and T = S = two rational points. A d-polytope with this restriction map has exactly 2 classes, and this is impossible (`k_occurs_iff`). Simulation: `down` gives S, G, Θ for v; `up` gives v', e', Θ' for the same S and G. Φ = Θ'⁻¹ after Θ. If W' is the regular section of Θ', then w ↦ W' (Θ (class of w)) is a map of realizations that induces Φ and its coordinates are regular, because regular functions are closed under composition. The same for Φ⁻¹. A class c is over L iff Θ c is, iff Φ c is. In w and in w' the marked faces number j are projectively G j at the same point of S. Strong form: the same with regular bijections in the place of homeomorphisms.

Notes on the statements. "Facet" is `PT4.Lock.FacetProj` (its set of names is a maximal proper face of w, `PT4Fin.IsFacet`). Every clause is for EVERY realization of v. Fields: SOME realization of the class has all coordinates in L, exactly if ALL coordinates of the point are in L, for every subfield L of ℝ. No cited theorem. The only hypothesis is `G1F`.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Marked faces exact: proof

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Module

namespace PT4.Hd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.GConv

/-! ## 2. Sharpness -/
/-- two rational points on a line -/
def Two : Set (Option Empty → ℝ) := Set.range (pts fun (_ : Fin 2) (n : Empty) => n.elim)

theorem two_basic : Basic Two := basic_points _ fun _ n => n.elim

theorem two_card : Nat.card Two = 2 := by
  rw [Two, ← Nat.card_congr (Equiv.ofInjective _ (pts_inj fun (_ : Fin 2) (n : Empty) => n.elim)), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem two_ne : Two.Nonempty := ⟨_, ⟨0, rfl⟩⟩

end PT4.Hd
