/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceShapes.Face
public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Universal.Main
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Corollary D2, several disjoint faces with a joint condition, with no hypothesis.

"Only if": by G2_all the classes of v are the points of a non-empty basic set S and all marked faces of the class of y are regular in y. "If", d = 4: all types are polygons; this is g1_poly_reg. "If", d = m + 2 ≥ 5: let X be the image of S. Each face k has a regular family of polygons p_k, y in S, and a tower. The centre is a (d-1)-polytope with disjoint marked polygons whose joint shapes are exactly (p_k y)_k, y in S; its pyramid has each polygon in a flat facet. In each realization the centre gives one y for all polygons, and the tower k then gives the shape G_k y for the marked face k. For each y the centre and the towers have realizations with the shapes p_k y, so they can be glued. The marked faces are disjoint: tower k meets the rest only in the polygon k, and the polygons are disjoint.

Notes on the statements. J is any finite index set; the types g k : I k → ℝ^(j k), j k ≥ 2, are independent; d ≥ 4 and d ≥ j k + 2 for all k. `JShapes g v e` ⊆ Π_k M(g k) is the set of the lists of classes that occur in ONE realization, over all realizations of v. `JReg g X`: X is the image of a non-empty basic set over ℚ under a map that is regular over ℚ. `IsJ d g X`: X = JShapes g v e for some d-polytope v with pairwise disjoint marked faces e k of the types g k. For J with one element this is Theorem D.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Face shapes: joint

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.GConv

namespace PT4.Fd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

open PT4Fin (Eh hom IsFacet)

section defs

variable {J : Type} {I : J → Type} {j : J → ℕ}

/-- the lists of classes of the marked faces in one realization, for all realizations of v -/
def JShapes (g : ∀ k, I k → Fin (j k) → ℝ) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (e : ∀ k, I k → V) : Set (∀ k, Cls (g k)) :=
  {c | ∃ w : Real v, ∀ k, ∃ G : Real (g k), cl G = c k ∧ FaceAs G.1 w.1 (e k)}

end defs

end PT4.Fd
