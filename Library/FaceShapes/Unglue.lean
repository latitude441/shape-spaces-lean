/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Base
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A list of vectors that has the faces of v which do not contain the facet Φ, and in which Φ has rank at most d, has all faces of v.

=== STATEMENTS
* facet_vf : Let v be an (r+1)-polytope with a facet F. A family of vectors in dimension r + 2 that has all faces of v which do not contain F, and in which F has rank at most r + 1, has exactly the faces of v and spans the space. A set of vertices of a d-polytope is a facet exactly if it is a face of rank d (`facet_vf`).
-/

/-! # Face shapes: unglue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.GConv

namespace PT4.Fd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

open PT4Fin (Eh hom IsFacet)

theorem facet_vf {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (Z : Set V) : IsFacet v Z ↔ Vf (hom v) Z ∧ rk (hom v) Z = d := by
  have := Fintype.ofFinite V
  exact (PT4Fin.isFacet_iff v hv Z).trans (and_congr (isFace_vf v Z) Iff.rfl)

end PT4.Fd
