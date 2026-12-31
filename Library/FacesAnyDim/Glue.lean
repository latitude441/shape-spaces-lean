/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.FacetFamilyDim.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`glueAll : 3 <= D -> GlueThm D`: the glue theorem for families of (D+1)-polytopes with one lattice, for each D >= 3, without a hypothesis.

The glue in every dimension.
`glueThm` needs good tables, `goodTables` needs the host lemma in R^(D+2), and `famHost r` is the host lemma in R^(r+5); r = D - 3.

Notes on the statements. All three theorems are; this file only puts them together. No cited theorem.

=== STATEMENTS
* glueAll : The glue in every dimension. `glueAll : 3 <= D -> GlueThm D`: the glue theorem for families of (D+1)-polytopes with one lattice, for each D >= 3, without a hypothesis.
-/

/-! # Faces any dim: glue

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dd

open PT4.Jc

theorem glueAll (D : ℕ) (hD : 3 ≤ D) : GlueThm D := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact glueThm (by omega) (goodTables (by omega) (PT4.Fdm.W.famHost r))

end PT4.Dd
