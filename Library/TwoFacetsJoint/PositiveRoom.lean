/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJointAll.SmallFunctions
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoPolygonsJoint.Layerparts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
WITNESSES FOR R3 TO R7.
The triangle has vertices of length less than 1/2 and the bipyramid has inner radius at least 1/2, so with heights 0, 1, 2 the inequality of LayersE holds. The other hypotheses are finite checks with rational numbers.

Notes on the statements. Each witness is an application of the proved theorem, so Lean checks each hypothesis. No cited theorem.

=== STATEMENTS
* univ_cls : One lemma: the functions of one variable class on every set are a class of functions (`univ_cls`).
-/

/-! # Two facets joint: positive room

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.GConv PT4.Dm

theorem univ_cls (S : Type) : FunCls (Set.univ : Set (S → ℝ)) := ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

end PT4.Jl
