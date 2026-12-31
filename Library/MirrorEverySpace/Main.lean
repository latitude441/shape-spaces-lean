/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SpacesNamelessDim.Step
public import Library.MirrorEverySpace.Definitions
public import Library.Universal.Normal
public import Library.FacetFamilyNameless.Wide
public import Library.FacetFamilyEveryType.Regdef
public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetFamilyEveryType.Reghost
public import Library.FacetFamilyEveryType.HostLemma
public import Library.FacetEveryType.Glue
public import Library.FacetFamilyEveryType.Forms
public import Library.Restriction.Defs
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetLists.Two
public import Library.RestrictNoNames.Free
public import Library.Universal.Imp
public import Library.FacetFamilyDim.Forms
public import Library.Polytopes.FacetShapeSets
public import Library.RestrictNoNames.Same
public import Library.Classes.Model
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Main
public import Library.RestrictNoNames.Sym
public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Universal.Main
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Restrict.Main
public import Library.RestrictNoNames.Wide
public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.DimThree.Main
public import Library.MirrorCompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The space of the maps from the empty set to R has one point. It is given by no equation and no inequality, so it is a basic set.

=== STATEMENTS
* basic_pt : The space R^0, which has one point, is a basic set.
-/

/-! # Mirror every space

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.MirE

open PT4.G PT4.Syd

open PU6 (IsPolytope IsCombIso IsProjIso)

/-- one point is a basic set -/
theorem basic_pt : Basic (Set.univ : Set (Empty → ℝ)) := ⟨∅, ∅, by ext x; simp⟩

end PT4.MirE
