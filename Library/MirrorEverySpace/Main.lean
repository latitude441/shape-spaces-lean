/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.SpacesNamelessDim.Step
import Library.MirrorEverySpace.Definitions
import Library.Universal.Normal
import Library.FacetFamilyNameless.Wide
import Library.FacetFamilyEveryType.Regdef
import Library.FacetFamilyEveryType.Good
import Library.FacetFamilyEveryType.Depth
import Library.FacetFamilyEveryType.Reghost
import Library.FacetFamilyEveryType.HostLemma
import Library.FacetEveryType.Glue
import Library.FacetFamilyEveryType.Forms
import Library.Restriction.Defs
import Library.FacetFamilyEveryType.Statereg
import Library.FacetLists.Two
import Library.RestrictNoNames.Free
import Library.Universal.Imp
import Library.FacetFamilyDim.Forms
import Library.Polytopes.FacetShapeSets
import Library.RestrictNoNames.Same
import Library.Classes.Model
import Library.Joint.Exist
import Library.Face.Pu
import Library.Classes.Uniqueness
import Library.Classes.Main
import Library.RestrictNoNames.Sym
import Library.Classes.Lattice
import Library.PerClass.Core
import Library.Universal.Main
import Mathlib
import Library.DimSix.Main
import Library.Universal.Col
import Library.Faces.Defs
import Library.PerClass.Copy
import Library.PerClass.Lay
import Library.Restrict.Main
import Library.RestrictNoNames.Wide
import Library.AllDims.Main
import Library.AllDims.Up
import Library.DimThree.Main
import Library.MirrorCompact.Main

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
