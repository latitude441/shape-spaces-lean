/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MarkedSym.Main
import Library.TwoPolygonsJoint.GlueTheorem
import Mathlib
import Library.DimSix.Main
import Library.Universal.Col
import Library.Restriction.Defs
import Library.Group.Aut
import Mathlib.Algebra.Polynomial.Roots
import Library.MirrorCompact.Main
import Library.SymmetryNoMirror.Defs
import Library.Group.AbsLift
import Library.Mirror.FinFold
import Library.FinitelyManyFacets.Main
import Library.FaceShapes.Face
import Library.MirrorNoncompact.Main
import Library.Polytopes.TwoMirrors
import Library.AllDims.Base
import Library.Restrict.Main
import Library.Restrict.Lin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Library.SymmetryNoMirror.Trivial
import Library.Classes.Model
import Library.Joint.Exist
import Library.Face.Pu
import Library.Classes.Uniqueness
import Library.Classes.Lattice
import Library.Polar.SpaceDc
import Library.PerClass.Core
import Library.Classes.Main
import Library.Universal.Main
import Library.Faces.Defs
import Library.PerClass.Copy
import Library.PerClass.Lay
import Library.Universal.Imp
import Library.RestrictNoNames.Wide
import Library.RestrictNoNames.Same
import Library.RestrictNoNames.Sym
import Library.RestrictNoNames.Free
import Library.SymmetryNoMirror.DoubleCells
import Library.PerClass.Ext
import Library.BasicSys.Any
import Mathlib.Topology.Instances.Matrix
import Library.FacetEveryType.HostDef
import Library.FacetK.Conf

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of step 4.e and of Lemma 4.1. Written from the Lean proof.

fix_facet. Let a symmetry t of the face lattice fix each vertex of a facet F. Then t takes each face in F to itself. It fixes a complete flag that ends with F and the whole polytope. A symmetry that keeps each face of a complete flag is the identity.

=== STATEMENTS
* fix_facet : A symmetry of the face lattice of a polytope that fixes each vertex of some facet is the identity.
-/

/-! # Kept polygon exact: facet fix

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G Matrix

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.Dm (EV Pol fct XV HF)

open PT4.Jc (CombJ RlzJ rrJ zfJ Tb)

open PT4.Du (Eqv Cht Dc)

open PT4Fin (hom IsFacet)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Kl

section

variable {ι φ : Type} [Fintype ι] [Fintype φ] {m : ℕ} {x : ι → EV (m + 1)} {h : φ → EV (m + 1)} {Q : ι → Fin m → ℝ}

/-- a symmetry that fixes each vertex of a facet is 1 -/
theorem fix_facet {v : ι → Fin m → ℝ} (hv : IsPolytope v) {A : Set ι} (hA : IsFacet v A) {t : Equiv.Perm ι} (ht : IsCombIso v v t) (fA : ∀ i ∈ A, t i = i) : t = 1 :=
  Equiv.ext fun i => PT4.Mk.fix_face (PT4.GConv.vf_empty v) (PT4.Mk.vertex_vf hv) ((PT4.Mk.aut_iff v t).1 ht) _ Set.univ A rfl (PT4.GConv.vf_univ _) (Set.image_univ_of_surjective t.surjective) ((PT4.Mk.facet_cov hv A).1 hA) fA i trivial

end

end PT4.Kl
