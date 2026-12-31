/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedSym.Main
public import Library.TwoPolygonsJoint.GlueTheorem
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Restriction.Defs
public import Library.Group.Aut
public import Mathlib.Algebra.Polynomial.Roots
public import Library.MirrorCompact.Main
public import Library.SymmetryNoMirror.Defs
public import Library.Group.AbsLift
public import Library.Mirror.FinFold
public import Library.FinitelyManyFacets.Main
public import Library.FaceShapes.Face
public import Library.MirrorNoncompact.Main
public import Library.Polytopes.TwoMirrors
public import Library.AllDims.Base
public import Library.Restrict.Main
public import Library.Restrict.Lin
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Library.SymmetryNoMirror.Trivial
public import Library.Classes.Model
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Lattice
public import Library.Polar.SpaceDc
public import Library.PerClass.Core
public import Library.Classes.Main
public import Library.Universal.Main
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp
public import Library.RestrictNoNames.Wide
public import Library.RestrictNoNames.Same
public import Library.RestrictNoNames.Sym
public import Library.RestrictNoNames.Free
public import Library.SymmetryNoMirror.DoubleCells
public import Library.PerClass.Ext
public import Library.BasicSys.Any
public import Mathlib.Topology.Instances.Matrix
public import Library.FacetEveryType.HostDef
public import Library.FacetK.Conf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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
