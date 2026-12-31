/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.OnlyIf
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoPolygonsJoint.Truncation
public import Library.TwoPolygonsJoint.Layerparts
public import Library.TwoPolygonsJoint.Defs
public import Library.Restrict.Main
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points
public import Library.TwoPolygonsJoint.PolygonPath
public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoPolygonsJointAll.LayerFamily
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoPolygonsJointAll.CompactSame
public import Library.TwoPolygonsJoint.Counterexample
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Tests of the statement for every S on sets that are not compact, and a control.
Star: the explicit frame map M and H(t, y) = M(p + t (y - p)); the graph of H is definable by substitution. Cylinder: a null-homotopy would give one on the circle, against `lift` and `no_lift`. The model has the angle (p, q^2), which is in the upper half circle; w = q|q| is q^2 or -q^2, and the reflection of the third coordinate changes the sign. Control: `not_same_family`.

Notes on the statements. No cited theorem.

=== STATEMENTS
* ci_compact, circle_not : The circle is compact, and the loop of rotations by one full turn is not homotopic to a constant in SO(3) (`ci_compact`, `circle_not`).
-/

/-! # Two facets joint: turn loop

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Topology unitInterval

namespace PT4.Jo

open PT4.Jc

open PT4.Jl PT4.Dm PT4.Fp PT4.Ari

open PT4.Jk (ExplI explI_cls bc_iff expl_sa HCls)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-! ## 2. One full turn on the line -/
/-! ## 3. A circle times a line -/
abbrev Ci : Type := {x : ℝ × ℝ // x.1 * x.1 + x.2 * x.2 = 1}

theorem ci_compact : CompactSpace Ci := by
  refine isCompact_iff_compactSpace.1 ((isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun x hx => ?_)
  have hx : x.1 * x.1 + x.2 * x.2 = 1 := hx
  exact ⟨⟨by nlinarith [mul_self_nonneg x.2], by nlinarith [mul_self_nonneg x.1]⟩, ⟨by nlinarith [mul_self_nonneg x.2], by nlinarith [mul_self_nonneg x.1]⟩⟩

/-- the full turn round a circle is not null-homotopic -/
theorem circle_not : ¬ (rotM (S := Ci) (u := fun x => x.1.1) (w := fun x => x.1.2) (by fun_prop) (by fun_prop) fun x => x.2).Nullhomotopic := fun N => by
  have := ci_compact
  obtain ⟨q, cq, hq⟩ := lift _ N
  have c1 : cl1 1 = 1 := by simp [cl1]
  have c2 : cl1 (-1) = -1 := by simp [cl1]
  have cc : Continuous cl1 := continuous_const.max (continuous_const.min continuous_id)
  have cs : Continuous fun r => Real.sqrt (1 - cl1 r ^ 2) := (continuous_const.sub (cc.pow 2)).sqrt
  have on : ∀ r, cl1 r * cl1 r + Real.sqrt (1 - cl1 r ^ 2) * Real.sqrt (1 - cl1 r ^ 2) = 1 := fun r => by rw [Real.mul_self_sqrt (cl1_sq r)]; ring
  let P : ℝ → Ci := fun r => ⟨(cl1 r, Real.sqrt (1 - cl1 r ^ 2)), on r⟩
  let P' : ℝ → Ci := fun r => ⟨(cl1 r, -Real.sqrt (1 - cl1 r ^ 2)), by have := on r; show cl1 r * cl1 r + -Real.sqrt (1 - cl1 r ^ 2) * -Real.sqrt (1 - cl1 r ^ 2) = 1; linarith⟩
  have hP : Continuous P := Continuous.subtype_mk (cc.prodMk cs) _
  have hP' : Continuous P' := Continuous.subtype_mk (cc.prodMk cs.neg) _
  refine no_lift cq (fun y => (hq y).1) (u := fun y : Ci => y.1.1) (w := fun y : Ci => y.1.2) (fun y => (hq y).2) hP hP' (fun r _ => ⟨Real.sqrt_nonneg _, neg_nonpos.2 (Real.sqrt_nonneg _)⟩) ?_ ?_ c1 c2
  · refine Subtype.ext ?_; simp [P, P', c1]
  · refine Subtype.ext ?_; simp [P, P', c2]

end PT4.Jo
