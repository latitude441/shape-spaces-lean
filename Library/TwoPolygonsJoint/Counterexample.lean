/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.QuaternionLift
public import Library.TwoPolygonsJoint.Frames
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

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A realized family whose frame map is not null-homotopic.
g is a triangle in the plane z = 0 of R^3, h(u, w) is the same triangle turned about the x-axis by the angle with the cosine u and the sine w; g is at the height 0, h at the height 1.
1. Pair, for each u^2 + w^2 = 1, also for w = 0, where the two triangles are in parallel planes: the hull of both triangles and of a big tetrahedron at the height 1/2 is a 4-polytope; the triangles are its faces at the heights 0 and 1, and each named face has a form.
2. The frame map is the rotation Rx(u, w) about the x-axis.
3. h has w = t^2, h' has w = v. At each point v = t^2 or v = -t^2. In the second case the reflection z -> -z of R^5 fixes g and takes h to h'. For t = 0 both are equal.
4. For w = t^2 >= 0 the angle is in the upper half circle, which contracts to (0, 1).
5. For w = v there are two paths in S from (1, 0, 0) to (-1, 0, 0) with t >= 0: v = t^2 and v = -t^2. The angle goes once round. By `lift` and `no_lift` the map is not null-homotopic for this choice of the frames, and by `frame_change` for no choice.
6. (g, h) is realized by `jointIfC` (S is compact), and (g, h') by `realized_same`.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: counterexample

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Topology unitInterval

namespace PT4.Jo

open PT4.Jc PT4.Jl PT4.Dm PT4.Fp PT4.Ari

open PT4Fin (Eh hom)

macro "fc" : tactic => `(tactic| (refine ⟨fun q => ?_, fun q => ?_⟩ <;> simp [PT4.Jc.fr3] at q <;> simp [pR, t3, Fin.sum_univ_four] <;> linarith))

section fam

variable {S : Type} [TopologicalSpace S] {u w : S → ℝ} (cu : Continuous u) (cw : Continuous w) (h : ∀ y, u y * u y + w y * w y = 1)

theorem cont_Rx {X : Type} [TopologicalSpace X] {u w : X → ℝ} (cu : Continuous u) (cw : Continuous w) : Continuous fun y => Rx (u y) (w y) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [continuous_const, continuous_const, continuous_const, continuous_const, cu, cw.neg, continuous_const, cw, cu]

noncomputable def rotM : C(S, SO3) := ⟨fun y => ⟨Rx (u y) (w y), Rx_mem (h y)⟩, Continuous.subtype_mk (cont_Rx cu cw) _⟩

end fam

/-- the two paths -/
noncomputable def cl1 (r : ℝ) : ℝ := max (-1) (min 1 r)

theorem cl1_sq (r : ℝ) : 0 ≤ 1 - cl1 r ^ 2 := by
  have a : -1 ≤ cl1 r := le_max_left _ _
  have b : cl1 r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  nlinarith

end PT4.Jo
