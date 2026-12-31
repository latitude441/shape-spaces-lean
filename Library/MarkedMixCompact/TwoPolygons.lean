/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs
public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.WhichLists
public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.FullTurn
public import Library.FacetsJointOnlyIf.Sphere
public import Library.TwoPolygonsJointAll.CompactSame
public import Library.FacetsJointCompact.CaseTwo

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Two polygons, the converse: the condition `NMixA` gives frame data with a null-homotopic frame map.

Take the forms of `NMixA` and as c1, c2 the centres; `frames` gives B1, B2, M. In the basis r of `NMixA` the partial frames are A_1(y), A_2(y), joined to constants. (1) Complete both to 4 x 4 matrices F_1, F_2 with the vectors of minors, with the signs + and -; the first columns are never positive multiples, so `rt` (F_1^-1 F_2) is a path in GL_3 that starts at a constant.
(2) Let C(y) be the matrix of z -> (l1 z, B1 z) in the basis r, and C'(y) that of (l1 z, B2 z). So C = [1, M] C', and F_1^-1 F_2 = (C F_1)^-1 [1, M] (C' F_2). By `side4` C F_1 and C' F_2 are joined to constants that depend on the sign s of det C' only; at the end `rt` is T^-1 M T with T = T_s. (3) `one_const`: T_(-1) = - T_1 times a rotation by pi, so M itself is joined to ONE constant. (4) `so3_of`: from GL_3 to SO(3).

Notes on the statements. The hypotheses on L (the empty set, the vertices and the edges {i, i + 1} are in the list) hold for each face list of a polygon in cyclic order. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Marked mix compact: two polygons

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.Jc

open PT4.Jl PT4.Dm PT4.Fp PT4.Jf PT4.Mf

theorem bc_ct {S : Type} [TopologicalSpace S] : bc {f : I × S → ℝ | Continuous f} = {f : S → ℝ | Continuous f} :=
  Set.ext fun f => ⟨fun h => by
    have k : Continuous fun z : I × S => f z.2 := h
    exact k.comp (continuous_const.prodMk continuous_id : Continuous fun y : S => ((0 : I), y)), fun h => Continuous.comp h continuous_snd⟩

end PT4.Jk
