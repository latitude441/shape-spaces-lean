/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Bipyramids

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

R4, second part (Lemma 11), and lemma 12: from a polygon to a constant body.
Midpoints: a gap of the k-th list is a weighted mean of the first gaps; the weight of each gap in the (n-1)-th list is at least 2^(1-n), and the first gaps are in (0, pi) with sum 2 pi; this gives both bounds. PolyPath: the normals of the polygon have angles t with t_0 in (-pi/2, pi/2). After the midpoint steps all gaps are at least d = 2 pi / 2^(n-1). The list is then moved to f_0 + the regular list along a segment in M steps, each second list shifted by a constant angle; the last body is the bipyramid over the regular list turned about the z-axis by f_0 (`tz`). The turn by f_0 is the product of 2^k turns by f_0 / 2^k, which are near 1 since f_0 is bounded.

Notes on the statements. The text uses compactness and polynomial approximation in Lemma 12; here the interpolated lists are themselves in the class, because cosine and sine of all dyadic parts of the gaps are. So the statement holds for each class FunCls, with no topology on S. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: polygon path

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology Real

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.GConv

theorem expl_cls {s : Type} (E H : Finset (MvPolynomial s ℚ)) : FunCls {f | Expl E H f} :=
  ⟨fun _ h => .con h, fun _ h _ h' => .add h h', fun _ h _ h' => .mul h h', fun _ h h' => .inv h h', fun _ h h' => .sqrt h h'⟩

end PT4.Jl
