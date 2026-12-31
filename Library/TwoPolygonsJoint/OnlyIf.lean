/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.EndFrames
public import Library.TwoPolygonsJoint.MarkedFlag
public import Library.Restrict.Main
public import Library.TwoPolygonsJoint.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

(A2), the half "only if" (R13): `jointOnlyIf : PT4.Jc.JointOnlyIf`.
1. Class space: `G2_all` for no marked face gives the basic set S, a homeomorphism, and a section W with regular coordinates. x_v = (1, W_v) in R^5.
2. Each point gives a pair, so continuous forms l1, l2, centres c1, c2, and with `pair_ref` the frames B1, B2 and M = B1 B2^-1.
3. `end_flag` at F1 and at F2 gives flags f, f'. Their frames are in the relation Rel (`flags_rel`). `side` moves them, at all times with one common last column, to the frames (v_0, v_1, c1, a v_2, c1 + c2) and (v'_0, v'_1, c2, b v'_2, c1 + c2). So these are in the relation Rel (`move`, two times).
4. v'_k = the sum of M_jk v_j, and c2 = -c1 + (c1 + c2). So the matrix between them is Cm M a b, and `null_core` gives that M is null-homotopic.

Notes on the statements. The statement is `PT4.Jc.JointOnlyIf` as it stands (line 81). `null_frame` is the topological half for any space S of parameters and any continuous family of realizations of one 4-polytope. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: only if

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval Module

namespace PT4.Jo

open PT4.GConv (Vf rk isFace_vf vf_empty rk_univ)

open PT4.Au (Fl)

open PT4.Jc PT4.Jl PT4.Dm PT4.Fp

open PT4Fin (Eh hom)

variable {S : Type} [TopologicalSpace S]

variable {V : Type} [Fintype V]

theorem vf_lin (J : Eh 4 ≃ₗ[ℝ] EV 5) (x : V → Eh 4) (Z : Set V) : Vf (fun v => J (x v)) Z ↔ Vf x Z :=
  ⟨fun ⟨f, a, b⟩ => ⟨f.comp J.toLinearMap, a, b⟩, fun ⟨f, a, b⟩ => ⟨f.comp J.symm.toLinearMap, fun i hi => by simpa using a i hi, fun i hi => by simpa using b i hi⟩⟩

end PT4.Jo
