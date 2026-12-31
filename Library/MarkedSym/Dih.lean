/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedSym.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The n >= 3 vertices of a polygon face have cyclic names, and the automorphisms that keep the face act on the names by the dihedral group.

Let K be a face of rank 3. A face of rank 1 is a vertex. A face of rank 2 has two vertices and each vertex of K is in two faces of rank 2 in K (`two` for the pairs {} < edge and vertex < K, and the second way up). So the graph of vertices and edges of K has the degree 2; it is connected by `conn`. Mathlib: a component of a finite graph of degree 2 is a cycle. A walk around the cycle gives the names in ZMod n with n = number of the vertices; the edges are the pairs {k, k+1}. An automorphism that keeps K permutes the names and keeps "neighbour". p(1) = p(0) + 1 gives p(k) = p(0) + k for all k, and p(1) = p(0) - 1 gives p(k) = p(0) - k. These are the 2n permutations of the dihedral group, and for n >= 3 they are different.

**Fidelity.** `DihedralGroup n` is the group of Mathlib (order 2n); `dact n` is its action on ZMod n: r i is k -> k + i, sr i is k -> - k - i.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Marked sym: dih

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Mk

open PT4.GConv (Vf rk vf_univ vf_of_nonneg zero_span rel_face rk_mono rk_lt face_rk_lt between cover diamond rk_empty)

variable {V E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E}

theorem rk_single (h0 : Vf x ∅) (i : V) : rk x {i} = 1 := by
  have h1 : rk x {i} ≤ 1 := by
    unfold rk
    rw [Set.image_singleton]
    exact (finrank_span_le_card ({x i} : Set E)).trans (by simp)
  have h2 := face_rk_lt h0 (K := {i}) (lt_of_le_of_ne (Set.empty_subset _) (Set.singleton_ne_empty i).symm)
  rw [rk_empty] at h2
  omega

end PT4.Mk
