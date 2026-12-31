/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedSym.Dih
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the tools for Lemma 4.1. Written from the Lean proof.

These are short facts on the face lattice of a polytope, stated for the cone over the polytope and for the polytope. aut_iff: the set of the zeros of an affine function that is >= 0 at all vertices is the same as the set of the zeros of the corresponding linear form on the cone, so the two notions of a symmetry agree. facet_cov: a facet is a maximal proper face, so no face is strictly between it and the whole polytope. vertex_vf: a vertex of the polytope is a point where some affine function is 0 while it is positive at all other vertices.

=== STATEMENTS
* aut_iff : A permutation of the names is an automorphism of the face lattice of a polytope if and only if it is one of the cone over the polytope.
* vertex_vf : Each single name of a polytope is a face.
* facet_cov : A facet of a polytope is covered by the whole polytope in the order of the faces.
-/

/-! # Marked sym

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Mk

open PT4.GConv (Vf rk vf_univ face_rk_lt diamond isFace_vf vf_empty fac_sep rk_univ)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom IsFacet)

variable {V : Type} {d : ℕ}

theorem aut_iff (v : V → Fin d → ℝ) (s : V ≃ V) : IsCombIso v v s ↔ Aut (hom v) s :=
  forall_congr' fun Z => by rw [isFace_vf, isFace_vf]

theorem facet_cov [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) (Z : Set V) : IsFacet v Z ↔ Cov (hom v) Z Set.univ := by
  have := Fintype.ofFinite V
  have h : IsFacet v Z ↔ IsFace v Z ∧ rk (hom v) Z = d := PT4Fin.isFacet_iff v hv Z
  have hu := rk_univ hv
  rw [h, isFace_vf]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, lt_of_le_of_ne (Set.subset_univ _) (fun q => by rw [q] at b; omega), by omega⟩
  · rintro ⟨a, -, b⟩
    exact ⟨a, by omega⟩

theorem vertex_vf [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) (i : V) : Vf (hom v) {i} := (isFace_vf v _).1 (PT4Fin.face_vertex v hv.2 i)

end PT4.Mk
