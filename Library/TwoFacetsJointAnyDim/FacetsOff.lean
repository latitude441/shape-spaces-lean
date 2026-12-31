/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.SlabTools

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The facets that do not contain a given point are connected across ridges, in every dimension.
Let p be the sum of all vertices; l_g(p) > 0 for all g. Let T be a facet with the greatest value of l_g(z)/l_g(p), and u the sum of the vertices on T, so l_T(u) = 0 and l_g(u) > 0 for g not T. For a facet f with l_f(z) > 0 take psi = z - eps u with a small eps > 0, so that l_f(psi) > 0. T is the only facet with the greatest value of l_g(psi)/l_g(p). If f is not T, then a neighbour of f has a greater value: else the vector l_f(psi) p - l_f(p) psi is zero at l_f and >= 0 at all neighbours of f, so it is >= 0 at all facets (`facet_cone`), also at T, a contradiction. The values go up, so l_g(psi) > 0 on the way, and l_g(z) >= l_g(psi). So f is connected to T; the same for f'.

Notes on the statements. Facets are the index type of the forms. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two facets joint any dim: facets off

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Finset

namespace PT4.Dd

open PT4.Dm PT4.Fp PT4.Jl

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

/-- an inner vector -/
theorem inner_vec (P : Pol x l) : ∃ p : EV m, ∀ f, 0 < l f ⬝ᵥ p := ⟨∑ v, x v, fun f => by
  obtain ⟨v, hv⟩ := P.nz f
  rw [dotProduct_sum]; exact Finset.sum_pos' (fun v _ => P.nn f v) ⟨v, mem_univ v, hv⟩⟩

end PT4.Dd
