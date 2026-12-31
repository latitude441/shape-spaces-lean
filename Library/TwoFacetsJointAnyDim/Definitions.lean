/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Exact
public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE STATEMENT of Theorem C1 (two disjoint marked facets in joint position, every d = D + 1 >= 4), with the frame map of a flag.

Notes on the statements. TheoremC1 D: for EVERY non-empty basic S and regular families g, g' of two D-polytopes in R^(D+2) (cones) with constant face lists, which at each y are two disjoint facets of some (D+1)-polytope in joint position (`IsSys`), the family is realized (`RealizedF`: one type of (D+1)-polytopes, class space a model of S, in EVERY realization the joint class) if and only if there are regular forms l1, l2 and flags such that the frame map is joined to ONE constant matrix by a continuous homotopy in GL_D. The d = 4 row asks in addition for a homotopy with semialgebraic graphs for a non-compact S;

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two facets joint any dim: definitions

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

namespace PT4.Dma.C1

open PT4.Ari PT4.Fp PT4.Dm

open PT4Fin (Eh hom)

variable {D : ℕ}

/-- Z is a face of the list g: the zero set of a form that is >= 0 on g -/
def Fc {m : ℕ} {V : Type} (g : V → EV m) (Z : Set V) : Prop := ∃ q : EV m, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-! ## The missing parts, as statements (none is claimed) -/
/-- the vertex of R^(D+1) in R^(D+2) -/
def ve (p : Fin (D + 1) → ℝ) : EV (D + 2) := Fin.cons 1 p

end PT4.Dma.C1
