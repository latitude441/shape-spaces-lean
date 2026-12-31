/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.PairsReal
public import Library.Polar.Gen
public import Library.Facet3.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The polar of a type with k classes has k classes, and a vertex figure becomes a facet.
Let Q_1, .., Q_k be 4-polytopes with the vertex set V and one face lattice, Phi the set of the facets, x^i_v = T(1, Q_i v), h^i_f the facet forms. (x^i, h^i) is a cone with both descriptions, with the same zeros for all i. So is (h^i, x^i), and it gives a 4-polytope D_i with the vertex set Phi.
(1) The faces of D_i are the zero sets of the nonnegative combinations of the x^i_v, so all D_i have one face lattice.
(2) Two cones x, x' with the same zeros are equivalent (`Eqv`: a linear map up to positive factors) if and only if h, h' are (transposed inverse). So D_i, D_j are not equivalent for i /= j.
(3) Let w realize the lattice of D_i. The facets of w are numbered by V; their forms x' and the vectors of w are a cone with the zeros of D_i. The polar of w is a polytope with the lattice of Q_i, so it is equivalent to exactly one Q_j, and w is equivalent to exactly D_j.
(4) Let q0 be a vertex and let the facets at q0 be the zero sets Zs j of forms psi(1, F_j), psi linear and injective, for each i. The set of the vertices Zs j of D_i is the facet that belongs to q0; the vector of Zs j is a positive multiple of psi(1, F_j). So the facet is a projective image of F.

Notes on the statements. The polytopes F may depend on the class i. IsPolytope, IsCombIso, IsProjIso, IsFacet as; No cited theorem, no table.

=== STATEMENTS
* Eqv : Words. E5 = R^5; its forms are the linear maps to R. A cone is given by vectors that span R^5, on which some form is positive, such that no vector is a nonnegative combination of the others; such a cone is a 4-polytope up to projective maps. `Pol x h`: the vectors x and the facet forms h are the two descriptions of one cone. Two lists x, x' of vectors with the same names are EQUIVALENT (`Eqv`) if an invertible linear map carries each x_v to a positive multiple of x'_v.
-/

/-! # Facet k: polar

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fk

export PT4.Fv (E5)

end PT4.Fk

open Module Matrix

namespace PT4.Fk

open PT4Fin PT4.Fv PT4.Sm2

/-- the vectors x' are a linear image of the vectors x, up to positive factors -/
def Eqv {ι : Type} (x x' : ι → E5) : Prop := ∃ (g : E5 ≃ₗ[ℝ] E5) (k : ι → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i)

end PT4.Fk
