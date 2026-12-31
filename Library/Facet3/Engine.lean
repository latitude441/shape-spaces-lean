/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Facet3.Host
public import Library.Facet3.Window

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

FROM LOCAL DATA TO THE POLYTOPE. Caps D_i with their own algebraic cells, and points y_j at which the vanishing caps have rank 4, give a projectively unique 4-polytope that has the points y_j, moved by integers (b,k), among its vertices; a form that is 0 at the y_j and > 0 at the cells gives a facet.
`window` puts the caps D_i into a rigid system with the centre (b,k); b, k, N1 - 2b, M1 - 2k are as large as we want. The move by (b,k) is a linear map mv of R x R^4 and a linear map mvd of the coefficient vectors, with T(mv p)(mvd e) = T(p)(e). So a moved cap D_i has at the moved point the value of D_i at y_j. All other sides and caps are > 0 at the moved points (x,X,z,Z), where X - x^2 > 1/4 and Z - z^2 > 1/4:
- a side between neighbours f, f' has the value (X - x^2) + (x-f)(x-f') >= (X - x^2) - 1/4, because the distance of neighbours is at most 1; the closing side has the value L x - X, and L >= 2 b + q makes it > 0 (`far`);
- an old cap w has the value w(x,z) + la (X - x^2) + mu (Z - z^2), and w(x,z) > 0 for all z >= k - q;
- a cap of C0 is > 0 at all integer cells (m,r) with m < N1, r < M1. Between two neighbours m, m+1 we have (x-c)^2 >= min((m-c)^2, (m+1-c)^2) - 1/4, so its value at the moved point is > 0 (`mean_pos`). A form f that is 0 at all y_j and > 0 at each real cell where no D_i is negative is, moved, 0 at the points and > 0 at the valid cells; the points span rank 4, so this is a facet (`PT4Fin.isFacet_iff`).

Notes on the statements. `Local` lists all hypotheses. `PT4Fin.IsFacet` (maximal proper face) and `PU6.IsPolytope`, `PU6.ProjectivelyUnique` are the definitions. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet 3: engine

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Lock

open PT4.Red hiding val aff

open Module PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off Good

theorem thL_one (p : Fin 4 → ℝ) (e : Fin 5 → ℝ) : thL (1, p) e = e 0 + p 0 * e 1 + p 1 * e 2 + p 2 * e 3 + p 3 * e 4 := by
  rw [thL_apply]
  simp only [Fin.sum_univ_four]
  show 1 * e 0 + (p 0 * e 1 + p 1 * e 2 + p 2 * e 3 + p 3 * e 4) = _
  ring

end PT4.Lock
