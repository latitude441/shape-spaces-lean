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

a function on the ridges of a polytope with values in Z/2 whose sum around each face of codimension three is 0 comes from a function on the facets.

It is said here for the facets of a face K itself, so no polar is needed.

1. `generic`: there is a point o in the open cone of K at which finitely many forms, each not 0 on K, are not 0. (Add small multiples of the vectors.)
2. `vis_conn` (visible facets are connected). Let F be a face and w in span F. A facet R of F is visible if phi_R(w) < 0. Let S be a property of the visible facets that goes over from R to R' if R meet R' is a facet of R. If S holds for one visible facet, it holds for all. Proof: take a generic o by 1 and tau_R = -phi_R(w)/phi_R(o); these numbers are different. Let R be visible and tau_R not the greatest one. The point y = w + tau_R o is in span R and violates an inequality that is valid on F. So it violates one facet inequality of R (`gen_rel`), for a facet e of R. The second facet R' of F above e has phi_R'(y) < 0, so R' is visible and tau_R' > tau_R. So from each R one comes to the facet with the greatest tau, by steps that keep S in both directions.
3. `coc`. Let t_F = phi_F(w)/phi_F(o), w generic, so that all t_F are different. Take the facets F of K in the order of t_F; chi is found on the facets before F. Put w' = w - t_F o; phi_F(w') = 0, so w' is in span F. For a facet R of F let N(R) be the second facet of K above R. N(R) is before F iff R is visible from w'. We want chi(F) = chi(N(R)) + c(R) for all visible R. By 2 it is enough to compare R1, R2 with e = R1 meet R2 a facet of both. Modulo span e, w' is a combination of two vectors of R1 and R2 with negative factors. So each facet H /= F of K above e has phi_H(w') < 0, so it is before F. Now count: sum over the ridges R above e of the sum of chi(H), H above R, H /= F, is 0, because each H is above exactly two of the R. For R not in F the inner sum is c(R); for R1, R2 it is chi(N(R1)), chi(N(R2)). The sum of c(R) is 0. So chi(N(R1)) + c(R1) = chi(N(R2)) + c(R2).

**Fidelity.** No polytope is named; for a polytope v use x = hom v. The sums are over all faces R with e in R, R in K, rk R + 2 = rk K.

LEMMA 5 (cocycles on the graph of a polytope). Let Q be a polytope of dimension >= 1 and m a function on its edges with values in Z/2 whose sum over the edges of each 2-face is 0. Then there is a function chi on the vertices with chi(u) + chi(v) = m(uv) for each edge uv. Proof. Let l be a linear function with different values at the vertices, v_1, v_2, .. the vertices in the order of l. Suppose that chi is found on V_v = { u : l(u) < l(v) }, for all edges between them; for v = v_1 there is nothing to do. We want chi(v) = chi(u) + m(uv) for every edge from v down to u in V_v. The edges at v are the vertices of the vertex figure Q/v, its edges are the 2-faces of Q at v, and "down" is an open half-space. The vertices of a polytope in an open half-space are connected by edges between them [from each one a path of edges goes down to the minimum of the linear function]. So it is enough to compare two down edges vu, vu' of one 2-face R. l has only one local maximum on the border of the polygon R, and both neighbours of v in R are lower than v, so v is this maximum. So the rest of the border of R is a path from u to u' in V_v, and the sum of m on it is chi(u) + chi(u'). The sum over R is 0, so m(uv) + chi(u) = m(u'v) + chi(u').

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Kept face: parity coc

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.Au

open PT4.GConv (Vf rk zero_span face_rk_lt diamond)

open PT4.Mk (Cov inter_face eq_of_rk coatom dec gen_rel two)

variable {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E}

theorem cov_iff {G K : Set V} (hG : Vf x G) (h : G ⊆ K) (hr : rk x G + 1 = rk x K) : Cov x G K := ⟨hG, lt_of_le_of_ne h (fun q => by rw [q] at hr; omega), hr⟩

end PT4.Au
