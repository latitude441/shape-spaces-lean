/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`famHost (r)`: `FamHostR (r + 5)`.

Its hand proof is the part "HAND PROOF of `famHost`" of the comment below.

The host lemma for families in R^(r+5) and the end theorem in every dimension.
Let (h0; p0 + c(p0) h0) be a star; h0 is real. Take i with h0 i /= 0, u0 = e_i and h1 = e_i. The map b(p) e = p e - (p e i/h0 i)(h0 - h1) is a linear bijection with b(p + c h0) = b(p) + c h1, and (h1; b(p)) is the image of the star (h0; p) under a linear bijection (`back_iso`). So we look for good stars (h1; .) with h1 rational and the continuous function c' = c b^-1. `starVertR`: vertices, regular for a regular family. `winFactsR`: frame, pins and further vectors for this real star; `rat_frame` makes the frame rational. `parEx`: the numbers of the caps. `oneWin`: near b(p0) there is a point Q1 and rational further vectors such that for each P' near Q1 all stars near P' + c'(P') h1 have one window lattice and the strict conditions. For a family (h y; p y) near such a star the forms P y = b_{h y}(p y) are regular and near, so `hostFam` serves (h1; P y); the bijections are regular in y, so (h y; p y) is served (`FServedR.gl`). The box does not depend on S, N and the family. `famFacetAll`: `famFacet_of_host`.

Notes on the statements. No genericity, no cited theorem, no hypothesis.

=== STATEMENTS
* families_host : Let m = r + 5, r any natural number. Vectors and linear forms are lists of m real numbers; [g,z] is the sum of g_i z_i. The polytopes are given by their cones in R^m, so they have the dimension m - 1 >= 4 and the marked facet has the dimension m - 2 >= 3. CONE OF A POLYTOPE: finite lists of rays x_a and forms g_b such that (1) [g_b,x_a] >= 0 always; (2) some form is > 0 at every x_a; (3) each g_b is > 0 at some x_a; (4) every vector that is zero on all forms that are zero at x_a is a multiple of x_a; (5) every form that is zero at all rays on which g_b is zero is a multiple of g_b; (6) no x_a' with another name is a real multiple of x_a; (7) the same for the forms; (8) every z with all [g_b,z] >= 0 is a combination of the x_a with coefficients >= 0. STAR: a form h and a finite list of forms p_e such that (1) only z = 0 has [h,z] = 0 and all [p_e,z] = 0; (2) at every z not 0 with [h,z] = 0 and all [p_e,z] >= 0, the indexed list of h and those p_e that are zero at z is linearly independent; (3) for each e some z has [h,z] = 0, [p_e,z] = 0 and [p_e',z] > 0 for every other e'; (4) some u has [h,u] < 0 and all [p_e,u] > 0. In words: h = 0, p_e >= 0 is the cone over a SIMPLE (m-2)-polytope whose facets are exactly the p_e. LIST OF FACET FORMS of h, p_e and further forms f_k: -h (the marked facet), all p_e, all f_k. BASIC SET: the set S of all points of R^n, n finite, at which each of finitely many polynomials is 0 and each of finitely many further polynomials is > 0, all with rational coefficients. REGULAR: a real function on S that is ONE quotient a/b of two polynomials with rational coefficients, b without a zero on S. SERVED FAMILY: for a number N and forms h(y), p_e(y), y in S, there are finite sets U and K, rays x_u(y) (u in U), forms f_k(y) (k in K) and one table Z of facets against rays, U, K and Z the same for all y, such that (a) U has at least N members; (b) for each y the rays x_u(y) and the list -h(y), p_e(y), f_k(y) are the cone of a polytope; (c) for each y a facet form is zero at a ray exactly if Z says so; (d) for each y every f_k(y) is >= 0 on the cone h(y) = 0, p_e(y) >= 0; (e) if u is on the marked facet and u' is on every p_e-facet that u is on, then u' = u; (f) for each u there is a positive function c on S such that every coordinate of c(y) x_u(y) is regular; (g) for ANY vectors w_u in R^m and ANY forms t_k such that [t_k,w_u] >= 0 always, with value 0 exactly if Z says so for (f_k, u), there are a point y of S, an invertible linear map Psi of R^m and numbers c_u > 0 with w_u = c_u Psi(x_u(y)) for all u, and every subfield of R that has all coordinates of all w_u has all coordinates of this y. GOOD STAR: a star (h0, p0) for which there is ONE eps > 0 such that for every non-empty basic set S, every N, and all families h(y), p_e(y) on S with regular coordinates, each at distance < eps from the same coordinate of h0, p0_e for every y in S, the family is served for N. THEOREM. Let I be a finite set, h0 a form, p0 = (p0_e), e in I, a list of forms, and c a function that gives to each list p of forms one real number c_e(p) for each e. Suppose c is continuous at every p in some neighbourhood of p0, and h0 with the forms p0_e + c_e(p0) h0 is a star. Let G be the set of the lists p for which h0 with the forms p_e + c_e(p) h0 is a good star. Then p0 is in the closure of the interior of G: every neighbourhood of p0 contains a non-empty open set of lists p, all in G.
-/

/-! # Family: host

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fh

/-- Families of facets on an open set of stars arbitrarily near a given star, in R^m for every m = r + 5: the host lemma for regular families over basic sets. -/
theorem families_host : ∀ r : ℕ, PT4.Fdm.FamHostR (r + 5) := PT4.Fdm.W.famHost

end PT4.Fh
