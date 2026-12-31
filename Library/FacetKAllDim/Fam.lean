/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetKAllDim.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

a family of bases with a window gives one lattice, one class for each member, and one forced facet.

Q_s is the d-polytope whose vertex vectors are the list LL_s = sides and caps of the base B_s, p_j = s_j, q_j = 1 - s_j, and L; the list L is the same for all s.
(R) psi(a) <= 0: the bases s and s' have the same signs and zeros at psi (`right`), and the rest of the two lists is equal; so phi works for s'.
(L) psi(a) > 0: a function that is positive at all left cells is positive at psi (`left`); L is positive at the left cells for each corner of the cube, so for each point of the cube (take the corner of the negative coefficients); so phi is positive on L. By `lat` there is psi' for s' with the zeros of psi. If psi'(a) >= 0, then L is positive there also, and psi' with the numbers t_j psi'(1)/psi(1) has the zeros of phi. If psi'(a) < 0, then by (R) psi' is also a form for s with the same zeros. The combination -psi'(a) psi + psi(a) psi' is a form for s with the same zeros, and it is 0 at a. By `right` it is a form for s' with these zeros, and by `left` L is positive there.
`fam_end`. Classes: a projective map from Q_s to Q_s' gives a linear map of FF with positive factors on the base vectors, against `ne`. Let w be a realization of Q_s. Its facet forms are a system for B_s. By `plane` and `rig` the forms on the plane of the base are those of B_s' for one s'. The polytope w is a realization of Q_s' also, and the cells of OK have the same zero sets for s and s'. So `lockK` for s' gives the linear map from Q_s' to w. The facet at q0 has the names l(e i) for each s, and the map carries it.

Put d = r + 4. Let FF be the space of the functions a0 + a1 x + a2 X + a3 z + a4 Z, and FF_r = FF + R s_1 + .. + R s_r. A cell (t,c) of a base gives the form A(t,c): the value at (x_t, x_t^2, z_c, z_c^2). Step 3, one lattice. Let Q_s be the d-polytope with the vertex vectors LL_s = B_s, p_j = s_j, q_j = 1 - s_j, L. A face is the zero set of a form phi >= 0 on LL_s. Let psi be its part on FF. If psi = 0, then phi = 0. Otherwise psi is a positive multiple of a point (p,q) of the product of the two polygons, and phi is this point with a point sigma of the cube. Cut the column polygon by the chord from the vertex n0 - 1 to the last vertex. Let a be the linear function of the chord.
Right (a <= 0): p lies in the polygon of the common vertices n0 - 1, .., last. A side i < n0 - 2 is positive there for all s; all other sides and the closing side are common; caps by (e). So phi serves for s'. Left (a > 0): p lies in the polygon of the vertices 0, .., n0 - 1, last. So all of L is positive at (p,q;sigma). If (p',q') is on the left, L is positive at (p',q';sigma), and this is the form for s'. If it is on the right, it is also a point for s, with the same zeros. The segment from (p,q) to (p',q') has the same zeros at each point, because both ends have them. It meets the chord. The chord point is a point for s' (right part), and L is positive there (left part). Step 4, one base at a time. In the proof of the Host Lemma the rigidity of the base is used at one place: it gives the linear map from FF onto the plane VV + UU. So the lemma and the lock hold for a base that is not rigid, if this map is given for the system at hand (`RigFor`). Step 5, the classes. Let w be a realization of Q_s. Its facets give a system for B_s. The plane VV + UU of this system has dimension 5 and depends on the vectors only. By (c) the forms on it are those of B_s' for one s'. By Step 3 the polytope w is also a realization of Q_s', and by (b) the zero sets at the cells of OK are the same. So the lock for s' gives a linear map from the vectors of Q_s' to positive multiples of the vectors of w. Two members are not equivalent by (d), so s' is the only one. The facet at the point q0 has the names of the first caps for each s, and the map carries it to the facet of w with the same names.

(6.2) VERTICES. Q(C) has an interior point: a point near q0 in the interior of GA. The elements of LL that are 0 at: a fibre point at a corner, cell (t,c), level eps: v_(t-1), v_t, u_(c-1), u_c, and p_j (eps_j = 0) or q_j (eps_j = 1), rank d, and some caps;   a fibre pin: rank d by (P1);   a pin: rank d by (5.1). So all of them are vertices of Q(C). Each element of LL is the only common zero of the T(y), y a vertex of Q(C) different from the points q0 of the flowers: v_t: the cells of OK in the columns t, t+1 at all corners. At the level 0 an element f + b.s in the kernel has f constant plus a function of (x,X) [three rows], so f in R v_t; the levels e_j give b = 0. u_c: the same.   p_j: all (sg,eps), sg in OK, eps_j = 0: f = 0, and b_i = 0 for i /= j. q_j = 1 - p_j: the same with eps_j = 1. c in C_T: its rim cells in OK, all corners. Y^- (and Y^0 for r = 0), petals, linking caps: the rim cells. Y^i: its fibre pins.   c in LA: its pins. No two elements of LL are proportional: all are >= 0 on Q(C), so the factor would be positive and the zeros in Q(C) equal. v, u, p, q are different, and they do not contain both X and Z; the caps in C2 do. c in LA is positive at the rim cells of all Y^-, at the fibre pins and at the rim cells of the petals and linking caps [for c, c' in LA: the pins of c]. Y^- , Y^i, petals and linking caps are told apart by the rim cells of Y^-, of the petals and of the linking caps, and by the fibre pins. C_T is positive at all chosen points. [C_T against v, u, p, q: a cap of C_T is negative at some cell; it is a sum of two functions that are both not constant.] So P = P(C) is a d-polytope with the vertex vectors LL, by (1.3). This also shows (d).
(6.3) THE FACETS q0, q_R. At q0 exactly the w_f are 0: w'_R(q0) = 1, the Y are positive there by the choice of K', the petals and the linking caps by their discs. The w_f have rank d. So T(q0) gives a facet with the vertices w_f = de^2 J(f), and T(q0) o J = h. At q_R exactly the w_f, f in R, and w'_R are 0, rank (d-1) + 1. So T(q_R) gives a facet; it has exactly the vertices J(R) in common with the first one, so it is the second facet at this ridge, and T(q_R) o J = g_R. This is (a), (b). (6.4) LOCKED. Let a GG-system be given, GG = all facets except those of the points q0 of the flowers. The Host Lemma [(C1), (C2) hold] gives Phi with the right values at v, u, p, q, C_T and with F(sg,eps) o Phi in R_{>0} T(sg,eps) for all valid fibre points at corners. By (3.2) Phi(w) is a positive multiple of w* for w = Y^-, the petals and the linking caps (and Y^0 for r = 0). At a fibre pin ph the form F of the system kills the partners of v, v', u, u', W_1, .., W_r. So F o Phi is a multiple of T(ph) by (P1), and it is a positive one [some v_t is positive at ph, and its partner too]. So Phi^(-1)(Y^i*) is killed by the forms T(ph) of the d fibre pins of Y^i, so it is a multiple of Y^i by (5.6), and a positive one [a cell where both are positive]. At a pin y the form F kills the partners of v, v', Y^-, Y^0, .., Y^r. So F o Phi is a positive multiple of T(y) by (5.1). So for c in LA the vector Phi^(-1)(c*) is killed by the forms of the d pins of c, and it is a positive multiple of c. So Phi(x) is in R_{>0} x* for all x in LL. This is (c) for the set of all N facets, so also for each subset: a system with more forms is also a system with fewer forms.

Notes on the statements. `WinFam` is a list of hypotheses on the bases, proved for a family with k members; `EndK` is the list of `EndData` without the neighbours of the facet, for one base. `fam_end` speaks of EVERY realization w with any names sigma. No cited theorem.

=== STATEMENTS
* bv : Words (the polar side). d = r + 4. F5 = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = F5 x R^r, the last r numbers are the coefficients of s_1, .., s_r. A base (`Base`) is a system of two polygons (side functions v_i, i in Z/n, and u_i, i in Z/m), finitely many caps in F5, and a form B.A t c on F5 for each cell (t,c); some cells are in OK. L is a finite list of further elements of FF r. The list LL of B and L: the sides, the caps, s_j, 1 - s_j, and L. `WinFam B lf a`: a list of conditions on a family of bases B_s (s in any index set) with common names: each is `GoodK`; the cells of OK and the zeros of the sides and caps at all cells are the same for all s; the forms that are >= 0 on the vectors of B_s and on those of B_s' have the same zero sets; B_s and B_s' have the same signs and zeros at a form that is <= 0 at the element a (right of the chord); an element that is positive at the cells of the columns lf is positive at each form that is >= 0 at a (left of the chord); each system of dimension 5 for B_s has the forms of one B_s'; and for s /= s' no linear map carries the vectors of B_s to positive multiples of those of B_s'. It is a hypothesis in this file.
-/

/-! # Facet k all dim: fam

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.K

open PT4.Dim

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (IsFacet)

open PT4.G (FaceAs)

/-! ## 1. The family of the bases -/
/-- the vectors of the base, with one name type -/
def bv {n m : ℕ} {κ : Type} (B : Base n m κ) : ZMod n ⊕ ZMod m ⊕ κ → F5
  | .inl i => B.v i
  | .inr (.inl i) => B.u i
  | .inr (.inr k) => B.cap k

section

variable {S : Type} {n m r : ℕ} {κ Λ : Type} {B : S → Base n m κ} {lf : ZMod n → Prop} {a : F5} {L : Λ → FF r}

theorem dual_split (φ : Dual ℝ (FF r)) (e : F5) (w : Fin r → ℝ) : φ (e, w) = φ (e, 0) + ∑ j, w j * φ (0, Pi.single j 1) := by
  have : ((e, w) : FF r) = (e, 0) + ∑ j, w j • ((0, Pi.single j 1) : FF r) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [this, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

end

end PT4.Dim.K
