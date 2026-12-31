/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Facet3.Local

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THEOREM (L1). Each 3-polytope F with real algebraic vertices is, up to a projective map, a facet of a projectively unique 4-polytope P; and the facet with the same labels of EVERY realization of P is projectively equivalent to F, vertex by vertex.
`exists_data` gives the numbers, `localData` the hypotheses of the engine, and `sep_pos` the facet form c = U + B (T + 4 t): it is 0 at all y_j and > 0 at all valid cells. `engine` gives P, whose vertices are the valid cells of a rigid system and the points y_j, moved by (b,k); the points y_j are the vertices of a facet. The map F_j -> y_j = (-2 + rho F_j1, 6 + rho F_j2, N rho F_j0, N^2 B (2 - rho (F_j2 + 4 F_j1))) and the move are injective linear maps on the homogeneous coordinates. Let w be any realization of the face lattice of P, by the bijection s. P is projectively unique, so a linear isomorphism carries (1, v_i) to a positive multiple of (1, w(s i)). The composition is the map phi of the claim. An isomorphism of the face lattices carries a maximal proper face to a maximal proper face (`facet_iso`).

3. The hand proof, as Lean uses it.

(0)

WORDS. A point p = (x,X,z,Z) of R^4 is the form T(p)(e) = e0 + x e1 + X e2 + z e3 + Z e4 on R^5 (`thL`). A cell (x,z) is the point (x,x^2,z,z^2). A cap is w(x,z) = la (x-c)^2 + mu (z-d)^2 - rho with la, mu > 0; its value at p is w(x,z) + la (X-x^2) + mu (Z-z^2) (`lin`).

(1) THE STEP OF THEOREM R FOR ANY SPACE. Let E be a 5-dimensional space with vectors G_v (v = sides and caps) and forms F_c (c = valid cells) that have the signs and the zeros of the system. Then a linear isomorphism of E and R^5 carries each F_c to a positive multiple of T(c). [This is the proof of `projUnique` up to its last step, there written for E = R x R^4 and the vertex vectors of a realization; the text is repeated because that unit does not give the step as a theorem.]

Let y_j be finitely many points with x^2 < X, z^2 <= Z at which no side and no cap is negative, some is positive, and the vanishing ones have rank 4 (`Good`). Then the valid cells and the y_j are the vertices of a 4-polytope P. Convex position: a cell (a,b) is the only zero of (X-x^2) + (x-a)^2 + (Z-z^2) + (z-b)^2; y_j is the only zero of the sum of the caps and sides that are 0 at y_j. Dimension: a vector of R^5 on which all valid cells are 0 is a multiple of a side and of a cap, so it is 0. Lock: let x_i be vectors of a 5-dimensional space V and G_v forms on V (v = sides and caps ONLY) with the signs and the zeros of P. Use (1) in E = V*, with F_c = evaluation at x_c. The image of G_v is 0 at the cells of v, so it is a positive multiple of v; the evaluation at x_j is 0 at the v that are 0 at y_j, so by rank 4 it is a positive multiple of T(y_j). Dualize: one linear isomorphism carries each (1,p_i) to a positive multiple of x_i. A realization of the face lattice of P gives such a system, so P is projectively unique. The facet F is not used here: P is locked also outside F.

(3) HOST WITH A WINDOW. Let D_i be finitely many caps, each with finitely many cells (t,m), t algebraic, m an integer, at which D_i = 0 and no D_j < 0 and which determine D_i up to a factor; no two D_i proportional. Then there are integers b, k and a rigid system whose caps are the D_i moved by (b,k) and further caps that are > 0 at all (x,z) with z >= k - q; b, k, N1 - 2b, M1 - 2k are as large as one wants. The columns b + t come from `columns`, whose caps have their discs in rows below the window; there all moved D_i are > 0, so (I3), (I4) of the old caps stay true.

(4) THE ENGINE. Move the points y_j with the caps; the value of a moved D_i at a moved point does not change. All other sides and caps are > 0 at the moved points if X - x^2 > 1/4 and Z - z^2 > 1/4: a side between neighbours f, f' has the value (X-x^2) + (x-f)(x-f') and f' - f <= 1; the closing sides are > 0 because N1 >= 2b + q, M1 >= 2k + q; the caps of the integer host are > 0 at all integer cells with m < N1, r < M1, and between two integers (x-c)^2 >= min - 1/4. A form f that is 0 at all y_j and > 0 at each real cell where no D_i is negative gives a face with exactly the vertices y_j; it has rank 4, so it is a facet.

(5) THE NUMBERS. Let n(s,d) = (-2s, (s^2-1)/2 + 3d, d). At a vertex v_j of F take w with w.(v_k - v_j) > 0 for all k /= j and w0 /= 0, q = w1 - 3 w2, r = sqrt(q^2 + w0^2/4) - q > 0, s = -w0/(2r), d = w2/r: then r n(s,d) = w. So an open set of pairs (s,d) has n(s,d).(v_k - v_j) > 0 for all k /= j. Take four rational pairs there, three with the same d, the fourth with another d. By the theorem of Hall all numbers s, for all vertices together, can be different, and different from 0, 3, -3, 2, -2. Take five further triples (s,g,d) = (0,-3/4,0), (3,3,0), (-3,3,0), (2,4,1), (-2,4,1). Q bounds all numbers, c <= 1 is a lower bound for all (s_i - s_i')^2; rho <= c/(100 Q), B >= 32 Q/c, N >= 64 Q/c, all N s_i integers.

(6) THE LOCAL DATA. With u = z/N the cap i is N^2 [ (4B+g) t + (B+d) t^2 - K + (u-s)^2 ], K = 1 + rho n(s,d).v_j for a cap at v_j, K = 1 for the five; the point of v_j is (t,T) = (-2 + rho v1, 6 + rho v2), (u,U) = (rho v0, B(2 - rho(v2 + 4 v1))). The value of a cap at v_j' at the point of v_j is N^2 rho n(s,d).(v_j - v_j'); the five have the values N^2 (1/2, 2, 2, 1, 1) up to an error < N^2/4. Own cells of cap i: rows N s_i + m, m = 0, 1, -1, 2, t = the positive root; t is algebraic; there each other cap is > 0, because (s_i - s_j)^2 >= c is larger than all errors; the four cells determine the cap. Rank 4: a form that is 0 on the four caps at v_j gives a0 + a1 s + a2 s^2 + a3 d = 0 at the four pairs, so all a are 0, and the form is a multiple of T(y_j). The facet form c = U + B(T + 4t) is 0 at all y_j. At a cell with c <= 0 we have -4 <= t <= 0, and there one of the five is < 0: (0,-3/4,0) for t in [-1,0], (+-3,3,0) for t in [-4,-3], (+-2,4,1) for t in (-3,-1).

(7) THE END. F_j -> y_j and the move are injective linear maps of the homogeneous coordinates; projective uniqueness gives the last linear isomorphism. An isomorphism of the face lattices carries a maximal proper face to a maximal proper face (`facet_iso`).

Notes on the statements. "3-polytope with real algebraic vertices": `PU6.IsPolytope F` for F : i -> R^3 (the points F i are the vertices, each listed once, and span the space), with each coordinate algebraic over Q. "Projectively unique 4-polytope": `PU6.IsPolytope v` and `PU6.ProjectivelyUnique v` for v : V -> R^4, V finite. "For every realization": every finite list w of points with `PU6.IsPolytope w` and every bijection s that is an isomorphism of the face lattices (`PU6.IsCombIso v w s`). "The facet is projectively equivalent to F": `FacetProj F w (s o e)`: the points w (s (e i)) are the vertices of a facet of w (`PT4Fin.IsFacet`, maximal proper face), each listed once, and an injective linear map R^4 -> R^5 carries (1, F i) to a positive multiple of (1, w (s (e i))). This is the form of the 2-face theorem, with "facet" in place of "2-face". With w = v and s the identity this is the statement on P itself. The converse (a facet of a projectively unique 4-polytope has, up to a projective map, algebraic vertices) is not in this file. No cited theorem beyond Mathlib. The only finite table is the one of five caps, the same for every F.

=== STATEMENTS
* facet_iso : An isomorphism of the face lattices carries facets to facets
-/

/-! # Facet 3

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Lock

open PT4.Red hiding val aff

open Module PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off Good

/-- an isomorphism of the face lattices carries facets to facets -/
theorem facet_iso {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ} (h : PU6.IsCombIso v w σ) {Z : Set ι}
    (hZ : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet w (σ '' Z) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨(h Z).1 h1, fun e => h2 ?_, fun Z' hZ' hs => ?_⟩
  · have e' : σ '' Z = σ '' Set.univ := by rw [e, Set.image_univ, σ.surjective.range_eq]
    exact σ.injective.image_injective e'
  · have e : σ '' (σ ⁻¹' Z') = Z' := Set.image_preimage_eq _ σ.surjective
    rw [← e] at hZ' hs
    rcases h3 _ ((h _).2 hZ') ((Set.image_subset_image_iff σ.injective).1 hs) with q | q
    · left; rw [← e, q]
    · right; rw [← e, q, Set.image_univ, σ.surjective.range_eq]

end PT4.Lock
