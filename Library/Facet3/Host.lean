/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Unique
public import Library.NumberFields.ProjectiveUniqueness
public import Library.Face.Pu
public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE POLAR HOST. The valid cells of a system SysW, together with finitely many further points y_j at which the vanishing caps have rank 4, are the vertices of a projectively unique 4-polytope.
A point p = (x,X,z,Z) of R^4 gives the form T(p)(e) = e0 + x e1 + X e2 + z e3 + Z e4 on R^5 (`thL (1,p)`); a cell (x,z) is the point (x,x^2,z,z^2). Sides and caps are vectors v of R^5 with T(p)(v) >= 0 at all points p of the list.
(1) Convex position. The cell (a,b) is the only zero of the form with the coefficients (a^2+b^2, -2a, 1, -2b, 1): at p this is (x-a)^2 + (X-x^2) + (z-b)^2 + (Z-z^2). The point y_j is the only zero of the sum of the sides and caps that are 0 at y_j: another zero p gives a form T(p) that is 0 at all of them, so T(p) is a multiple of T(y_j) by the rank, and p = y_j.
(2) Dimension. A vector of R^5 on which all valid cells are 0 is a multiple of a side (`puKerV`) and of a cap (`ker`); a side has the last coefficient 0, a cap has not; so the vector is 0.
(3) `lock_core`. Let x_i (i = cells and y_j) be vectors of a 5-dimensional space V and G_v (v = sides and caps) forms on V with G_v(x_i) >= 0, and = 0 exactly if T(p_i)(v) = 0. In E = V* the vectors G_v and the evaluations at x_cell satisfy the hypotheses of `middle` (Theorem R, completion, (I4)). So there is Psi : E = R^5 with evaluation at x_cell = positive multiple of T(cell) o Psi. Psi(G_v) is 0 at the cells of v, so it is a multiple of v; the factor is positive, because a valid cell is not on v. The form (evaluation at x_j) o Psi^(-1) is 0 at the v that are 0 at y_j, so by the rank it is a multiple of T(y_j), and positive because one v is > 0 at y_j. So V = E* = (R^5)* = R x R^4 carries x_i to a positive multiple of (1,p_i).
(4) A realization w gives such a system: x_i = (1, w(s i)), and G_v = the form of the face {i : T(p_i)(v) = 0}.

Notes on the statements. `PU6.IsPolytope`, `PU6.ProjectivelyUnique` are the definitions (every realization, labelled form). `lock_core` is stronger than projective uniqueness: it uses only the facet forms of sides and caps, no other facet of the polytope. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet 3: host

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Lock

open PT4.Red hiding val aff

open Module PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off puKerV puKerU

/-! ## 1. Points as forms on R^5 -/
/-- the form e -> a e0 + u1 e1 + .. + u4 e4 -/
noncomputable def thL : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] Dual ℝ (Fin 5 → ℝ) where
  toFun p := p.1 • LinearMap.proj 0 + ∑ k : Fin 4, p.2 k • LinearMap.proj k.succ
  map_add' p q := by
    ext e
    simp [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext e
    simp [mul_assoc, Finset.mul_sum]

theorem thL_apply (p : ℝ × (Fin 4 → ℝ)) (e : Fin 5 → ℝ) : thL p e = p.1 * e 0 + ∑ k : Fin 4, p.2 k * e k.succ := by
  simp [thL]

end PT4.Lock
