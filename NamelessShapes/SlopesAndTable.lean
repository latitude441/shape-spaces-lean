/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.StepsForTheHosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `slopes_regular`. The functions b_i(y) are quotients of polynomials with a denominator that is not 0. If g permutes the coordinates, b_i ∘ g is again regular. The slopes are constants, or sums, differences and products of these functions with rational factors. The bounds are |b_i| <= 1, |o_i| <= 1, |e_i| <= 1 (library: `slo_reg`, `slo_abs`).
2. `ends_and_epsilon`. Put x = v and x = w in the formula for tau_l; v and w are different points because the vertices of X_y are in convex position (`ta_ends`). epsilon(y) depends only on |y| (`ep_smul`).
3. `one_table`. A facet M_p is described by "p ∈ I_(gv) and p = 0 at the vertex a of the host at gv", and by the action this is an entry of the table of the host, which does not depend on y (`facets_const`). Polytopes with the same facets have the same faces (`P_comb`). The host at gv for the point y is g times the host at v for the point g^(-1)y, so g maps the vertex i of P_y to the vertex s(g)i of P_(gy) (`P_smul`), and a linear map takes a convex hull to the convex hull of the images.

Steps of Sections 3.3, 3.4 and 3.6 that are theorems of the library (`Library/NamelessSpaces/`). (G1) to (G4) are the conditions on a G-carrier.
4. `mirror`. Let s, not 1, keep the edge {v,w}. If s v = v, then s = 1 by (G1), a contradiction. So s v = w and s w = v. Then s^2 v = v, and s^2 = 1 by (G1).
5. `turn_eq`. Let s and h, both not 1, keep the edge {v,w}. By 4 both take v to w. So h^(-1) s fixes v, and h = s by (G1).
6. `HF_form`. The points of the facet F lie in a hyperplane, so each determinant delta_c with a list c of names in F is a multiple r_c f of the facet form f >= 0. So H_F is the sum over c of r_c^2, times the sum of f(X_k) over the names k outside F, times f. Some list c spans the hyperplane, so its r_c is not 0, and f(X_k) > 0 for k outside F.
7. `HF_smul`. An orthogonal matrix g takes the rows X_b - X_a of the determinant to the rows for gy. So delta_c gets the factor det g = 1 or -1. It occurs twice in each term of H_F, so H_F does not change.
8. `HF_reg`. H_F is made from the coordinates of the vertices by finitely many sums and products, so it is regular in y.
9. `slo_odd`. By 4, s^2 = 1. So o_i(sy) = -o_i(y) and e_j(sy) = e_j(y). Each slope of a mirror edge is 0, or a rational multiple of o_i, o_i^3 or o_i e_j. So it changes its sign.
10. `oo_ne`. Suppose that o_i(y) = 0 for all i <= n. Then b_i(sy) = b_i(y) for these i, and the last entries are equal because |sy| = |y|. The point is determined by b, so sy = y. But s is a reflection by (G3), and no reflection fixes a point of S.
11. `slo_abs`. |b_i| <= 1, so |o_i| <= 1 and |e_i| <= 1, and the same bound holds for their products and powers. The slopes of a free edge are 0, 1/4, 1/2 and (6+b_i)/8, and the last one lies between 5/8 and 7/8.
12. `sg_comb`. By 3, g takes the vertex i of P_y to the vertex s(g)i of P_(gy). A linear bijection keeps the faces, and P_y and P_(gy) have the same sets of names as faces. So s(g) is an automorphism of the face lattice.
13. `sg_inj`. By (G4) there is an edge, so V_0 is not empty and there is a host. A host is a polytope, so it has a vertex a. The permutation s(g) takes the name (1,a) to the name (g,a). So s(g) = s(g') gives g = g'.

=== FIDELITY
Printed (Section 3.4): "The list eta_l=(eta_1,...,eta_R) of regular functions S → [-1,1] is as follows."
Lean: `slopes_regular`: `slo t r` are the printed functions, t = none for a free edge and t = some s for a mirror edge with the reflection s. `hG` says that G acts on S by permutations of the coordinates, as in Section 3.2.
Printed: "so tau_l(v)=-1, tau_l(w)=1" and "By (3.2) epsilon(gy)=epsilon(y)."
Lean: `ends_and_epsilon`; `hn` is |gy| = |y|, which is a part of (3.2).
Printed (Section 3.6): "The table of vertices and facets does not depend on y. So all P_y are realizations of one polytope P. Their vertices are regular in y, and gP_y=P_{gy}." and "Since g(P_y)_a=(P_{gy})_{s(g)a} and P_y,P_{gy} have the same faces, s(g) ∈ Aut(P)."
Lean: `one_table`, for each `Glued H`: a family of polytopes with the printed vertices and the printed list of facets. That such a family exists is `PL.N2.Gl.gluedX_ex`.
Library theorems for Section 3.3, second paragraph (an element that keeps an edge and is not 1 exchanges its ends, has order two and is the only one): `mirror` gives the exchange and s^2 = 1; `turn_eq` gives that there is only one. That s acts as a reflection is the condition (G3) of the carrier. No difference in content.
Library theorems for Section 3.4, first paragraph (the facet forms H_F): `HF_form` says that H_F is 0 at the vertices of F and positive at the other vertices; `HF_smul` says that H_(gF) for gy at gx is H_F for y at x; `HF_reg` says that H_F for y at a point with regular coordinates is regular in y. No difference in content.
Library theorems for Section 3.4, the slopes: `slo_odd` is "eta_r(sy) = -eta_r(y)" for a mirror edge with the reflection s; `oo_ne` says that some o_i(y) with i <= n is not 0, for each y in S, under the condition (1.1); `slo_abs` says that all slopes have absolute value at most 1. The slopes have names in Lean, and numbers 1..R in the print.
Library theorems for Section 3.6, second paragraph: `sg_comb` is "s(g) in Aut(P)" for each glued family, and `sg_inj` is "s is injective" for each system of hosts. No difference in content.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `slopes_regular` SAME. `ends_and_epsilon` SAME. `one_table` SAME, for a given glued family; that the coordinates of the hosts are regular is a hypothesis there, and that s is injective is not a clause.
-/


section
open Module Matrix PT4.Ari
set_option linter.unusedSectionVars false

namespace NamelessShapes.SlopesAndTable
open PL.N2 PL.N2.Ex PL.N2.Gl
open PT4.Fp (Reg)
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open scoped Classical

section
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- **Section 3.4, "Slopes".** `G` acts on `S` by permutations of the coordinates. For each edge, free (`t = none`) or with a reflection `s` (`t = some s`), the slopes `η_r` are regular functions on `S` with values in `[-1, 1]`. -/
theorem slopes_regular (hG : ∀ g : G, ∃ π : Equiv.Perm (Fin n), ∀ (y : Basic E0 H0) i, (g • y).1 i = y.1 (π i)) (t : Option G) (r : Idx n t) :
    (Reg E0 H0 fun y : Basic E0 H0 => slo t r y) ∧ ∀ y : Basic E0 H0, slo t r y ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨slo_reg (fun g i => ?_) t r, fun y => abs_le.1 (slo_abs t r y)⟩
  obtain ⟨π, hπ⟩ := hG g
  simp only [hπ]
  exact Reg.coord _

/-- **Section 3.4.** `τ_l` is `-1` at `v` and `1` at `w`, for an edge `l` with the ends `v`, `w`, at each point `y`; and `ε(g y) = ε(y)`. -/
theorem ends_and_epsilon (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) :
    (∀ v w, Eg X V0 v w → ∀ y, ta (X y v) (X y w) (1, X y v) = -1 ∧ ta (X y v) (X y w) (1, X y w) = 1) ∧ ∀ (g : G) (y : Basic E0 H0), D.ep (g • y) = D.ep y :=
  ⟨fun _ _ e y => ta_ends fun k => e.2.2.1 ((C.poly y).2.injective k), PL.N2.ep_smul hn D⟩

/-- **Section 3.6.** The table of the vertices and facets of the polytopes `P_y` does not depend on `y`, all `P_y` are realizations of one polytope (they have the same faces), their vertices are regular in `y`, and `g P_y = P_{gy}`: the
vertex `i` of `P_y` goes to the vertex `s(g) i` of `P_{gy}`. The maps `s(g)` are automorphisms of `P`, and `s` is a homomorphism. (That `s` is injective is `PL.N2.Ex.sg_inj`.) -/
theorem one_table (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) {D : CutData G X V0} {ω N : ℕ} {H : HostSys ρ D ω N} (P : Glued H) :
    (∀ y y' F, IsFacet (P.P y) F ↔ IsFacet (P.P y') F) ∧ (∀ y y', IsCombIso (P.P y) (P.P y') (Equiv.refl _)) ∧ (∀ i k, Reg E0 H0 fun y => P.P y i k) ∧
      (∀ (g : G) y i, (ρ g).1 *ᵥ P.P y i = P.P (g • y) (sg C H g i)) ∧
      (∀ (g : G) y, ((ρ g).1 *ᵥ ·) '' convexHull ℝ (Set.range (P.P y)) = convexHull ℝ (Set.range (P.P (g • y)))) ∧
      (∀ (g : G) y, IsCombIso (P.P y) (P.P y) (sg C H g)) ∧ (∀ g g', sg C H (g * g') = sg C H g * sg C H g') ∧ sg C H 1 = 1 := by
  have e : ∀ (g : G) y i, (ρ g).1 *ᵥ P.P y i = P.P (g • y) (sg C H g i) := fun g y i => (congrArg Prod.snd (P_smul C P g y i)).symm
  refine ⟨facets_const C hn P, P_comb C hn P, P.reg, e, fun g y => ?_, fun g y => sg_comb C P hn g y, fun g g' => ?_, ?_⟩
  rotate_left
  · exact Equiv.ext fun i => by rcases i with a | ⟨h, q⟩ <;> simp [sg, mul_smul, mul_assoc]
  · exact Equiv.ext fun i => by rcases i with a | ⟨h, q⟩ <;> simp [sg]
  have h := (ρ g).1.mulVecLin.image_convexHull (Set.range (P.P y))
  have h' : ((ρ g).1 *ᵥ ·) '' convexHull ℝ (Set.range (P.P y)) = convexHull ℝ (((ρ g).1 *ᵥ ·) '' Set.range (P.P y)) := h
  rw [h']
  congr 1
  ext z; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨_, (e g y i).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (sg C H g).surjective i
    exact ⟨_, ⟨j, rfl⟩, e g y j⟩
end
end NamelessShapes.SlopesAndTable
end
