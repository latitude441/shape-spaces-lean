/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.SetupExists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. A chosen edge. Let x be a point of the edge with the ends v and w at the point y. The facet forms H that contain the edge are 0 at x, because they are 0 at v and at w. So the cut has at x the value -eps(y)(1 + kappa eta_r(y) tau(x)).
   On the edge tau goes from -1 to 1, the slopes lie in [-1,1], and 0 < kappa < 1. So 1 + kappa eta_r(y) tau(x) >= 1 - kappa > 0, and the value is negative.
2. Each edge. Let l = g l_0 with the chosen edge l_0. The value of the cut of l for y at x is the value of the cut of l_0 for g^(-1)y at g^(-1)x, and g^(-1)x is a point of the edge l_0 at the point g^(-1)y. So 1 applies.

=== FIDELITY
Printed (Section 3.4): "On the edge l the forms H containing l are 0. So there E^r_l[y] is -eps(y)(1+kappa eta_r(y) tau_l[y])<0, and the condition E^r_l[y]>=0 cuts the edge off."
Lean: `cut_on_a_chosen_edge` gives the value and the sign on a chosen edge with an order of its ends; `cut_on_the_edge` gives the sign on each edge. The edge is the segment between the two vertices. That the cut takes off the edge is this sign.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `cut_on_a_chosen_edge` SAME. `cut_on_the_edge` STRONGER: the sign on each edge of the graph, not only on the chosen ones.
-/

namespace NamelessShapes.Remarks

open Module Matrix PT4.Ari
open PL.N2 PL.N2.Gl
open PT4Fin (IsFacet Eh hom)
open scoped Classical

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- a form at a point of a segment -/
theorem form_segment {d : ℕ} (f : Dual ℝ (Eh d)) {a b : ℝ} (hab : a + b = 1) (x x' : Fin d → ℝ) : f (1, a • x + b • x') = a * f (1, x) + b * f (1, x') := by
  have e : ((1, a • x + b • x') : Eh d) = a • (1, x) + b • (1, x') := Prod.ext (by simp [hab]) rfl
  rw [e, map_add, map_smul, map_smul]; rfl

/-- **Section 3.4.** The cut of a chosen edge `(v, w)` has at each point `x` of this edge the value `-ε(y)(1 + κ η_r(y) τ(x))`, and this is negative. -/
theorem cut_on_a_chosen_edge (C : Carrier ρ X V0) (D : CutData G X V0) {p : V × V} (e : Eg X V0 p.1 p.2) (r : Idx n (turn G p)) (y : Basic E0 H0) {x : Fin (m + 1) → ℝ} (hx : x ∈ segment ℝ (X y p.1) (X y p.2)) :
    D.Eo p r y (1, x) = -(D.ep y * (1 + D.κ * slo (turn G p) r y * ta (X y p.1) (X y p.2) (1, x))) ∧ D.Eo p r y (1, x) < 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have h1 : D.Eo p r y (1, a • X y p.1 + b • X y p.2) = -(D.ep y * (1 + D.κ * slo (turn G p) r y * ta (X y p.1) (X y p.2) (1, a • X y p.1 + b • X y p.2))) := by
    unfold CutData.Eo
    rw [Ct_ker]
    · rfl
    · rintro Z ⟨hZ, z1, z2⟩
      have h := (HF_form (C.poly y) (hZ y)).1
      have k1 : HF (X y) Z (1, X y p.1) = 0 := h _ z1
      have k2 : HF (X y) Z (1, X y p.2) = 0 := h _ z2
      rw [form_segment _ hab, k1, k2, mul_zero, mul_zero, add_zero]
  refine ⟨h1, ?_⟩
  rw [h1, neg_lt_zero]
  refine mul_pos (D.ep_pos y) ?_
  have ne : X y p.1 ≠ X y p.2 := fun q => e.2.2.1 ((C.poly y).2.injective q)
  rw [form_segment _ hab, (ta_ends ne).1, (ta_ends ne).2]
  have t1 : |a * -1 + b * 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have t2 : |D.κ * slo (turn G p) r y * (a * -1 + b * 1)| ≤ D.κ := by
    rw [abs_mul, abs_mul, abs_of_pos D.κ0]
    calc D.κ * |slo (turn G p) r y| * |a * -1 + b * 1| ≤ D.κ * 1 * 1 := by
          have := D.κ0
          gcongr
          exact slo_abs _ _ _
      _ = D.κ := by ring
  have := (abs_le.1 t2).1
  linarith [D.κ1]

/-- **Section 3.4.** Each cut of an edge is negative at all points of the edge. So the condition `E^r_l[y] ≥ 0` cuts the edge off. -/
theorem cut_on_the_edge (C : Carrier ρ X V0) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (r : Idx n (turn G (D.rep s(v, w)))) (y : Basic E0 H0) {x : Fin (m + 1) → ℝ} (hx : x ∈ segment ℝ (X y v) (X y w)) :
    D.Ec ρ s(v, w) r y (1, x) < 0 := by
  let g := D.mv s(v, w)
  have mr : s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) := D.mv_rep v w e
  have im : ∀ a b : V, x ∈ segment ℝ (X y (g • a)) (X y (g • b)) → (ρ g⁻¹).1 *ᵥ x ∈ segment ℝ (X (g⁻¹ • y) a) (X (g⁻¹ • y) b) := by
    rintro a b ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have k : ∀ a, X (g⁻¹ • y) a = (ρ g⁻¹).1 *ᵥ X y (g • a) := fun a => by rw [← C.equi, inv_smul_smul]
    rw [k a, k b, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have h : (ρ g⁻¹).1 *ᵥ x ∈ segment ℝ (X (g⁻¹ • y) (D.rep s(v, w)).1) (X (g⁻¹ • y) (D.rep s(v, w)).2) := by
    rcases Sym2.eq_iff.1 mr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact im _ _ (by rw [h1, h2]; exact hx)
    · exact im _ _ (by rw [h1, h2, segment_symm]; exact hx)
  exact (cut_on_a_chosen_edge C D (D.edge v w e) r (g⁻¹ • y) h).2

end NamelessShapes.Remarks
