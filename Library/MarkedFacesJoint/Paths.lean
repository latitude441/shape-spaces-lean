/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Truncation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Pol x l, vertices x and facet forms l of the cone over a 4-polytope; a set of vertices is closed if it is the set of all vertices on the facets that contain it, so closed sets are the faces).

Faces and paths in a polytope given by vertices and facet forms.
`up`: take the smallest closed B' with B < B' <= T and w in B' outside B. If v in B' is not in span(B, w), take a form psi that is 0 on B and w and not at v, and a_B, the sum of the facet forms round B. The form psi - t a_B with the least t = psi/a_B on B' - B is >= 0 on B', and its zero set is a smaller closed set. `reach`, `avoid`: linear programming. If a form psi (over a positive form p) has a larger value than at q somewhere in T, take the largest value of (psi - const p)/a_q; the zero set of this form is a face through q, and it has an edge at q on which psi grows. `reach`: psi = -a_j. `avoid`: psi = a_m grows from 0 at m, so the path does not meet m; the last face is connected by `reach`. `conn_off`: in one facet there is at most one vertex of Mk, so `avoid` applies. The facets are connected in the polar; two facets that are neighbours there have two common vertices, and one of them is not in Mk.

Notes on the statements. No cited theorem.

=== STATEMENTS
* up, edge_up, two_up, ridgeR, two3, dual, reach, avoid, conn_off : Faces and paths in a polytope given by vertices and facet forms. Pol x l, vertices x and facet forms l of the cone over a 4-polytope; a set of vertices is closed if it is the set of all vertices on the facets that contain it, so closed sets are the faces).
* clo_zero : The zero set of a form in a closed set on which it is >= 0 is closed
* clo_facet : The vertices of a facet are closed
* two_span : So three vertices of it span it
* two_ex : And there is a third vertex
* edge_two : An edge is in two different facets
-/

/-! # Marked faces joint: paths

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

section

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5}

/-- closed sets of vertices -/
abbrev Cl0 (x : V → EV 5) (l : Φ → EV 5) (B : Set V) : Prop := Clo (fun F v => l F ⬝ᵥ x v = 0) B

theorem im0 {B : Set V} {y : EV 5} (h : ∀ v ∈ B, y ⬝ᵥ x v = 0) {z : EV 5} (hz : z ∈ Submodule.span ℝ (x '' B)) : y ⬝ᵥ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem d hd => obtain ⟨v, hv, rfl⟩ := hd; exact h v hv
  | zero => exact dotProduct_zero _
  | add a b _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
  | smul r a _ h => rw [dotProduct_smul, h, smul_zero]

theorem big {A : Submodule ℝ (EV 5)} (dA : finrank ℝ A ≤ 3) (y : EV 5) : ∃ z, y ⬝ᵥ z = 0 ∧ z ∉ A := by
  by_contra k; push Not at k
  have le : LinearMap.ker (vd y) ≤ A := fun z hz => k z hz
  have r := (vd y).finrank_range_add_finrank_ker
  have r1 := (LinearMap.range (vd y)).finrank_le
  rw [finrank_self] at r1
  rw [finrank_fin_fun] at r
  have := Submodule.finrank_mono le
  omega

/-- the zero set of a form in a closed set on which it is >= 0 is closed -/
theorem clo_zero (P : Pol x l) {T : Set V} (hT : Cl0 x l T) (φ : EV 5) (h : ∀ w ∈ T, 0 ≤ φ ⬝ᵥ x w) : Cl0 x l {w | w ∈ T ∧ φ ⬝ᵥ x w = 0} := fun v hv => by
  have vT : v ∈ T := hT v fun F hF => hv F fun w hw => hF w hw.1
  refine ⟨vT, ?_⟩
  by_contra q
  have pv := lt_of_le_of_ne (h v vT) (Ne.symm q)
  obtain ⟨b, ε, c, k1, k2, k3, k4, k5⟩ := step_clo P {w | w ∈ T ∧ φ ⬝ᵥ x w = 0} (z := -x v) fun F hF => by rw [dotProduct_neg, hv F hF, neg_zero]
  have e := congrArg (φ ⬝ᵥ ·) k4
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_sum, smul_eq_mul] at e
  have e1 : ∑ v, b v * (φ ⬝ᵥ x v) = 0 := Finset.sum_eq_zero fun w _ => by
    by_cases qw : w ∈ {w | w ∈ T ∧ φ ⬝ᵥ x w = 0}
    · rw [qw.2, mul_zero]
    · rw [k1 w qw, zero_mul]
  have e2 : 0 ≤ ∑ v, c v * (φ ⬝ᵥ x v) := Finset.sum_nonneg fun w _ => by
    by_cases qc : c w = 0
    · rw [qc, zero_mul]
    · exact mul_nonneg (k3 w) (h w (hT w fun F hF => k5 w qc F fun u hu => hF u hu.1))
  have := mul_pos k2 pv
  rw [e1] at e; linarith

/-- the vertices of a facet are closed -/
theorem clo_facet (F : Φ) : Cl0 x l {v | l F ⬝ᵥ x v = 0} := fun _ hv => hv F fun _ hw => hw

theorem clo_univ : Cl0 x l Set.univ := fun _ _ => trivial

/-- ONE DIMENSION MORE -/
theorem up (P : Pol x l) {B T : Set V} (hB : Cl0 x l B) (hT : Cl0 x l T) (BT : B ⊆ T) {w0 : V} (h1 : w0 ∈ T) (h2 : w0 ∉ B) :
    ∃ B', Cl0 x l B' ∧ B ⊆ B' ∧ B' ⊆ T ∧ ∃ w ∈ B', w ∉ B ∧ ∀ v ∈ B', x v ∈ Submodule.span ℝ (x '' B) ⊔ Submodule.span ℝ {x w} := by
  classical
  obtain ⟨B', ⟨c1, c2, c3, w, wB', wB⟩, mn⟩ := Set.exists_min_image {B' : Set V | Cl0 x l B' ∧ B ⊆ B' ∧ B' ⊆ T ∧ ∃ w ∈ B', w ∉ B} Set.ncard (Set.toFinite _) ⟨T, hT, BT, subset_rfl, w0, h1, h2⟩
  refine ⟨B', c1, c2, c3, w, wB', wB, fun v hv => ?_⟩
  by_contra k
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem k inferInstance
  have f0 : ∀ z ∈ Submodule.span ℝ (x '' B) ⊔ Submodule.span ℝ {x w}, dv f ⬝ᵥ z = 0 := fun z hz => by
    have : f z ∈ (Submodule.span ℝ (x '' B) ⊔ Submodule.span ℝ {x w}).map f := ⟨z, hz, rfl⟩
    rw [f2] at this; rw [dv_dot]; exact this
  have fB : ∀ u ∈ B, dv f ⬝ᵥ x u = 0 := fun u hu => f0 _ (Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩))
  have fw : dv f ⬝ᵥ x w = 0 := f0 _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have fv : dv f ⬝ᵥ x v ≠ 0 := by rw [dv_dot]; exact f1
  set a := al l (fun F v => l F ⬝ᵥ x v = 0) B
  have ap : ∀ u, u ∉ B → 0 < a ⬝ᵥ x u := fun u hu => al_pos P hB hu
  have a0 : ∀ u, u ∈ B → a ⬝ᵥ x u = 0 := fun u hu => al_mem P hu
  obtain ⟨u0, ⟨u1, u2⟩, hm⟩ := Set.exists_min_image (B' \ B) (fun u => (dv f ⬝ᵥ x u) / (a ⬝ᵥ x u)) (Set.toFinite _) ⟨w, wB', wB⟩
  set t := (dv f ⬝ᵥ x u0) / (a ⬝ᵥ x u0) with ht
  have val : ∀ u, (dv f - t • a) ⬝ᵥ x u = dv f ⬝ᵥ x u - t * (a ⬝ᵥ x u) := fun u => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have nn : ∀ u ∈ B', 0 ≤ (dv f - t • a) ⬝ᵥ x u := fun u hu => by
    rw [val]
    by_cases q : u ∈ B
    · rw [fB u q, a0 u q]; simp
    · have := hm u ⟨hu, q⟩
      rw [le_div_iff₀ (ap u q)] at this; linarith
  have z0 : (dv f - t • a) ⬝ᵥ x u0 = 0 := by rw [val, ht, div_mul_cancel₀ _ (ap u0 u2).ne', sub_self]
  have sb : {u | u ∈ B' ∧ (dv f - t • a) ⬝ᵥ x u = 0} ⊆ B' := fun u hu => hu.1
  have le := mn _ ⟨clo_zero P c1 _ nn, fun u hu => ⟨c2 hu, by rw [val, fB u hu, a0 u hu]; simp⟩, sb.trans c3, u0, ⟨u1, z0⟩, u2⟩
  have eq := Set.eq_of_subset_of_ncard_le sb le
  have zw : (dv f - t • a) ⬝ᵥ x w = 0 := by have : w ∈ B' := wB'; rw [← eq] at this; exact this.2
  have zv : (dv f - t • a) ⬝ᵥ x v = 0 := by have : v ∈ B' := hv; rw [← eq] at this; exact this.2
  rw [val, fw, zero_sub, neg_eq_zero] at zw
  have t0 := (mul_eq_zero.1 zw).resolve_right (ap w wB).ne'
  rw [val, t0, zero_mul, sub_zero] at zv
  exact fv zv

theorem edge_up (P : Pol x l) {T : Set V} (hT : Cl0 x l T) {q w0 : V} (hq : q ∈ T) (h1 : w0 ∈ T) (h2 : w0 ≠ q) : ∃ v ∈ T, v ≠ q ∧ Cl0 x l {q, v} := by
  obtain ⟨B', c1, c2, c3, w, wB, wn, h⟩ := up P (clo_one P q) hT (Set.singleton_subset_iff.2 hq) h1 h2
  have qB : q ∈ B' := c2 rfl
  have : B' = {q, w} := by
    refine Set.Subset.antisymm (fun v hv => ?_) (by rintro _ (rfl | rfl); exacts [qB, wB])
    by_contra k
    have k1 : v ≠ q := fun h => k (.inl h)
    have k2 : v ≠ w := fun h => k (.inr h)
    have := h v hv
    rw [Set.image_singleton] at this
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := ind3 P k1 k2 (Ne.symm wn) (r := 1) (s := -r) (t := -s) (by rw [← e, one_smul, neg_smul, neg_smul]; abel)
    exact one_ne_zero this.1
  exact ⟨w, c3 wB, wn, this ▸ c1⟩

theorem two_up (P : Pol x l) {T : Set V} (hT : Cl0 x l T) {q v w0 : V} (qv : v ≠ q) (he : Cl0 x l {q, v}) (hq : q ∈ T) (hv : v ∈ T) (h1 : w0 ∈ T) (h2 : w0 ≠ q) (h3 : w0 ≠ v) :
    ∃ R, Cl0 x l R ∧ q ∈ R ∧ v ∈ R ∧ R ⊆ T ∧ ∃ b ∈ R, b ≠ q ∧ b ≠ v ∧ ∀ u ∈ R, x u ∈ Submodule.span ℝ (Set.range ![x q, x v, x b]) := by
  obtain ⟨R, c1, c2, c3, b, bR, bn, h⟩ := up P he hT (by rintro _ (rfl | rfl); exacts [hq, hv]) h1 (by rintro (h | h); exacts [h2 h, h3 h])
  refine ⟨R, c1, c2 (.inl rfl), c2 (.inr rfl), c3, b, bR, fun k => bn (.inl k), fun k => bn (.inr k), fun u hu => ?_⟩
  have le : Submodule.span ℝ (x '' {q, v}) ⊔ Submodule.span ℝ {x b} ≤ Submodule.span ℝ (Set.range ![x q, x v, x b]) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, (rfl | rfl), rfl⟩; exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
    · rintro _ rfl; exact Submodule.subset_span ⟨2, rfl⟩
  exact le (h u hu)

/-- a closed set of rank 3 is in exactly two facets -/
theorem ridgeR (P : Pol x l) {R : Set V} {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hB : Clo (fun F v => l F ⬝ᵥ x v = 0) R) (im' : ∀ v ∈ R, x v ∈ Submodule.span ℝ (Set.range ![x a, x b, x c])) : Set.ncard {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} = 2 := by
  classical
  let A : Submodule ℝ (EV 5) := Submodule.span ℝ (Set.range ![x a, x b, x c])
  have im : x '' R ⊆ A := by rintro _ ⟨w, hw, rfl⟩; exact im' w hw
  have dA : finrank ℝ A ≤ 3 := (finrank_range_le_card (R := ℝ) ![x a, x b, x c]).trans (by simp)
  have li : LinearIndependent ℝ ![x a, x b, x c] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨r, s, t⟩ := ind3 P h1 h2 h3 (r := g 0) (s := g 1) (t := g 2) hg
    intro i; fin_cases i; exacts [r, s, t]
  -- the forms that are 0 on the triple
  let U : Submodule ℝ (EV 5) := LinearMap.ker (Matrix.of ![x a, x b, x c]).mulVecLin
  have dU : finrank ℝ U = 2 := by
    have r := (Matrix.of ![x a, x b, x c]).mulVecLin.finrank_range_add_finrank_ker
    have rk : (Matrix.of ![x a, x b, x c]).rank = 3 := by
      have := LinearIndependent.rank_matrix (M := Matrix.of ![x a, x b, x c]) li
      simpa using this
    rw [Matrix.rank] at rk
    rw [rk, finrank_fin_fun] at r
    have r' : 3 + finrank ℝ U = 5 := r
    omega
  have mU : ∀ F, (∀ w ∈ R, l F ⬝ᵥ x w = 0) → l F ∈ U := fun F hF => by
    show _ = _
    funext i
    show (Matrix.of ![x a, x b, x c] i) ⬝ᵥ l F = 0
    rw [dotProduct_comm]
    fin_cases i
    exacts [hF a ha, hF b hb, hF c hc]
  -- the kernel of one form is too large
  have two : ∀ y : EV 5, ∃ z, y ⬝ᵥ z = 0 ∧ z ∉ A := fun y => by
    by_contra k; push Not at k
    have le : LinearMap.ker (vd y) ≤ A := fun z hz => k z hz
    have r := (vd y).finrank_range_add_finrank_ker
    have r1 := (LinearMap.range (vd y)).finrank_le
    rw [finrank_self] at r1
    rw [finrank_fin_fun] at r
    have := Submodule.finrank_mono le
    omega
  have sp : ∀ z, (∀ F, (∀ w ∈ R, l F ⬝ᵥ x w = 0) → l F ⬝ᵥ z = 0) → z ∈ A := fun z hz => Submodule.span_le.2 im (span_clo P hB hz)
  obtain ⟨F1, hF1⟩ : ∃ F, ∀ w ∈ R, l F ⬝ᵥ x w = 0 := by
    by_contra k
    obtain ⟨z, -, hz⟩ := two 0
    exact hz (sp z fun F hF => absurd ⟨F, hF⟩ k)
  obtain ⟨F2, hF2, ne⟩ : ∃ F, (∀ w ∈ R, l F ⬝ᵥ x w = 0) ∧ F ≠ F1 := by
    by_contra k; push Not at k
    obtain ⟨z, hz1, hz⟩ := two (l F1)
    exact hz (sp z fun F hF => by rw [k F hF]; exact hz1)
  have all : ∀ F, (∀ w ∈ R, l F ⬝ᵥ x w = 0) → F = F1 ∨ F = F2 := fun F3 hF3 => by
    by_contra k; push Not at k
    obtain ⟨w1, p1, p2⟩ := not_sub P ne.symm
    obtain ⟨w2, p3, p4⟩ := not_sub P ne

    have li2 : LinearIndependent ℝ (![⟨l F1, mU F1 hF1⟩, ⟨l F2, mU F2 hF2⟩] : Fin 2 → U) := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      have e : s • l F1 + t • l F2 = 0 := congrArg Subtype.val e
      have e1 := congrArg (· ⬝ᵥ x w1) e
      have e2 := congrArg (· ⬝ᵥ x w2) e
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, p1, p3, mul_zero, zero_add, add_zero] at e1 e2
      exact ⟨(mul_eq_zero.1 e2).resolve_right p4.ne', (mul_eq_zero.1 e1).resolve_right p2.ne'⟩
    have sp2 := li2.span_eq_top_of_card_eq_finrank (by rw [dU]; simp)
    have m3 : (⟨l F3, mU F3 hF3⟩ : U) ∈ Submodule.span ℝ (Set.range (![⟨l F1, mU F1 hF1⟩, ⟨l F2, mU F2 hF2⟩] : Fin 2 → U)) := by rw [sp2]; trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at m3
    obtain ⟨s, t, e⟩ := m3
    have e : s • l F1 + t • l F2 = l F3 := congrArg Subtype.val e
    have val : ∀ w, s * (l F1 ⬝ᵥ x w) + t * (l F2 ⬝ᵥ x w) = l F3 ⬝ᵥ x w := fun w => by rw [← e, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have t0 : 0 ≤ t := by have := val w1; rw [p1, mul_zero, zero_add] at this; have q := P.nn F3 w1; rw [← this] at q; exact nonneg_of_mul_nonneg_left q p2
    have s0 : 0 ≤ s := by have := val w2; rw [p3, mul_zero, add_zero] at this; have q := P.nn F3 w2; rw [← this] at q; exact nonneg_of_mul_nonneg_left q p4
    have s1 : s ≠ 0 := fun q => k.2 (P.jf F2 F3 t (by rw [← e, q, zero_smul, zero_add]))
    obtain ⟨w, q1, q2⟩ := not_sub P k.1
    have e3 := val w
    rw [q1] at e3
    have e4 := mul_pos (lt_of_le_of_ne s0 s1.symm) q2
    have e5 := mul_nonneg t0 (P.nn F2 w)
    linarith
  have : {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} = {F1, F2} := Set.ext fun F => ⟨fun h => all F h, by rintro (rfl | rfl); exacts [hF1, hF2]⟩
  have c2 := Set.ncard_pair ne.symm
  rw [← this] at c2; exact c2

theorem li3' (P : Pol x l) {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : LinearIndependent ℝ ![x a, x b, x c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨r, s, t⟩ := ind3 P h1 h2 h3 (r := g 0) (s := g 1) (t := g 2) hg
  intro i; fin_cases i; exacts [r, s, t]

/-- a closed set that is in exactly two facets has rank 3 -/
theorem two3 (P : Pol x l) {R : Set V} (hR : Cl0 x l R) (h : Set.ncard {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} = 2) : finrank ℝ (Submodule.span ℝ (x '' R)) = 3 := by
  obtain ⟨F1, F2, ne, e⟩ := Set.ncard_eq_two.1 h
  have li : LinearIndependent ℝ ![l F1, l F2] := by
    obtain ⟨w1, p1, p2⟩ := not_sub P ne
    obtain ⟨w2, p3, p4⟩ := not_sub P ne.symm
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e1 := congrArg (· ⬝ᵥ x w1) e
    have e2 := congrArg (· ⬝ᵥ x w2) e
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, p1, p3, mul_zero, zero_add, add_zero] at e1 e2
    exact ⟨(mul_eq_zero.1 e2).resolve_right p4.ne', (mul_eq_zero.1 e1).resolve_right p2.ne'⟩
  have r := (Matrix.of ![l F1, l F2]).mulVecLin.finrank_range_add_finrank_ker
  have rk : (Matrix.of ![l F1, l F2]).rank = 2 := by
    have := LinearIndependent.rank_matrix (M := Matrix.of ![l F1, l F2]) li
    simpa using this
  rw [Matrix.rank] at rk
  rw [rk, finrank_fin_fun] at r
  have eq : LinearMap.ker (Matrix.of ![l F1, l F2]).mulVecLin = Submodule.span ℝ (x '' R) := by
    ext z
    constructor
    · intro hz
      refine span_clo P hR fun F hF => ?_
      have : F ∈ ({F1, F2} : Set Φ) := e ▸ hF
      rcases this with rfl | rfl
      exacts [congrFun (LinearMap.mem_ker.1 hz) 0, congrFun (LinearMap.mem_ker.1 hz) 1]
    · intro hz
      have m1 : F1 ∈ {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} := e ▸ .inl rfl
      have m2 : F2 ∈ {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} := e ▸ .inr rfl
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      fin_cases i
      exacts [im0 m1 hz, im0 m2 hz]
  have r' : 2 + finrank ℝ (Submodule.span ℝ (x '' R)) = 5 := by rw [← eq]; exact r
  omega

/-- so three vertices of it span it -/
theorem two_span (P : Pol x l) {R : Set V} (hR : Cl0 x l R) (h : Set.ncard {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} = 2) {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) : Submodule.span ℝ (Set.range ![x a, x b, x c]) = Submodule.span ℝ (x '' R) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]
  · rw [two3 P hR h, finrank_span_eq_card (li3' P h1 h2 h3), Fintype.card_fin]

/-- and there is a third vertex -/
theorem two_ex (P : Pol x l) {R : Set V} (hR : Cl0 x l R) (h : Set.ncard {F | ∀ w ∈ R, l F ⬝ᵥ x w = 0} = 2) (a b : V) : ∃ c ∈ R, c ≠ a ∧ c ≠ b := by
  by_contra k; push Not at k
  have sb : x '' R ⊆ Set.range ![x a, x b] := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases q : v = a
    · exact ⟨0, by rw [q]; rfl⟩
    · exact ⟨1, by rw [k v hv q]; rfl⟩
  have := (Submodule.finrank_mono (Submodule.span_mono (R := ℝ) sb)).trans (finrank_range_le_card (R := ℝ) ![x a, x b])
  rw [two3 P hR h, Fintype.card_fin] at this
  omega

/-- an edge is in two different facets -/
theorem edge_two (P : Pol x l) {a b : V} (h : Cl0 x l {a, b}) : ∃ F F', F ≠ F' ∧ (l F ⬝ᵥ x a = 0 ∧ l F ⬝ᵥ x b = 0) ∧ l F' ⬝ᵥ x a = 0 ∧ l F' ⬝ᵥ x b = 0 := by
  have dA : finrank ℝ (Submodule.span ℝ (x '' {a, b})) ≤ 3 := by
    rw [Set.image_pair, show ({x a, x b} : Set (EV 5)) = Set.range ![x a, x b] by simp [Set.pair_comm]]
    exact (finrank_range_le_card (R := ℝ) ![x a, x b]).trans (by simp)
  by_contra k; push Not at k
  have k' : ∀ F F', F ≠ F' → (∀ w ∈ ({a, b} : Set V), l F ⬝ᵥ x w = 0) → ¬ ∀ w ∈ ({a, b} : Set V), l F' ⬝ᵥ x w = 0 := fun F F' n h1 h2 => k F F' n ⟨h1 a (.inl rfl), h1 b (.inr rfl)⟩ (h2 a (.inl rfl)) (h2 b (.inr rfl))
  by_cases e : ∃ F, ∀ w ∈ ({a, b} : Set V), l F ⬝ᵥ x w = 0
  · obtain ⟨F, hF⟩ := e
    obtain ⟨z, z1, z2⟩ := big dA (l F)
    exact z2 (span_clo P h fun F' hF' => by
      by_cases q : F = F'
      · rw [← q]; exact z1
      · exact absurd hF' (k' F F' q hF))
  · obtain ⟨z, z1, z2⟩ := big dA 0
    exact z2 (span_clo P h fun F' hF' => absurd ⟨F', hF'⟩ e)

theorem on_facet (P : Pol x l) (v : V) : ∃ F, l F ⬝ᵥ x v = 0 := by
  by_contra k; push Not at k
  have dA : finrank ℝ (Submodule.span ℝ (x '' {v})) ≤ 3 := by
    rw [Set.image_singleton]; exact (finrank_span_le_card ({x v} : Set (EV 5))).trans (by simp)
  obtain ⟨z, -, z2⟩ := big dA 0
  exact z2 (span_clo P (clo_one P v) fun F hF => absurd (hF v rfl) (k F))

/-- THE POLAR -/
theorem Pol.dual (P : Pol x l) : Pol l x := by
  classical
  obtain ⟨p, hp⟩ := P.pos
  have nz : ∀ v, ∃ F, 0 < x v ⬝ᵥ l F := fun v => by
    by_contra k; push Not at k
    have dA : finrank ℝ (Submodule.span ℝ (x '' {v})) ≤ 3 := by
      rw [Set.image_singleton]; exact (finrank_span_le_card ({x v} : Set (EV 5))).trans (by simp)
    have all : ∀ F, l F ⬝ᵥ x v = 0 := fun F => le_antisymm (by rw [dotProduct_comm]; exact k F) (P.nn F v)
    -- then every form is 0 on the ray of v only at multiples of x v; go round with -x v
    obtain ⟨c, c0, hc⟩ := P.comp (-x v) fun F => by rw [dotProduct_neg, all F, neg_zero]
    have e := congrArg (p ⬝ᵥ ·) hc
    simp only [dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
    have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => mul_nonneg (c0 w) (hp w).le
    have := hp v
    linarith
  refine ⟨fun v F => by rw [dotProduct_comm]; exact P.nn F v, ⟨∑ v, x v, fun F => ?_⟩, nz, fun F y h => P.kf F y fun v hv => ?_, fun v y h => P.kv v y fun F hF => ?_, P.jf, P.iv, fun y hy => ?_⟩
  · obtain ⟨v, hv⟩ := P.nz F
    rw [dotProduct_comm, dotProduct_sum]; exact Finset.sum_pos' (fun v _ => P.nn F v) ⟨v, Finset.mem_univ _, hv⟩
  · rw [dotProduct_comm]; exact h v (by rw [dotProduct_comm]; exact hv)
  · rw [dotProduct_comm]; exact h F (by rw [dotProduct_comm]; exact hF)
  · have dvd : ∀ d : EV 5, dv (vd d) = d := fun d => by ext a; show d ⬝ᵥ Pi.single a 1 = d a; simp
    have sp : ∀ D : Dual ℝ (EV 5), (∀ v, D (x v) = 0) → D = 0 := fun D hD => by
      -- each vector is a difference of two members of the cone
      have K : ∀ z, 0 ≤ D z := fun z => by
        obtain ⟨b, ε, c, -, h2, h3, h4⟩ := step_in P Set.univ (z := z) fun F hF => by
          obtain ⟨v, hv⟩ := P.nz F; exact absurd (hF v trivial) hv.ne'
        have e := congrArg D h4
        simp only [map_add, map_sum, map_smul, hD, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at e
        exact ((mul_eq_zero.1 e).resolve_left h2.ne').ge
      ext a
      have h1 := K (Pi.single a 1); have h2 := K (-Pi.single a 1)
      rw [map_neg] at h2
      simpa using le_antisymm (by linarith) h1
    have K := PT4.Pb.cone_add x sp (fun φ => ∃ a : Φ → ℝ, (∀ i, 0 ≤ a i) ∧ dv φ = ∑ i, a i • l i)
      ⟨0, fun _ => le_rfl, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]; rfl⟩
      (fun φ ψ ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨a + b, fun i => add_nonneg (a0 i) (b0 i), by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rw [← ha, ← hb]; rfl⟩)
      (fun r φ r0 ⟨a, a0, ha⟩ => ⟨r • a, fun i => mul_nonneg r0.le (a0 i), by
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rw [← ha]; rfl⟩)
      (fun φ n0 h1 h2 => by
        obtain ⟨F, hF⟩ : ∃ F, ∀ v, φ (x v) = 0 → l F ⬝ᵥ x v = 0 := by
          by_contra k; push Not at k
          have K : ∀ z, 0 ≤ φ z := fun z => by
            obtain ⟨b, ε, c, e1, e2, e3, e4⟩ := step_in P {v | φ (x v) = 0} (z := z) fun F hF => by
              obtain ⟨v, hv, h⟩ := k F; exact absurd (hF v hv) h
            have e := congrArg φ e4
            simp only [map_add, map_sum, map_smul, smul_eq_mul] at e
            have z0 : ∑ v, b v * φ (x v) = 0 := Finset.sum_eq_zero fun v _ => by
              by_cases q : φ (x v) = 0
              · rw [q, mul_zero]
              · rw [e1 v q, zero_mul]
            rw [z0, zero_add] at e
            exact nonneg_of_mul_nonneg_right (by rw [e]; exact Finset.sum_nonneg fun v _ => mul_nonneg (e3 v) (h1 v)) e2
          apply n0; ext a
          have h1 := K (Pi.single a 1); have h2 := K (-Pi.single a 1)
          rw [map_neg] at h2
          simpa using le_antisymm (by linarith) h1
        obtain ⟨r, hr⟩ := h2 (vd (l F)) hF
        obtain ⟨v, hv⟩ := P.nz F
        have e : r * φ (x v) = l F ⬝ᵥ x v := (LinearMap.congr_fun hr (x v)).symm
        have rp : 0 < r := pos_of_mul_pos_left (by rw [e]; exact hv) (h1 v)
        refine ⟨Pi.single F r⁻¹, fun i => ?_, ?_⟩
        · rw [Pi.single_apply]; split_ifs; exacts [(inv_pos.2 rp).le, le_rfl]
        · rw [Finset.sum_eq_single F (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, ← dvd (l F), hr]
          show dv φ = r⁻¹ • (r • dv φ)
          rw [smul_smul, inv_mul_cancel₀ rp.ne', one_smul]) (vd y) fun v => by rw [vd_apply, dotProduct_comm]; exact hy v
    rwa [dvd] at K

/-! ## Paths -/
/-- the edges with both ends in S -/
def ET (x : V → EV 5) (l : Φ → EV 5) (S : Set V) (u v : V) : Prop := u ≠ v ∧ Cl0 x l {u, v} ∧ u ∈ S ∧ v ∈ S

theorem ET.symm {S : Set V} {u v : V} (h : ET x l S u v) : ET x l S v u := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

theorem ET.mono {S S' : Set V} (h : S ⊆ S') {u v : V} (e : ET x l S u v) : ET x l S' u v := ⟨e.1, e.2.1, h e.2.2.1, h e.2.2.2⟩

theorem ET.rev {S : Set V} {u v : V} (h : Relation.ReflTransGen (ET x l S) u v) : Relation.ReflTransGen (ET x l S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

theorem ET.lift {S S' : Set V} {u v : V} (r : Relation.ReflTransGen (ET x l S) u v) (h : S ⊆ S') : Relation.ReflTransGen (ET x l S') u v := by
  induction r with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.mono h)

/-- one step up -/
theorem climb (P : Pol x l) {p : EV 5} (hp : ∀ v, 0 < p ⬝ᵥ x v) {T : Set V} (hT : Cl0 x l T) (ψ : EV 5) {q w : V} (hq : q ∈ T) (hw : w ∈ T) (h : (ψ ⬝ᵥ x q) * (p ⬝ᵥ x w) < (ψ ⬝ᵥ x w) * (p ⬝ᵥ x q)) :
    ∃ v ∈ T, v ≠ q ∧ Cl0 x l {q, v} ∧ (ψ ⬝ᵥ x q) * (p ⬝ᵥ x v) < (ψ ⬝ᵥ x v) * (p ⬝ᵥ x q) := by
  classical
  let g : V → ℝ := fun v => (ψ ⬝ᵥ x v) * (p ⬝ᵥ x q) - (ψ ⬝ᵥ x q) * (p ⬝ᵥ x v)
  set a := al l (fun F v => l F ⬝ᵥ x v = 0) {q}
  have ap : ∀ u, u ≠ q → 0 < a ⬝ᵥ x u := fun u hu => al_pos P (clo_one P q) hu
  have aq : a ⬝ᵥ x q = 0 := al_mem P rfl
  have gq : g q = 0 := by simp only [g]; ring
  have gw : 0 < g w := sub_pos.2 h
  have wq : w ≠ q := fun k => by rw [k, gq] at gw; exact lt_irrefl _ gw
  obtain ⟨m, ⟨m1, m2⟩, hm⟩ := Set.exists_max_image (T \ {q}) (fun u => g u / (a ⬝ᵥ x u)) (Set.toFinite _) ⟨w, hw, wq⟩
  set t := g m / (a ⬝ᵥ x m) with ht
  have t0 : 0 < t := lt_of_lt_of_le (div_pos gw (ap w wq)) (hm w ⟨hw, wq⟩)
  have val : ∀ u, (t • a - ((p ⬝ᵥ x q) • ψ - (ψ ⬝ᵥ x q) • p)) ⬝ᵥ x u = t * (a ⬝ᵥ x u) - g u := fun u => by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, g]; ring
  have nn : ∀ u ∈ T, 0 ≤ (t • a - ((p ⬝ᵥ x q) • ψ - (ψ ⬝ᵥ x q) • p)) ⬝ᵥ x u := fun u hu => by
    rw [val]
    by_cases k : u = q
    · rw [k, aq, gq]; simp
    · have := hm u ⟨hu, k⟩
      rw [div_le_iff₀ (ap u k)] at this; linarith
  obtain ⟨v, ⟨v1, v2⟩, v3, v4⟩ := edge_up P (clo_zero P hT _ nn) (q := q) (w0 := m) ⟨hq, by rw [val, aq, gq]; simp⟩ ⟨m1, by rw [val, ht, div_mul_cancel₀ _ (ap m m2).ne', sub_self]⟩ m2
  refine ⟨v, v1, v3, v4, ?_⟩
  rw [val] at v2
  have := mul_pos t0 (ap v v3)
  have : 0 < g v := by linarith
  exact sub_pos.1 this

/-- up to the top face -/
theorem climb_top (P : Pol x l) {p : EV 5} (hp : ∀ v, 0 < p ⬝ᵥ x v) {T : Set V} (hT : Cl0 x l T) (ψ : EV 5) (S : Set V) : ∀ q ∈ T, q ∈ S → (∀ v ∈ T, (ψ ⬝ᵥ x q) * (p ⬝ᵥ x v) < (ψ ⬝ᵥ x v) * (p ⬝ᵥ x q) → v ∈ S) →
    ∃ m ∈ T, Relation.ReflTransGen (ET x l (T ∩ S)) q m ∧ (∀ v ∈ T, (ψ ⬝ᵥ x v) * (p ⬝ᵥ x m) ≤ (ψ ⬝ᵥ x m) * (p ⬝ᵥ x v)) ∧ (ψ ⬝ᵥ x q) * (p ⬝ᵥ x m) ≤ (ψ ⬝ᵥ x m) * (p ⬝ᵥ x q) := by
  classical
  have r_lt : ∀ u v, (ψ ⬝ᵥ x u) * (p ⬝ᵥ x v) < (ψ ⬝ᵥ x v) * (p ⬝ᵥ x u) ↔ (ψ ⬝ᵥ x u) / (p ⬝ᵥ x u) < (ψ ⬝ᵥ x v) / (p ⬝ᵥ x v) := fun u v => (div_lt_div_iff₀ (hp u) (hp v)).symm
  have r_le : ∀ u v, (ψ ⬝ᵥ x u) * (p ⬝ᵥ x v) ≤ (ψ ⬝ᵥ x v) * (p ⬝ᵥ x u) ↔ (ψ ⬝ᵥ x u) / (p ⬝ᵥ x u) ≤ (ψ ⬝ᵥ x v) / (p ⬝ᵥ x v) := fun u v => (div_le_div_iff₀ (hp u) (hp v)).symm
  simp only [r_lt, r_le]
  suffices H : ∀ n : ℕ, ∀ q, (Finset.univ.filter fun v => (ψ ⬝ᵥ x q) / (p ⬝ᵥ x q) < (ψ ⬝ᵥ x v) / (p ⬝ᵥ x v)).card = n → q ∈ T → q ∈ S → (∀ v ∈ T, (ψ ⬝ᵥ x q) / (p ⬝ᵥ x q) < (ψ ⬝ᵥ x v) / (p ⬝ᵥ x v) → v ∈ S) →
    ∃ m ∈ T, Relation.ReflTransGen (ET x l (T ∩ S)) q m ∧ (∀ v ∈ T, (ψ ⬝ᵥ x v) / (p ⬝ᵥ x v) ≤ (ψ ⬝ᵥ x m) / (p ⬝ᵥ x m)) ∧ (ψ ⬝ᵥ x q) / (p ⬝ᵥ x q) ≤ (ψ ⬝ᵥ x m) / (p ⬝ᵥ x m) from fun q hq hS h => H _ q rfl hq hS h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q hn hq hS h
  by_cases k : ∃ w ∈ T, (ψ ⬝ᵥ x q) / (p ⬝ᵥ x q) < (ψ ⬝ᵥ x w) / (p ⬝ᵥ x w)
  · obtain ⟨w, hw, lt⟩ := k
    obtain ⟨v, v1, v2, v3, v4⟩ := climb P hp hT ψ hq hw ((r_lt _ _).2 lt)
    rw [r_lt] at v4
    obtain ⟨m, m1, m2, m3, m4⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact v4.trans hu
      · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ v, v4⟩)
        simp only [Finset.mem_filter, lt_irrefl, and_false] at this) v rfl v1 (h v v1 v4) fun u hu lt => h u hu (v4.trans lt)
    exact ⟨m, m1, .head ⟨v2.symm, v3, ⟨hq, hS⟩, v1, h v v1 v4⟩ m2, m3, v4.le.trans m4⟩
  · push Not at k
    exact ⟨q, hq, .refl, k, le_rfl⟩

/-- THE VERTICES OF A FACE ARE CONNECTED -/
theorem reach (P : Pol x l) {T : Set V} (hT : Cl0 x l T) {i j : V} (hi : i ∈ T) (hj : j ∈ T) : Relation.ReflTransGen (ET x l T) i j := by
  obtain ⟨p, hp⟩ := P.pos
  obtain ⟨m, m1, m2, m3, -⟩ := climb_top P hp hT (-al l (fun F v => l F ⬝ᵥ x v = 0) {j}) Set.univ i hi trivial fun _ _ _ => trivial
  have := m3 j hj
  rw [neg_dotProduct, neg_dotProduct, al_mem P (show j ∈ ({j} : Set V) from rfl), neg_zero, zero_mul] at this
  have mj : m = j := by
    by_contra k
    have := mul_pos (al_pos P (clo_one P j) k) (hp j)
    linarith
  rw [mj, Set.inter_univ] at m2; exact m2

/-- ... also without one vertex -/
theorem avoid (P : Pol x l) {T : Set V} (hT : Cl0 x l T) (m : V) {i j : V} (hi : i ∈ T) (hj : j ∈ T) (im : i ≠ m) (jm : j ≠ m) : Relation.ReflTransGen (ET x l (T ∩ {m}ᶜ)) i j := by
  obtain ⟨p, hp⟩ := P.pos
  set ψ := al l (fun F v => l F ⬝ᵥ x v = 0) {m}
  have ψm : ψ ⬝ᵥ x m = 0 := al_mem P rfl
  have ψp : ∀ v, v ≠ m → 0 < ψ ⬝ᵥ x v := fun v hv => al_pos P (clo_one P m) hv
  have st : ∀ q, q ≠ m → ∀ v ∈ T, (ψ ⬝ᵥ x q) * (p ⬝ᵥ x v) < (ψ ⬝ᵥ x v) * (p ⬝ᵥ x q) → v ∈ ({m}ᶜ : Set V) := fun q hq v _ h k => by
    rw [show v = m from k, ψm, zero_mul] at h; have := mul_pos (ψp q hq) (hp m); linarith
  obtain ⟨a, a1, a2, a3, a4⟩ := climb_top P hp hT ψ {m}ᶜ i hi im (st i im)
  obtain ⟨b, b1, b2, b3, b4⟩ := climb_top P hp hT ψ {m}ᶜ j hj jm (st j jm)
  have am : a ≠ m := fun k => by
    rw [k, ψm, zero_mul] at a4; have := mul_pos (ψp i im) (hp m); linarith
  let θ : EV 5 := (ψ ⬝ᵥ x a) • p - (p ⬝ᵥ x a) • ψ
  have val : ∀ v, θ ⬝ᵥ x v = (ψ ⬝ᵥ x a) * (p ⬝ᵥ x v) - (p ⬝ᵥ x a) * (ψ ⬝ᵥ x v) := fun v => by simp only [θ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have nn : ∀ v ∈ T, 0 ≤ θ ⬝ᵥ x v := fun v hv => by rw [val]; have := a3 v hv; linarith
  have r := reach P (clo_zero P hT θ nn) (i := a) (j := b) ⟨a1, by rw [val]; ring⟩ ⟨b1, by rw [val]; have := a3 b b1; have := b3 a a1; linarith⟩
  have r' : Relation.ReflTransGen (ET x l (T ∩ {m}ᶜ)) a b := ET.lift r (fun w hw => ⟨hw.1, fun k => by
    have := hw.2; rw [show w = m from k, val, ψm, mul_zero, sub_zero] at this
    exact (mul_pos (ψp a am) (hp m)).ne' this⟩)
  exact (a2.trans r').trans (ET.rev b2)

/-- THE VERTICES OUTSIDE Mk ARE CONNECTED, if no two members of Mk are in a common facet -/
theorem conn_off (P : Pol x l) (Mk : Set V) (sep : ∀ F, ∀ m ∈ Mk, ∀ m' ∈ Mk, l F ⬝ᵥ x m = 0 → l F ⬝ᵥ x m' = 0 → m = m') {i j : V} (hi : i ∉ Mk) (hj : j ∉ Mk) : Relation.ReflTransGen (ET x l Mkᶜ) i j := by
  -- in one facet
  have one : ∀ F, ∀ i j, i ∉ Mk → j ∉ Mk → l F ⬝ᵥ x i = 0 → l F ⬝ᵥ x j = 0 → Relation.ReflTransGen (ET x l Mkᶜ) i j := fun F i j hi hj fi fj => by
    by_cases h : ∃ m ∈ Mk, l F ⬝ᵥ x m = 0
    · obtain ⟨m, m1, m2⟩ := h
      exact ET.lift (avoid P (clo_facet F) m fi fj (fun k => hi (k ▸ m1)) (fun k => hj (k ▸ m1))) (fun w hw k => hw.2 (sep F w k m m1 hw.1 m2))
    · push Not at h
      exact ET.lift (reach P (clo_facet F) fi fj) (fun w hw k => h w k hw)
  obtain ⟨F, hF⟩ := on_facet P i
  obtain ⟨F', hF'⟩ := on_facet P j
  have K : ∀ F'', Relation.ReflTransGen (ET l x Set.univ) F F'' → ∀ j, j ∉ Mk → l F'' ⬝ᵥ x j = 0 → Relation.ReflTransGen (ET x l Mkᶜ) i j := fun F'' h => by
    induction h with
    | refl => exact fun j hj fj => one F i j hi hj hF fj
    | tail _ h ih =>
      rename_i G G' _
      intro j hj fj
      obtain ⟨a, b, ab, ⟨a1, a2⟩, b1, b2⟩ := edge_two (Pol.dual P) h.2.1
      rw [dotProduct_comm] at a1 a2 b1 b2
      have : ∃ v, v ∉ Mk ∧ l G ⬝ᵥ x v = 0 ∧ l G' ⬝ᵥ x v = 0 := by
        by_cases k : a ∈ Mk
        · exact ⟨b, fun k' => ab (sep G a k b k' a1 b1), b1, b2⟩
        · exact ⟨a, k, a1, a2⟩
      obtain ⟨v, v1, v2, v3⟩ := this
      exact (ih v v1 v2).trans (one G' v j v1 hj v3 fj)
  exact K F' (reach (Pol.dual P) clo_univ trivial trivial) j hj hF'

end

end PT4.Jc
