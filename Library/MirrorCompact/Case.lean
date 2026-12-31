/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorCompact.Lift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the result that a 4-polytope with a mirror and a compact component of classes has at most nine vertices. Written from the Lean proof.

nine and six. A cone of dimension 5 with 6 facets has one linear relation between its facet forms. A vertex misses one facet whose coefficient is 0, or two facets whose coefficients have different signs. So the table is known from the signs. With a facets of sign +, b of sign - and z of sign 0 the number of the vertices is a b + z, and this is at most 9 for a + b + z <= 6.
Fold.main. Let F be the base of the folded prism, f0 and f2 the numbers of its vertices and facets, m the height form and G the set m = 0. If f2 <= 4, the prism has at most 6 facets. If f0 = 4, then f2 <= 4. If f0 >= 6 and f2 >= 6, the base has a slide, and the prism has an escaping path. Let f2 = 5 (caseL). If a facet of F is in G, there are at most 6 facets. If not, let sum c_l h_l = 0 be the relation of the facet forms and m = sum mu_l h_l with mu_l >= 0. At least two of the mu_l are not 0. If there are two indices with mu_l and c_l not 0, a move of the height form along these gives an escaping path. If not, exactly two mu_l are not 0, and one of them has c_l = 0. Then F is a square pyramid, G is an edge of the square, and the table is TA; its matrix is unique. Let f0 = 5 and f2 >= 6 (caseJ). In the relation sum c_j q_j = 0 of the vertices no coefficient is 0. The form m is not 0 at some vertex with c > 0 and at some vertex with c < 0. If it is not 0 at a third vertex, there is a move and an escaping path. If it is, F is a triangular bipyramid and G is the facet that misses these two vertices; the table is TB, and its matrix is unique.
refl_facet and refl_one. A cone with a reflection whose closed positive side is a facet is a folded prism over this facet. The case with one vertex on the positive side is the polar case: exchange vertices and facets.
iso. Two cones with the same matrix of values, up to positive factors of rows and columns, differ by a linear bijection: a basis of vertices goes to the corresponding basis, and the values of the forms determine the other vertices.

=== STATEMENTS
* Fold.main : The matrix of the values of the facet forms at the vertices of a folded prism over the cone of a 3-polytope has an escaping path, or the prism has at most 6 facets, or the matrix is unique for its zeros and signs, with one of two explicit tables, and the numbers of facets and vertices are bounded.
* Cfg.nine : The cone of a 4-polytope with at most 6 facets has at most 9 vertices.
* Cfg.six : The cone of a 4-polytope with 6 facets has signs +, -, 0 at its facets, at least two + and at least two -, such that the sets of the facets that do not contain a vertex are exactly the single facets of sign 0 and the pairs of a + facet and a - facet.
* Cfg.refl_facet : Let a linear reflection take the vertices of the cone of a 4-polytope to vertices, up to positive factors, and let the vertices on the closed positive side be the vertices of a facet. Then the matrix has an escaping path, or there are at most 6 facets, or the matrix is unique with one of the two explicit tables, at most 7 facets and at most 9 vertices.
* Cfg.refl_one : The polar statement, for a reflection with exactly one vertex on the positive side.
* Cfg.iso : Two cones whose matrices of values are equal up to positive factors of the rows and of the columns differ by a linear bijection and positive factors of the vertices.
-/

/-! # Mirror compact: case

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

section

variable {ι κ J L F : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype L] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  {x : ι → F × ℝ} {y : κ → Dual ℝ (F × ℝ)} {q : J → F} {h : L → Dual ℝ F} {m : Dual ℝ F} {r : ι → J} {ε : ι → ℝ}

/-- the table T (rows: the facets that do not contain the vertex) describes the matrix S -/
def Tab {ι κ : Type} {n : ℕ} (S : ι → κ → ℝ) (T : Fin n → Finset (Fin 7)) : Prop :=
  ∃ e : Fin 7 → κ, Function.Surjective e ∧ (∀ a, ∃ i, Row S e i (T a)) ∧ ∀ i, ∃ a, Row S e i (T a)

theorem Tab.scale {ι κ : Type} {n : ℕ} {S S₁ : ι → κ → ℝ} {T : Fin n → Finset (Fin 7)} (h : Tab S T) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (e : ∀ i k, S₁ i k = c i * S i k) : Tab S₁ T := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have key : ∀ i s, Row S g i s → Row S₁ g i s := fun i s hr j =>
    ⟨fun q => by rw [e]; exact mul_pos (hc i) ((hr j).1 q), fun q => by rw [e, (hr j).2 q, mul_zero]⟩
  exact ⟨g, h1, fun a => (h2 a).imp fun i => key i _, fun i => (h3 i).imp fun a => key i _⟩

/-- the folded prism over the square pyramid at an edge of the square: 8 vertices, 7 facets -/
def TA : Fin 8 → Finset (Fin 7) := ![{2, 0}, {2, 1}, {4, 5}, {4, 6}, {3, 5, 0}, {3, 5, 1}, {3, 6, 0}, {3, 6, 1}]

/-- the folded prism over the triangular bipyramid at a facet: 7 vertices, 7 facets -/
def TB : Fin 7 → Finset (Fin 7) := ![{3, 5, 2}, {3, 4}, {5, 6}, {4, 6, 0}, {4, 6, 1}, {2, 0}, {2, 1}]

theorem negrel {κ E : Type} [Fintype κ] [AddCommGroup E] [Module ℝ E] {c : κ → ℝ} {v : κ → Dual ℝ E} (h : ∑ k, c k • v k = 0) : ∑ k, (-c) k • v k = 0 := by
  refine LinearMap.ext fun z => ?_
  have := LinearMap.congr_fun h z
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at this ⊢
  exact this

theorem fin7_cases {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : ∀ a : Fin 5, P a.succ.succ) (j : Fin 7) : P j := by
  refine Fin.cases h0 (fun j => ?_) j
  exact Fin.cases h1 (fun a => h2 a) j

/-- a row of the slack matrix on seven named facets -/
theorem Fold.row (P : Fold x q m r ε) (C : Cfg x y) (e : Fin 7 → κ) (L5 : Fin 5 → L) (h0 : CapP x y q m r ε (e 0) 1) (h1 : CapP x y q m r ε (e 1) (-1))
    (hs : ∀ a : Fin 5, SideP x y q h r (e a.succ.succ) (L5 a)) (i : ι) (s₀ : Finset (Fin 5)) (Z : ∀ a, h (L5 a) (q (r i)) = 0 ↔ a ∉ s₀) (s : Finset (Fin 7))
    (hss : ∀ a : Fin 5, a.succ.succ ∈ s ↔ a ∈ s₀)
    (hc : (m (q (r i)) = 0 ∧ 0 ∉ s ∧ 1 ∉ s) ∨ (m (q (r i)) ≠ 0 ∧ ε i = 1 ∧ 0 ∈ s ∧ 1 ∉ s) ∨ (m (q (r i)) ≠ 0 ∧ ε i = -1 ∧ 0 ∉ s ∧ 1 ∈ s)) : Row (sl x y) e i s := by
  have key : ∀ j, y (e j) (x i) = 0 ↔ j ∉ s := by
    refine fin7_cases ?_ ?_ fun a => ?_
    · rw [h0 i]
      rcases hc with ⟨a, b, -⟩ | ⟨a, b, c, -⟩ | ⟨a, b, c, -⟩
      · exact iff_of_true (Or.inl a) b
      · exact iff_of_false (fun w => by rcases w with w | w; exacts [a w, by rw [b] at w; norm_num at w]) (not_not.2 c)
      · exact iff_of_true (Or.inr b) c
    · rw [h1 i]
      rcases hc with ⟨a, -, b⟩ | ⟨a, b, -, c⟩ | ⟨a, b, -, c⟩
      · exact iff_of_true (Or.inl a) b
      · exact iff_of_true (Or.inr (by rw [b]; norm_num)) c
      · exact iff_of_false (fun w => by rcases w with w | w; exacts [a w, by rw [b] at w; norm_num at w]) (not_not.2 c)
    · rw [hs a i, Z, hss]
  exact fun j => ⟨fun hj => lt_of_le_of_ne (C.nn i _) fun w => (key j).1 w.symm hj, fun hj => (key j).2 hj⟩

/-- five vertices force five facets if one coefficient of the relation is 0 -/
theorem Cfg.five (B : Cfg q h) (hd : finrank ℝ F + 1 = Fintype.card J) (h5 : Fintype.card J = 5) {c : J → ℝ} (c0 : c ≠ 0) (hc : ∑ j, c j • Dual.eval ℝ F (q j) = 0) (z : J) (hz : c z = 0) :
    Fintype.card L ≤ 5 := by
  have hd' : finrank ℝ (Dual ℝ F) + 1 = Fintype.card J := by rw [Subspace.dual_finrank_eq]; exact hd
  have B' := B.swap
  obtain ⟨⟨p, p0⟩, n, n0⟩ := B'.pn hd' c0 hc
  obtain ⟨p', p1, p2⟩ := B'.two' hd' c0 hc p p0
  have c0' : -c ≠ 0 := neg_ne_zero.2 c0
  have hc' : ∑ j, (-c) j • Dual.eval ℝ F (q j) = 0 := negrel hc
  obtain ⟨n', n1, n2⟩ := B'.two' hd' c0' hc' n (by simpa using n0)
  have n2' : c n' < 0 := by simpa using n2
  have ne : ∀ {u v : J}, c u ≠ c v → u ≠ v := fun a e => a (by rw [e])
  have hs := surj5 ![z, p, p', n, n'] (inj5 z p p' n n' (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) p1.symm (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) n1.symm) h5
  obtain ⟨Rz, hz'⟩ := B'.apex hd' c0 hc z hz
  obtain ⟨R1, h1⟩ := B'.pair hd' c0 hc p n p0 n0
  obtain ⟨R2, h2⟩ := B'.pair hd' c0 hc p n' p0 n2'
  obtain ⟨R3, h3⟩ := B'.pair hd' c0 hc p' n p2 n0
  obtain ⟨R4, h4⟩ := B'.pair hd' c0 hc p' n' p2 n2'
  have : Function.Surjective ![Rz, R1, R2, R3, R4] := fun R => by
    rcases B'.cls hd' c0 hc R with ⟨u, u0, hu⟩ | ⟨u, v, u0, v0, hu⟩
    · refine ⟨0, B.irr _ _ fun j hj => (hu j).2 ?_⟩
      have : u = z := by
        obtain ⟨a, ha⟩ := hs u
        fin_cases a
        · exact ha.symm
        all_goals (exfalso; subst ha; simp at u0; linarith)
      rw [this]; exact (hz' j).1 hj
    · have hu' : u = p ∨ u = p' := by
        obtain ⟨a, ha⟩ := hs u
        fin_cases a
        · exfalso; subst ha; simp at u0; linarith
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
        all_goals (exfalso; subst ha; simp at u0; linarith)
      have hv' : v = n ∨ v = n' := by
        obtain ⟨a, ha⟩ := hs v
        fin_cases a
        · exfalso; subst ha; simp at v0; linarith
        · exfalso; subst ha; simp at v0; linarith
        · exfalso; subst ha; simp at v0; linarith
        · exact Or.inl ha.symm
        · exact Or.inr ha.symm
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact ⟨1, B.irr _ _ fun j hj => (hu j).2 ((h1 j).1 hj)⟩
      · exact ⟨2, B.irr _ _ fun j hj => (hu j).2 ((h2 j).1 hj)⟩
      · exact ⟨3, B.irr _ _ fun j hj => (hu j).2 ((h3 j).1 hj)⟩
      · exact ⟨4, B.irr _ _ fun j hj => (hu j).2 ((h4 j).1 hj)⟩
  simpa using Fintype.card_le_of_surjective _ this

/-- at most four vertices: at most as many facets as vertices -/
theorem Cfg.simplex (B : Cfg q h) (h4 : Fintype.card J ≤ finrank ℝ F) : Fintype.card L ≤ Fintype.card J := by
  classical
  have hli : LinearIndependent ℝ q := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank B.span.ge ?_
    have := finrank_range_le_card (R := ℝ) q
    rw [Set.finrank, B.span, finrank_top] at this
    omega
  let b := Basis.mk hli B.span.ge
  have hb : ∀ i j, b.coord i (q j) = if j = i then 1 else 0 := fun i j => by
    have : q j = b j := (Basis.mk_apply hli B.span.ge j).symm
    rw [this, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have key : ∀ R, ∃ j, ∀ i, h R (q i) = 0 ↔ i ≠ j := fun R => by
    obtain ⟨j, hj⟩ : ∃ j, h R (q j) ≠ 0 := by
      by_contra w; push Not at w; exact B.ne R (B.zero _ _ w)
    obtain ⟨a, ha⟩ := B.rk R (b.coord j) fun i hi => by rw [hb, ite_eq_right]; intro e; exact hj (by rw [← e]; exact hi)
    have ev : ∀ i, (if i = j then (1:ℝ) else 0) = a * h R (q i) := fun i => by rw [← hb, ha]; rfl
    have a0 : a ≠ 0 := fun e => by have := ev j; rw [e, zero_mul, ite_eq_left rfl] at this; norm_num at this
    refine ⟨j, fun i => ⟨fun hi e => hj (by rw [← e]; exact hi), fun hi => ?_⟩⟩
    have := ev i
    rw [ite_eq_right hi] at this
    exact (mul_eq_zero.1 this.symm).resolve_left a0
  choose f hf using key
  exact Fintype.card_le_of_injective f fun R R' e => B.irr R R' fun i hi => (hf R' i).2 (by rw [← e]; exact (hf R i).1 hi)

/-- at most one facet more than the simplex: at most 9 vertices (dimension 4) -/
theorem Cfg.nine {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 5) (h6 : Fintype.card κ ≤ 6) :
    Fintype.card ι ≤ 9 := by
  classical
  have h5 : 5 ≤ Fintype.card κ := by
    have := finrank_range_le_card (R := ℝ) y
    rw [Set.finrank, C.spand, finrank_top, Subspace.dual_finrank_eq, hd] at this
    exact this
  have hd' : ∀ n, Fintype.card κ = n + 1 → 0 < n := fun n _ => by omega
  by_cases h : Fintype.card κ = 5
  · have := C.swap.simplex (by rw [Subspace.dual_finrank_eq]; omega)
    omega
  have hd6 : finrank ℝ E + 1 = Fintype.card κ := by omega
  obtain ⟨c, c0, hc⟩ := Cfg.rel hd6 y
  have key : ∀ i, ∃ u : κ × κ, ((c u.1 = 0 ∧ u.2 = u.1) ∨ (0 < c u.1 ∧ c u.2 < 0)) ∧ ∀ k, y k (x i) = 0 ↔ k ≠ u.1 ∧ k ≠ u.2 := fun i => by
    rcases C.cls hd6 c0 hc i with ⟨z, z0, hz⟩ | ⟨p, n, p0, n0, hpn⟩
    · exact ⟨(z, z), Or.inl ⟨z0, rfl⟩, fun k => (hz k).trans (and_self_iff).symm⟩
    · exact ⟨(p, n), Or.inr ⟨p0, n0⟩, hpn⟩
  choose f f1 f2 using key
  have inj : Function.Injective f := fun i i' e => C.irrd i i' fun k hk => (f2 i' k).2 (by rw [← e]; exact (f2 i k).1 hk)
  let P := Finset.univ.filter fun k => 0 < c k
  let N := Finset.univ.filter fun k => c k < 0
  let Z := Finset.univ.filter fun k => c k = 0
  have h1 : Finset.univ.image f ⊆ (P ×ˢ N) ∪ Z.image fun z => (z, z) := fun u hu => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rcases f1 i with ⟨a, b⟩ | ⟨a, b⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(f i).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, Prod.ext rfl b.symm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b⟩⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Finset.card_product] at h2
  have h3 : (Z.image fun z => (z, z)).card ≤ Z.card := Finset.card_image_le
  have h4 : P.card + N.card + Z.card ≤ 6 := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans h6
    · rw [Finset.disjoint_left]; intro k hk hk'
      rcases Finset.mem_union.1 hk with a | a <;> have a := (Finset.mem_filter.1 a).2 <;> have b := (Finset.mem_filter.1 hk').2 <;> linarith
    · rw [Finset.disjoint_left]; intro k hk hk'
      have a := (Finset.mem_filter.1 hk).2; have b := (Finset.mem_filter.1 hk').2; linarith
  generalize P.card = a at *; generalize N.card = b at *; generalize Z.card = z at *
  have : a ≤ 6 := by omega
  have : b ≤ 6 := by omega
  interval_cases a <;> interval_cases b <;> omega

/-- N i k: the vertex i is not on the facet k. The table of a polytope with one facet more than a simplex: the facets have signs, and the vertices are the pairs (+,-) and the single facets with sign 0 -/
def Six {ι κ : Type} (N : ι → κ → Prop) (σ : κ → SignType) : Prop :=
  (∃ p p', p ≠ p' ∧ σ p = 1 ∧ σ p' = 1) ∧ (∃ n n', n ≠ n' ∧ σ n = -1 ∧ σ n' = -1) ∧
    ∀ A : Set κ, (∃ i, ∀ k, N i k ↔ k ∈ A) ↔ (∃ z, σ z = 0 ∧ A = {z}) ∨ ∃ p n, σ p = 1 ∧ σ n = -1 ∧ A = {p, n}

theorem Cfg.six {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E + 1 = Fintype.card κ) : ∃ σ, Six (fun i k => sl x y i k ≠ 0) σ := by
  obtain ⟨c, c0, hc⟩ := Cfg.rel hd y
  obtain ⟨⟨p, p0⟩, n, n0⟩ := C.pn hd c0 hc
  obtain ⟨p', p1, p2⟩ := C.two' hd c0 hc p p0
  obtain ⟨n', n1, n2⟩ := C.two' hd (neg_ne_zero.2 c0) (negrel hc) n (by simpa using n0)
  have n2' : c n' < 0 := by simpa using n2
  have h1 : ∀ z (A : Set κ), A = {z} → ∀ i, (∀ k, y k (x i) = 0 ↔ k ≠ z) ↔ ∀ k, sl x y i k ≠ 0 ↔ k ∈ A := fun z A hA i => forall_congr' fun k => by
    rw [hA, Set.mem_singleton_iff]; show (y k (x i) = 0 ↔ ¬ k = z) ↔ (¬ y k (x i) = 0 ↔ k = z); tauto
  have h2 : ∀ a b (A : Set κ), A = {a, b} → ∀ i, (∀ k, y k (x i) = 0 ↔ k ≠ a ∧ k ≠ b) ↔ ∀ k, sl x y i k ≠ 0 ↔ k ∈ A := fun a b A hA i => forall_congr' fun k => by
    rw [hA, Set.mem_insert_iff, Set.mem_singleton_iff]; show (y k (x i) = 0 ↔ ¬ k = a ∧ ¬ k = b) ↔ (¬ y k (x i) = 0 ↔ k = a ∨ k = b); tauto
  refine ⟨fun k => SignType.sign (c k), ⟨p, p', p1.symm, sign_pos p0, sign_pos p2⟩, ⟨n, n', n1.symm, sign_neg n0, sign_neg n2'⟩, fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    rcases C.cls hd c0 hc i with ⟨z, z0, hz⟩ | ⟨a, b, a0, b0, hab⟩
    · refine Or.inl ⟨z, by show SignType.sign (c z) = 0; rw [z0, sign_zero], ?_⟩
      ext k; rw [← hi k]; exact (h1 z {z} rfl i).1 hz k
    · refine Or.inr ⟨a, b, sign_pos a0, sign_neg b0, ?_⟩
      ext k; rw [← hi k]; exact (h2 a b {a, b} rfl i).1 hab k
  · rintro (⟨z, z0, hA⟩ | ⟨a, b, a0, b0, hA⟩)
    · obtain ⟨i, hi⟩ := C.apex hd c0 hc z (sign_eq_zero_iff.1 z0)
      exact ⟨i, (h1 z A hA i).1 hi⟩
    · obtain ⟨i, hi⟩ := C.pair hd c0 hc a b (sign_eq_one_iff.1 a0) (sign_eq_neg_one_iff.1 b0)
      exact ⟨i, (h2 a b A hA i).1 hi⟩

variable (P : Fold x q m r ε) (B : Cfg q h) (C : Cfg x y) (hd : finrank ℝ F = 4)

include P B C hd

/-- the move of m in terms of the relation of the five facets -/
theorem Fold.escL (h5 : Fintype.card L = 5) {c : L → ℝ} (c0 : c ≠ 0) (hc : ∑ k, c k • h k = 0) {μ : L → ℝ} (μ0 : ∀ l, 0 ≤ μ l) (hμ : ∀ j, m (q j) = ∑ l, μ l * h l (q j))
    (l l' z : L) (s1 : c l * c l' < 0) (s2 : c l * c z < 0) (hz : z ≠ l') (m1 : μ l' ≠ 0) (m2 : μ l ≠ 0 ∨ μ z ≠ 0) : Esc 5 (sl x y) := by
  have hd' : finrank ℝ F + 1 = Fintype.card L := by omega
  have pr : ∀ a b, c a * c b < 0 → ∃ i, ∀ k, h k (q i) = 0 ↔ k ≠ a ∧ k ≠ b := fun a b hab => by
    rcases mul_neg_iff.1 hab with ⟨u, v⟩ | ⟨u, v⟩
    · exact B.pair hd' c0 hc a b u v
    · obtain ⟨i, hi⟩ := B.pair hd' c0 hc b a v u
      exact ⟨i, fun k => (hi k).trans and_comm⟩
  have mz : ∀ j, m (q j) = 0 → ∀ l, μ l ≠ 0 → h l (q j) = 0 := fun j hj l hl => by
    rw [hμ] at hj
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (μ0 R) (B.nn _ _)).1 hj l (Finset.mem_univ _))).resolve_left hl
  obtain ⟨u, hu⟩ := pr l l' s1
  obtain ⟨v, hv⟩ := pr l z s2
  have ll' : l' ≠ l := fun e => by rw [e] at s1; nlinarith [mul_self_nonneg (c l)]
  refine P.of_move hd B C (h l') (fun j => B.nn _ _) (fun j hj => mz j hj l' m1) l u v (fun e => ?_) (fun e => ?_) (fun e => ((hu l).1 e).1 rfl) (fun e => ((hv l).1 e).1 rfl) (fun e => ((hu l').1 e).2 rfl)
    ((hv l').2 ⟨ll', hz.symm⟩)
  · exact ((hu l').1 (mz u e l' m1)).2 rfl
  · rcases m2 with m2 | m2
    · exact ((hv l).1 (mz v e l m2)).1 rfl
    · exact ((hv z).1 (mz v e z m2)).2 rfl

theorem Fold.mem_e (e : Fin 7 → κ) (L5 : Fin 5 → L) (h0 : CapP x y q m r ε (e 0) 1) (h1 : CapP x y q m r ε (e 1) (-1))
    (hs : ∀ a : Fin 5, SideP x y q h r (e a.succ.succ) (L5 a)) (hsurj : ∀ R, (∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) → ∃ a, L5 a = R) : Function.Surjective e := by
  intro k
  rcases P.facets B C k with ⟨R, h2, h3⟩ | h2 | h2
  · obtain ⟨a, rfl⟩ := hsurj R h2
    exact ⟨a.succ.succ, C.irr _ _ fun i hi => (h3 i).2 ((hs a i).1 hi)⟩
  · exact ⟨0, C.irr _ _ fun i hi => (h2 i).2 ((h0 i).1 hi)⟩
  · exact ⟨1, C.irr _ _ fun i hi => (h2 i).2 ((h1 i).1 hi)⟩

/-- the square pyramid at an edge of the square -/
theorem Fold.tableA (h5 : Fintype.card L = 5) {c : L → ℝ} (c0 : c ≠ 0) (hc : ∑ k, c k • h k = 0) {μ : L → ℝ} (μ0 : ∀ l, 0 ≤ μ l) (hμ : ∀ j, m (q j) = ∑ l, μ l * h l (q j))
    (hR : ∀ R, ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) (z p : L) (z0 : c z = 0) (p0 : 0 < c p) (hs : ∀ l, μ l ≠ 0 ↔ l = z ∨ l = p) :
    Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card J ≤ 5 ∧ (∃ j, m (q j) = 0) ∧ Tab (sl x y) TA := by
  classical
  have hd' : finrank ℝ F + 1 = Fintype.card L := by omega
  obtain ⟨-, n, n0⟩ := B.pn hd' c0 hc
  obtain ⟨p', p1, p2⟩ := B.two' hd' c0 hc p p0
  have c0' : -c ≠ 0 := neg_ne_zero.2 c0
  have hc' : ∑ j, (-c) j • h j = 0 := negrel hc
  obtain ⟨n', n1, n2⟩ := B.two' hd' c0' hc' n (by simpa using n0)
  have n2' : c n' < 0 := by simpa using n2
  have ne : ∀ {u v : L}, c u ≠ c v → u ≠ v := fun a e => a (by rw [e])
  have inj := inj5 z p p' n n' (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) p1.symm (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) n1.symm
  have hsj := surj5 _ inj h5
  let L5 : Fin 5 → L := ![z, p, p', n, n']
  obtain ⟨k0, h0⟩ := P.capP B C 1 (Or.inl rfl)
  obtain ⟨k1, h1⟩ := P.capP B C (-1) (Or.inr rfl)
  choose ks hks using fun a : Fin 5 => P.sideP B C (L5 a) (hR _)
  let e : Fin 7 → κ := Fin.cons k0 (Fin.cons k1 ks)
  have mz : ∀ j, m (q j) = 0 ↔ h z (q j) = 0 ∧ h p (q j) = 0 := fun j => by
    rw [hμ, Finset.sum_eq_zero_iff_of_nonneg fun R _ => mul_nonneg (μ0 R) (B.nn _ _)]
    constructor
    · exact fun w => ⟨(mul_eq_zero.1 (w z (Finset.mem_univ _))).resolve_left ((hs z).2 (Or.inl rfl)), (mul_eq_zero.1 (w p (Finset.mem_univ _))).resolve_left ((hs p).2 (Or.inr rfl))⟩
    · intro w l _
      by_cases hl : μ l = 0
      · rw [hl, zero_mul]
      · rcases (hs l).1 hl with rfl | rfl
        · rw [w.1, mul_zero]
        · rw [w.2, mul_zero]
  have Z2 : ∀ j a b, (∀ k, h k (q j) = 0 ↔ k ≠ L5 a ∧ k ≠ L5 b) → ∀ u, h (L5 u) (q j) = 0 ↔ u ∉ ({a, b} : Finset (Fin 5)) := fun j a b w u => by
    rw [w, inj.ne_iff, inj.ne_iff]; simp
  have Z1 : ∀ j a, (∀ k, h k (q j) = 0 ↔ k ≠ L5 a) → ∀ u, h (L5 u) (q j) = 0 ↔ u ∉ ({a} : Finset (Fin 5)) := fun j a w u => by
    rw [w, inj.ne_iff]; simp
  obtain ⟨a, ha⟩ := B.apex hd' c0 hc z z0
  obtain ⟨b, hb⟩ := B.pair hd' c0 hc p' n p2 n0
  obtain ⟨b', hb'⟩ := B.pair hd' c0 hc p' n' p2 n2'
  obtain ⟨d, hd2⟩ := B.pair hd' c0 hc p n p0 n0
  have am : m (q a) ≠ 0 := fun w => (ha z).1 ((mz a).1 w).1 rfl
  have dm : m (q d) ≠ 0 := fun w => ((hd2 p).1 ((mz d).1 w).2).1 rfl
  have bm : m (q b) = 0 := (mz b).2 ⟨(hb z).2 ⟨ne (by linarith), ne (by linarith)⟩, (hb p).2 ⟨p1.symm, ne (by linarith)⟩⟩
  have bm' : m (q b') = 0 := (mz b').2 ⟨(hb' z).2 ⟨ne (by linarith), ne (by linarith)⟩, (hb' p).2 ⟨p1.symm, ne (by linarith)⟩⟩
  obtain ⟨i0, e0, s0⟩ := P.ex a 1 (Or.inl rfl)
  obtain ⟨i1, e1, s1⟩ := P.ex a (-1) (Or.inr rfl)
  obtain ⟨i2, e2, -⟩ := P.ex b 1 (Or.inl rfl)
  obtain ⟨i3, e3, -⟩ := P.ex b' 1 (Or.inl rfl)
  obtain ⟨i4, e4, s4⟩ := P.ex d 1 (Or.inl rfl)
  have hd5 : finrank ℝ (F × ℝ) = 5 := by rw [finrank_prod, hd, finrank_self]
  have hse := P.mem_e B C hd e L5 h0 h1 hks fun R _ => hsj R
  refine ⟨?_, by simpa using Fintype.card_le_of_surjective _ hse, B.swap.five (by rw [Subspace.dual_finrank_eq]; exact hd') h5 c0 (LinearMap.ext fun f => ?_) z z0, ⟨b, bm⟩, e, hse, ?_, ?_⟩
  rotate_left
  · have := congrArg f hc
    simpa using this
  · obtain ⟨b2, hb2⟩ := B.pair hd' c0 hc p n' p0 n2'
    have dm2 : m (q b2) ≠ 0 := fun w => ((hb2 p).1 ((mz b2).1 w).2).1 rfl
    obtain ⟨i5, e5, s5⟩ := P.ex d (-1) (Or.inr rfl)
    obtain ⟨i6, e6, s6⟩ := P.ex b2 1 (Or.inl rfl)
    obtain ⟨i7, e7, s7⟩ := P.ex b2 (-1) (Or.inr rfl)
    intro u
    fin_cases u
    · exact ⟨i0, P.row C e L5 h0 h1 hks i0 {0} (by rw [e0]; exact Z1 a 0 ha) _ (by decide) (Or.inr (Or.inl ⟨by rw [e0]; exact am, s0.resolve_right am, by decide, by decide⟩))⟩
    · exact ⟨i1, P.row C e L5 h0 h1 hks i1 {0} (by rw [e1]; exact Z1 a 0 ha) _ (by decide) (Or.inr (Or.inr ⟨by rw [e1]; exact am, s1.resolve_right am, by decide, by decide⟩))⟩
    · exact ⟨i2, P.row C e L5 h0 h1 hks i2 {2, 3} (by rw [e2]; exact Z2 b 2 3 hb) _ (by decide) (Or.inl ⟨by rw [e2]; exact bm, by decide, by decide⟩)⟩
    · exact ⟨i3, P.row C e L5 h0 h1 hks i3 {2, 4} (by rw [e3]; exact Z2 b' 2 4 hb') _ (by decide) (Or.inl ⟨by rw [e3]; exact bm', by decide, by decide⟩)⟩
    · exact ⟨i4, P.row C e L5 h0 h1 hks i4 {1, 3} (by rw [e4]; exact Z2 d 1 3 hd2) _ (by decide) (Or.inr (Or.inl ⟨by rw [e4]; exact dm, s4.resolve_right dm, by decide, by decide⟩))⟩
    · exact ⟨i5, P.row C e L5 h0 h1 hks i5 {1, 3} (by rw [e5]; exact Z2 d 1 3 hd2) _ (by decide) (Or.inr (Or.inr ⟨by rw [e5]; exact dm, s5.resolve_right dm, by decide, by decide⟩))⟩
    · exact ⟨i6, P.row C e L5 h0 h1 hks i6 {1, 4} (by rw [e6]; exact Z2 b2 1 4 hb2) _ (by decide) (Or.inr (Or.inl ⟨by rw [e6]; exact dm2, s6.resolve_right dm2, by decide, by decide⟩))⟩
    · exact ⟨i7, P.row C e L5 h0 h1 hks i7 {1, 4} (by rw [e7]; exact Z2 b2 1 4 hb2) _ (by decide) (Or.inr (Or.inr ⟨by rw [e7]; exact dm2, s7.resolve_right dm2, by decide, by decide⟩))⟩
  · intro i
    rcases B.cls hd' c0 hc (r i) with ⟨u, u0, hu⟩ | ⟨u, v, u0, v0, hu⟩
    · obtain ⟨u, rfl⟩ := hsj u
      have u1 : u = 0 := by
        fin_cases u
        · rfl
        all_goals (exfalso; simp at u0; linarith)
      subst u1
      have mi : m (q (r i)) ≠ 0 := fun w => (hu z).1 ((mz _).1 w).1 rfl
      rcases P.sg i with w | w
      · exact ⟨0, P.row C e L5 h0 h1 hks i {0} (Z1 _ 0 hu) _ (by decide) (Or.inr (Or.inl ⟨mi, w, by decide, by decide⟩))⟩
      · exact ⟨1, P.row C e L5 h0 h1 hks i {0} (Z1 _ 0 hu) _ (by decide) (Or.inr (Or.inr ⟨mi, w, by decide, by decide⟩))⟩
    · obtain ⟨u, rfl⟩ := hsj u
      obtain ⟨v, rfl⟩ := hsj v
      have u1 : u = 1 ∨ u = 2 := by
        fin_cases u
        · exfalso; simp at u0; linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals (exfalso; simp at u0; linarith)
      have v1 : v = 3 ∨ v = 4 := by
        fin_cases v
        · exfalso; simp at v0; linarith
        · exfalso; simp at v0; linarith
        · exfalso; simp at v0; linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      have pz : ∀ a b, (∀ k, h k (q (r i)) = 0 ↔ k ≠ L5 a ∧ k ≠ L5 b) → (m (q (r i)) = 0 ↔ (0 ∉ ({a, b} : Finset (Fin 5)) ∧ 1 ∉ ({a, b} : Finset (Fin 5)))) := fun a b w => by
        rw [mz, ← Z2 _ a b w 0, ← Z2 _ a b w 1]; exact Iff.rfl
      rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl <;> rcases P.sg i with w | w
      · exact ⟨4, P.row C e L5 h0 h1 hks i {1, 3} (Z2 _ 1 3 hu) _ (by decide) (Or.inr (Or.inl ⟨fun w' => absurd ((pz 1 3 hu).1 w') (by decide), w, by decide, by decide⟩))⟩
      · exact ⟨5, P.row C e L5 h0 h1 hks i {1, 3} (Z2 _ 1 3 hu) _ (by decide) (Or.inr (Or.inr ⟨fun w' => absurd ((pz 1 3 hu).1 w') (by decide), w, by decide, by decide⟩))⟩
      · exact ⟨6, P.row C e L5 h0 h1 hks i {1, 4} (Z2 _ 1 4 hu) _ (by decide) (Or.inr (Or.inl ⟨fun w' => absurd ((pz 1 4 hu).1 w') (by decide), w, by decide, by decide⟩))⟩
      · exact ⟨7, P.row C e L5 h0 h1 hks i {1, 4} (Z2 _ 1 4 hu) _ (by decide) (Or.inr (Or.inr ⟨fun w' => absurd ((pz 1 4 hu).1 w') (by decide), w, by decide, by decide⟩))⟩
      · exact ⟨2, P.row C e L5 h0 h1 hks i {2, 3} (Z2 _ 2 3 hu) _ (by decide) (Or.inl ⟨(pz 2 3 hu).2 (by decide), by decide, by decide⟩)⟩
      · exact ⟨2, P.row C e L5 h0 h1 hks i {2, 3} (Z2 _ 2 3 hu) _ (by decide) (Or.inl ⟨(pz 2 3 hu).2 (by decide), by decide, by decide⟩)⟩
      · exact ⟨3, P.row C e L5 h0 h1 hks i {2, 4} (Z2 _ 2 4 hu) _ (by decide) (Or.inl ⟨(pz 2 4 hu).2 (by decide), by decide, by decide⟩)⟩
      · exact ⟨3, P.row C e L5 h0 h1 hks i {2, 4} (Z2 _ 2 4 hu) _ (by decide) (Or.inl ⟨(pz 2 4 hu).2 (by decide), by decide, by decide⟩)⟩
  refine C.uniqA hd5 e hse i0 i1 i2 i3 i4 ?_ ?_ ?_ ?_ ?_
  · exact P.row C e L5 h0 h1 hks i0 {0} (by rw [e0]; exact Z1 a 0 ha) _ (by decide) (Or.inr (Or.inl ⟨by rw [e0]; exact am, s0.resolve_right am, by decide, by decide⟩))
  · exact P.row C e L5 h0 h1 hks i1 {0} (by rw [e1]; exact Z1 a 0 ha) _ (by decide) (Or.inr (Or.inr ⟨by rw [e1]; exact am, s1.resolve_right am, by decide, by decide⟩))
  · exact P.row C e L5 h0 h1 hks i2 {2, 3} (by rw [e2]; exact Z2 b 2 3 hb) _ (by decide) (Or.inl ⟨by rw [e2]; exact bm, by decide, by decide⟩)
  · exact P.row C e L5 h0 h1 hks i3 {2, 4} (by rw [e3]; exact Z2 b' 2 4 hb') _ (by decide) (Or.inl ⟨by rw [e3]; exact bm', by decide, by decide⟩)
  · exact P.row C e L5 h0 h1 hks i4 {1, 3} (by rw [e4]; exact Z2 d 1 3 hd2) _ (by decide) (Or.inr (Or.inl ⟨by rw [e4]; exact dm, s4.resolve_right dm, by decide, by decide⟩))

/-- five facets -/
theorem Fold.caseL (h5 : Fintype.card L = 5) : Esc 5 (sl x y) ∨ Fintype.card κ ≤ 6 ∨ (Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card J ≤ 5 ∧ (∃ j, m (q j) = 0) ∧ (Tab (sl x y) TA ∨ Tab (sl x y) TB)) := by
  classical
  have hd' : finrank ℝ F + 1 = Fintype.card L := by omega
  by_cases hf : ∃ R, ∀ j, h R (q j) = 0 → m (q j) = 0
  · exact Or.inr (Or.inl (by have := (P.card_le B C).2 hf; omega))
  have hR : ∀ R, ∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0 := by push Not at hf; exact hf
  obtain ⟨c, c0, hc⟩ := Cfg.rel hd' h
  obtain ⟨μ, μ0, hμ'⟩ := B.gen m P.nn
  have hμ : ∀ j, m (q j) = ∑ l, μ l * h l (q j) := fun j => by rw [hμ']; simp
  have other : ∀ R, ∃ l, l ≠ R ∧ μ l ≠ 0 := fun R => by
    by_contra w; push Not at w
    obtain ⟨j, j1, j2⟩ := hR R
    refine j2 ?_
    rw [hμ]; exact Finset.sum_eq_zero fun l _ => by
      by_cases e : l = R
      · rw [e, j1, mul_zero]
      · rw [w l e, zero_mul]
  have neg : ∀ c : L → ℝ, ∑ k, c k • h k = 0 → ∑ k, (-c) k • h k = 0 := fun c hc => negrel hc
  by_cases h1 : ∃ l l', l ≠ l' ∧ c l ≠ 0 ∧ c l' ≠ 0 ∧ μ l ≠ 0 ∧ μ l' ≠ 0
  · left
    -- first for c l' < 0
    have key : ∀ c : L → ℝ, c ≠ 0 → ∑ k, c k • h k = 0 → ∀ l l', l ≠ l' → c l ≠ 0 → c l' < 0 → μ l ≠ 0 → μ l' ≠ 0 → Esc 5 (sl x y) := fun c c0 hc l l' hll h1 h2 m1 m2 => by
      rcases lt_or_gt_of_ne h1 with a | a
      · obtain ⟨⟨p, p0⟩, -⟩ := B.pn hd' c0 hc
        exact P.escL B C hd h5 c0 hc μ0 hμ p l' l (mul_neg_of_pos_of_neg p0 h2) (mul_neg_of_pos_of_neg p0 a) hll m2 (Or.inr m1)
      · obtain ⟨n, n1, n2⟩ := B.two' hd' (neg_ne_zero.2 c0) (neg c hc) l' (by simpa using h2)
        have n3 : c n < 0 := by simpa using n2
        exact P.escL B C hd h5 c0 hc μ0 hμ l l' n (mul_neg_of_pos_of_neg a h2) (mul_neg_of_pos_of_neg a n3) n1 m2 (Or.inl m1)
    obtain ⟨l, l', hll, a1, a2, m1, m2⟩ := h1
    rcases lt_or_gt_of_ne a2 with a | a
    · exact key c c0 hc l l' hll a1 a m1 m2
    · exact key (-c) (neg_ne_zero.2 c0) (neg c hc) l l' hll (by simpa using a1) (by simpa using a) m1 m2
  · right; right
    push Not at h1
    -- only one index has c = 0
    have one : ∀ u v, c u = 0 → c v = 0 → u = v := fun u v hu hv => by
      by_contra huv
      obtain ⟨⟨p, p0⟩, n, n0⟩ := B.pn hd' c0 hc
      obtain ⟨p', p1, p2⟩ := B.two' hd' c0 hc p p0
      obtain ⟨n', n1, n2⟩ := B.two' hd' (neg_ne_zero.2 c0) (neg c hc) n (by simpa using n0)
      have n2' : c n' < 0 := by simpa using n2
      have ne : ∀ {u v : L}, c u ≠ c v → u ≠ v := fun a e => a (by rw [e])
      obtain ⟨a, ha⟩ := surj5 ![u, p, p', n, n'] (inj5 _ _ _ _ _ (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) p1.symm (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) n1.symm) h5 v
      fin_cases a
      · exact huv ha
      all_goals (subst ha; simp at hv; linarith)
    obtain ⟨R⟩ : Nonempty L := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨l1, -, m1⟩ := other R
    obtain ⟨l2, l12, m2⟩ := other l1
    obtain ⟨z, p, zp, z0, p0, mz, mp⟩ : ∃ z p, z ≠ p ∧ c z = 0 ∧ c p ≠ 0 ∧ μ z ≠ 0 ∧ μ p ≠ 0 := by
      by_cases a : c l1 = 0
      · by_cases b : c l2 = 0
        · exact absurd (one l2 l1 b a) l12
        · exact ⟨l1, l2, l12.symm, a, b, m1, m2⟩
      · by_cases b : c l2 = 0
        · exact ⟨l2, l1, l12, b, a, m2, m1⟩
        · exact absurd m2 (not_not.2 (h1 l1 l2 l12.symm a b m1))
    have hs : ∀ l, μ l ≠ 0 ↔ l = z ∨ l = p := fun l => by
      constructor
      · intro w
        by_cases a : c l = 0
        · exact Or.inl (one l z a z0)
        · right; by_contra e; exact mp (h1 l p e a p0 w)
      · rintro (rfl | rfl); exacts [mz, mp]
    rcases lt_or_gt_of_ne p0 with a | a
    · obtain ⟨g1, g2, g3, g4, g5⟩ := P.tableA B C hd h5 (neg_ne_zero.2 c0) (neg c hc) μ0 hμ hR z p (by simpa using z0) (by simpa using a) hs
      exact ⟨g1, g2, g3, g4, Or.inl g5⟩
    · obtain ⟨g1, g2, g3, g4, g5⟩ := P.tableA B C hd h5 c0 hc μ0 hμ hR z p z0 a hs
      exact ⟨g1, g2, g3, g4, Or.inl g5⟩

/-- the bipyramid at a facet -/
theorem Fold.tableB (h5 : Fintype.card J = 5) {c : J → ℝ} (c0 : c ≠ 0) (hc : ∑ j, c j • Dual.eval ℝ F (q j) = 0) (b a t s1 s2 : J) (cb : 0 < c b) (ca : 0 < c a) (ct : c t < 0) (c1 : c s1 < 0) (c2 : c s2 < 0)
    (ba : b ≠ a) (t1 : t ≠ s1) (t2 : t ≠ s2) (s12 : s1 ≠ s2) (hm : ∀ j, m (q j) = 0 ↔ j ≠ b ∧ j ≠ t) :
    Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card J ≤ 5 ∧ (∃ j, m (q j) = 0) ∧ Tab (sl x y) TB := by
  classical
  have hd' : finrank ℝ (Dual ℝ F) + 1 = Fintype.card J := by rw [Subspace.dual_finrank_eq]; omega
  have B' := B.swap
  have ne : ∀ {u v : J}, c u ≠ c v → u ≠ v := fun a e => a (by rw [e])
  have inj := inj5 b a t s1 s2 ba (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) (ne (by linarith)) t1 t2 s12
  have hsj := surj5 _ inj h5
  let J5 : Fin 5 → J := ![b, a, t, s1, s2]
  let S : Fin 5 → Fin 5 := ![1, 1, 0, 1, 0]
  let T : Fin 5 → Fin 5 := ![2, 3, 3, 4, 4]
  have cS : ∀ u, 0 < c (J5 (S u)) := by intro u; fin_cases u; exacts [ca, ca, cb, ca, cb]
  have cT : ∀ u, c (J5 (T u)) < 0 := by intro u; fin_cases u; exacts [ct, c1, c1, c2, c2]
  choose L5 hL5 using fun u : Fin 5 => B'.pair hd' c0 hc (J5 (S u)) (J5 (T u)) (cS u) (cT u)
  have Z : ∀ u v, h (L5 u) (q (J5 v)) = 0 ↔ v ≠ S u ∧ v ≠ T u := fun u v => by
    have := hL5 u (J5 v)
    rw [inj.ne_iff, inj.ne_iff] at this
    exact this
  have M : ∀ v, m (q (J5 v)) = 0 ↔ v ≠ 0 ∧ v ≠ 2 := fun v => by
    have := hm (J5 v)
    rw [show b = J5 0 from rfl, show t = J5 2 from rfl, inj.ne_iff, inj.ne_iff] at this
    exact this
  have hR : ∀ u, ∃ j, h (L5 u) (q j) = 0 ∧ m (q j) ≠ 0 := fun u => by
    fin_cases u
    · exact ⟨J5 0, (Z 0 0).2 (by decide), fun w => absurd ((M 0).1 w) (by decide)⟩
    · exact ⟨J5 0, (Z 1 0).2 (by decide), fun w => absurd ((M 0).1 w) (by decide)⟩
    · exact ⟨J5 2, (Z 2 2).2 (by decide), fun w => absurd ((M 2).1 w) (by decide)⟩
    · exact ⟨J5 0, (Z 3 0).2 (by decide), fun w => absurd ((M 0).1 w) (by decide)⟩
    · exact ⟨J5 2, (Z 4 2).2 (by decide), fun w => absurd ((M 2).1 w) (by decide)⟩
  obtain ⟨k0, h0⟩ := P.capP B C 1 (Or.inl rfl)
  obtain ⟨k1, h1⟩ := P.capP B C (-1) (Or.inr rfl)
  choose ks hks using fun u : Fin 5 => P.sideP B C (L5 u) (hR u)
  let e : Fin 7 → κ := Fin.cons k0 (Fin.cons k1 ks)
  have hsurj : ∀ R, (∃ j, h R (q j) = 0 ∧ m (q j) ≠ 0) → ∃ u, L5 u = R := fun R ⟨j, j1, j2⟩ => by
    have fin : ∀ u, (∀ v, h R (q (J5 v)) = 0 ↔ v ≠ S u ∧ v ≠ T u) → L5 u = R := fun u w => B.irr _ _ fun j hj => by
      obtain ⟨v, rfl⟩ := hsj j
      exact (w v).2 ((Z u v).1 hj)
    rcases B'.cls hd' c0 hc R with ⟨w, w0, -⟩ | ⟨u, v, u0, v0, hu⟩
    · exfalso
      obtain ⟨v, rfl⟩ := hsj w
      fin_cases v <;> simp at w0 <;> linarith
    · obtain ⟨u', rfl⟩ := hsj u
      obtain ⟨v', rfl⟩ := hsj v
      have hu' : ∀ v, h R (q (J5 v)) = 0 ↔ v ≠ u' ∧ v ≠ v' := fun v => by
        have := hu (J5 v)
        rw [inj.ne_iff, inj.ne_iff] at this
        exact this
      have pos : u' = 0 ∨ u' = 1 := by
        fin_cases u'
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals (exfalso; simp at u0; linarith)
      have ng : v' = 2 ∨ v' = 3 ∨ v' = 4 := by
        fin_cases v'
        · exfalso; simp at v0; linarith
        · exfalso; simp at v0; linarith
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases pos with rfl | rfl <;> rcases ng with rfl | rfl | rfl
      · exact absurd ((hm j).2 ((hu j).1 j1)) j2
      · exact ⟨2, fin 2 hu'⟩
      · exact ⟨4, fin 4 hu'⟩
      · exact ⟨0, fin 0 hu'⟩
      · exact ⟨1, fin 1 hu'⟩
      · exact ⟨3, fin 3 hu'⟩
  have m0 : ∀ v, v ≠ 0 ∧ v ≠ 2 → m (q (J5 v)) = 0 := fun v => (M v).2
  have mt : m (q (J5 2)) ≠ 0 := fun w => absurd ((M 2).1 w) (by decide)
  obtain ⟨i1, e1, -⟩ := P.ex (J5 1) 1 (Or.inl rfl)
  obtain ⟨i3, e3, -⟩ := P.ex (J5 3) 1 (Or.inl rfl)
  obtain ⟨i4, e4, -⟩ := P.ex (J5 4) 1 (Or.inl rfl)
  obtain ⟨ip, ep, sp⟩ := P.ex (J5 2) 1 (Or.inl rfl)
  obtain ⟨im, em, sm⟩ := P.ex (J5 2) (-1) (Or.inr rfl)
  have hd5 : finrank ℝ (F × ℝ) = 5 := by rw [finrank_prod, hd, finrank_self]
  have Z' : ∀ v (s : Finset (Fin 5)), (∀ u, (v ≠ S u ∧ v ≠ T u) ↔ u ∉ s) → ∀ i, r i = J5 v → ∀ u, h (L5 u) (q (r i)) = 0 ↔ u ∉ s := fun v s w i hi u => by rw [hi, Z, w]
  have hse := P.mem_e B C hd e L5 h0 h1 hks hsurj
  refine ⟨?_, by simpa using Fintype.card_le_of_surjective _ hse, h5.le, ⟨J5 1, m0 1 (by decide)⟩, e, hse, ?_, ?_⟩
  rotate_left
  · have mb : m (q (J5 0)) ≠ 0 := fun w => absurd ((M 0).1 w) (by decide)
    obtain ⟨jp, fp, gp⟩ := P.ex (J5 0) 1 (Or.inl rfl)
    obtain ⟨jm, fm, gm⟩ := P.ex (J5 0) (-1) (Or.inr rfl)
    intro u
    fin_cases u
    · exact ⟨i1, P.row C e L5 h0 h1 hks i1 {0, 1, 3} (Z' 1 _ (by decide) i1 e1) _ (by decide) (Or.inl ⟨by rw [e1]; exact m0 1 (by decide), by decide, by decide⟩)⟩
    · exact ⟨i3, P.row C e L5 h0 h1 hks i3 {1, 2} (Z' 3 _ (by decide) i3 e3) _ (by decide) (Or.inl ⟨by rw [e3]; exact m0 3 (by decide), by decide, by decide⟩)⟩
    · exact ⟨i4, P.row C e L5 h0 h1 hks i4 {3, 4} (Z' 4 _ (by decide) i4 e4) _ (by decide) (Or.inl ⟨by rw [e4]; exact m0 4 (by decide), by decide, by decide⟩)⟩
    · exact ⟨jp, P.row C e L5 h0 h1 hks jp {2, 4} (Z' 0 _ (by decide) jp fp) _ (by decide) (Or.inr (Or.inl ⟨by rw [fp]; exact mb, gp.resolve_right mb, by decide, by decide⟩))⟩
    · exact ⟨jm, P.row C e L5 h0 h1 hks jm {2, 4} (Z' 0 _ (by decide) jm fm) _ (by decide) (Or.inr (Or.inr ⟨by rw [fm]; exact mb, gm.resolve_right mb, by decide, by decide⟩))⟩
    · exact ⟨ip, P.row C e L5 h0 h1 hks ip {0} (Z' 2 _ (by decide) ip ep) _ (by decide) (Or.inr (Or.inl ⟨by rw [ep]; exact mt, sp.resolve_right mt, by decide, by decide⟩))⟩
    · exact ⟨im, P.row C e L5 h0 h1 hks im {0} (Z' 2 _ (by decide) im em) _ (by decide) (Or.inr (Or.inr ⟨by rw [em]; exact mt, sm.resolve_right mt, by decide, by decide⟩))⟩
  · intro i
    have mb : m (q (J5 0)) ≠ 0 := fun w => absurd ((M 0).1 w) (by decide)
    obtain ⟨v, hv⟩ := hsj (r i)
    have hv : r i = J5 v := hv.symm
    have v1 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := (by decide : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) v
    rcases v1 with rfl | rfl | rfl | rfl | rfl <;> rcases P.sg i with w | w
    · exact ⟨3, P.row C e L5 h0 h1 hks i {2, 4} (Z' 0 _ (by decide) i hv) _ (by decide) (Or.inr (Or.inl ⟨by rw [hv]; exact mb, w, by decide, by decide⟩))⟩
    · exact ⟨4, P.row C e L5 h0 h1 hks i {2, 4} (Z' 0 _ (by decide) i hv) _ (by decide) (Or.inr (Or.inr ⟨by rw [hv]; exact mb, w, by decide, by decide⟩))⟩
    · exact ⟨0, P.row C e L5 h0 h1 hks i {0, 1, 3} (Z' 1 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 1 (by decide), by decide, by decide⟩)⟩
    · exact ⟨0, P.row C e L5 h0 h1 hks i {0, 1, 3} (Z' 1 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 1 (by decide), by decide, by decide⟩)⟩
    · exact ⟨5, P.row C e L5 h0 h1 hks i {0} (Z' 2 _ (by decide) i hv) _ (by decide) (Or.inr (Or.inl ⟨by rw [hv]; exact mt, w, by decide, by decide⟩))⟩
    · exact ⟨6, P.row C e L5 h0 h1 hks i {0} (Z' 2 _ (by decide) i hv) _ (by decide) (Or.inr (Or.inr ⟨by rw [hv]; exact mt, w, by decide, by decide⟩))⟩
    · exact ⟨1, P.row C e L5 h0 h1 hks i {1, 2} (Z' 3 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 3 (by decide), by decide, by decide⟩)⟩
    · exact ⟨1, P.row C e L5 h0 h1 hks i {1, 2} (Z' 3 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 3 (by decide), by decide, by decide⟩)⟩
    · exact ⟨2, P.row C e L5 h0 h1 hks i {3, 4} (Z' 4 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 4 (by decide), by decide, by decide⟩)⟩
    · exact ⟨2, P.row C e L5 h0 h1 hks i {3, 4} (Z' 4 _ (by decide) i hv) _ (by decide) (Or.inl ⟨by rw [hv]; exact m0 4 (by decide), by decide, by decide⟩)⟩
  refine C.uniqB hd5 e hse i1 i3 i4 ip im ?_ ?_ ?_ ?_ ?_
  · exact P.row C e L5 h0 h1 hks i1 {0, 1, 3} (Z' 1 _ (by decide) i1 e1) _ (by decide) (Or.inl ⟨by rw [e1]; exact m0 1 (by decide), by decide, by decide⟩)
  · exact P.row C e L5 h0 h1 hks i3 {1, 2} (Z' 3 _ (by decide) i3 e3) _ (by decide) (Or.inl ⟨by rw [e3]; exact m0 3 (by decide), by decide, by decide⟩)
  · exact P.row C e L5 h0 h1 hks i4 {3, 4} (Z' 4 _ (by decide) i4 e4) _ (by decide) (Or.inl ⟨by rw [e4]; exact m0 4 (by decide), by decide, by decide⟩)
  · exact P.row C e L5 h0 h1 hks ip {0} (Z' 2 _ (by decide) ip ep) _ (by decide) (Or.inr (Or.inl ⟨by rw [ep]; exact mt, sp.resolve_right mt, by decide, by decide⟩))
  · exact P.row C e L5 h0 h1 hks im {0} (Z' 2 _ (by decide) im em) _ (by decide) (Or.inr (Or.inr ⟨by rw [em]; exact mt, sm.resolve_right mt, by decide, by decide⟩))

/-- five vertices, at least six facets -/
theorem Fold.caseJ (h5 : Fintype.card J = 5) (h6 : 6 ≤ Fintype.card L) : Esc 5 (sl x y) ∨ (Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card J ≤ 5 ∧ (∃ j, m (q j) = 0) ∧ (Tab (sl x y) TA ∨ Tab (sl x y) TB)) := by
  classical
  have hd' : finrank ℝ (Dual ℝ F) + 1 = Fintype.card J := by rw [Subspace.dual_finrank_eq]; omega
  have B' := B.swap
  obtain ⟨c, c0, hc⟩ := Cfg.rel hd' fun j => Dual.eval ℝ F (q j)
  have nz : ∀ j, c j ≠ 0 := fun j hj => by have := B.five (by omega) h5 c0 hc j hj; omega
  have pr : ∀ a b, c a * c b < 0 → ∃ i, ∀ k, h i (q k) = 0 ↔ k ≠ a ∧ k ≠ b := fun a b hab => by
    rcases mul_neg_iff.1 hab with ⟨u, v⟩ | ⟨u, v⟩
    · exact B'.pair hd' c0 hc a b u v
    · obtain ⟨i, hi⟩ := B'.pair hd' c0 hc b a v u
      exact ⟨i, fun k => (hi k).trans and_comm⟩
  have move : ∀ u v n, c u * c v < 0 → c u * c n < 0 → v ≠ n → m (q u) ≠ 0 → m (q v) ≠ 0 → m (q n) ≠ 0 → Esc 5 (sl x y) := fun u v n s1 s2 hvn mu mv mn => by
    obtain ⟨R, hR⟩ := pr u v s1
    obtain ⟨K, hK⟩ := pr u n s2
    have uv : v ≠ u := fun e => by rw [e] at s1; nlinarith [mul_self_nonneg (c u)]
    exact P.of_move hd B C (h K) (fun j => B.nn _ _) (fun j hj => (hK j).2 ⟨fun e => mu (by rw [← e]; exact hj), fun e => mn (by rw [← e]; exact hj)⟩) R u v mu mv
      (fun e => ((hR u).1 e).1 rfl) (fun e => ((hR v).1 e).2 rfl) (fun e => ((hK u).1 e).1 rfl) ((hK v).2 ⟨uv, hvn⟩)
  obtain ⟨j0, hj0⟩ : ∃ j, m (q j) ≠ 0 := by
    by_contra w; push Not at w; exact P.m0 (B.zero _ _ w)
  have hs : ∑ j, c j * m (q j) = 0 := by
    have := LinearMap.congr_fun hc m
    simpa using this
  obtain ⟨p, n, p0, mp, n0, mn⟩ := signs c (fun j => m (q j)) P.nn hs j0 (nz _) hj0
  by_cases hw : ∃ w, w ≠ p ∧ w ≠ n ∧ m (q w) ≠ 0
  · left
    obtain ⟨w, w1, w2, w3⟩ := hw
    rcases lt_or_gt_of_ne (nz w) with a | a
    · exact move p w n (mul_neg_of_pos_of_neg p0 a) (mul_neg_of_pos_of_neg p0 n0) w2 mp w3 mn
    · exact move n w p (mul_neg_of_neg_of_pos n0 a) (mul_neg_of_neg_of_pos n0 p0) w1 mn w3 mp
  · right
    push Not at hw
    have hm : ∀ j, m (q j) = 0 ↔ j ≠ p ∧ j ≠ n := fun j => ⟨fun e => ⟨fun a => mp (by rw [← a]; exact e), fun a => mn (by rw [← a]; exact e)⟩, fun e => hw j e.1 e.2⟩
    obtain ⟨p', p1, p2⟩ := B'.two' hd' c0 hc p p0
    obtain ⟨n', n1, n2⟩ := B'.two' hd' (neg_ne_zero.2 c0) (negrel hc) n (by simpa using n0)
    have n2' : c n' < 0 := by simpa using n2
    have ne : ∀ {u v : J}, c u ≠ c v → u ≠ v := fun a e => a (by rw [e])
    obtain ⟨w, hw⟩ : ∃ w, w ∉ ({p, p', n, n'} : Finset J) := by
      by_contra q'; push Not at q'
      have h1 : (Finset.univ : Finset J) ⊆ {p, p', n, n'} := fun j _ => q' j
      have h2 := (Finset.card_le_card h1).trans Finset.card_le_four
      rw [Finset.card_univ] at h2; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨w1, w2, w3, w4⟩ := hw
    rcases lt_or_gt_of_ne (nz w) with a | a
    · obtain ⟨g1, g2, g3, g4, g5⟩ := P.tableB B C hd h5 c0 hc p p' n n' w p0 p2 n0 n2' a p1.symm n1.symm (Ne.symm w3) (Ne.symm w4) hm
      exact ⟨g1, g2, g3, g4, Or.inr g5⟩
    · obtain ⟨g1, g2, g3, g4, g5⟩ := P.tableB B C hd h5 (neg_ne_zero.2 c0) (negrel hc) n n' p p' w (by simpa using n0) (by simpa using n2') (by simpa using p0) (by simpa using p2) (by simpa using a) n1.symm p1.symm
        (Ne.symm w1) (Ne.symm w2) fun j => (hm j).trans and_comm
      exact ⟨g1, g2, g3, g4, Or.inr g5⟩

/-- the number of vertices, if m is 0 at a point of the base -/
theorem Fold.card_vert (j₀ : J) (h0 : m (q j₀) = 0) : Fintype.card ι + 1 ≤ 2 * Fintype.card J := by
  classical
  let f : ι → J × Bool := fun i => (r i, decide (m (q (r i)) = 0 ∨ ε i = 1))
  have inj : Function.Injective f := fun i i' e => by
    have e1 : r i = r i' := congrArg Prod.fst e
    have e2 : decide (m (q (r i)) = 0 ∨ ε i = 1) = decide (m (q (r i')) = 0 ∨ ε i' = 1) := congrArg Prod.snd e
    rw [decide_eq_decide] at e2
    refine C.irrd i i' fun k hk => ?_
    have : x i = x i' := by
      rw [P.eq i, P.eq i', ← e1]
      rw [← e1] at e2
      by_cases w : m (q (r i)) = 0
      · rw [w, mul_zero, mul_zero]
      · rw [or_iff_right w, or_iff_right w] at e2
        rcases P.sg i with a | a
        · rw [a, e2.1 a]
        · rcases P.sg i' with b | b
          · rw [e2.2 b, b]
          · rw [a, b]
    rw [← this]; exact hk
  have h1 : Finset.univ.image f ⊆ Finset.univ.erase (j₀, false) := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
    have e1 : r i = j₀ := congrArg Prod.fst e
    have e2 : decide (m (q (r i)) = 0 ∨ ε i = 1) = false := congrArg Prod.snd e
    rw [decide_eq_false_iff_not] at e2
    exact e2 (Or.inl (by rw [e1, h0]))
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h2
  have : 0 < Fintype.card J := Fintype.card_pos_iff.2 ⟨j₀⟩
  omega

/-- **THEOREM (folded prism).** The matrix of a folded prism over a 3-polytope has an escaping path, or at most six columns, or it is unique. -/
theorem Fold.main (hI : incs q h + 4 ≤ 2 * (Fintype.card J + Fintype.card L)) : Esc 5 (sl x y) ∨ Fintype.card κ ≤ 6 ∨ (Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card J ≤ 5 ∧ (∃ j, m (q j) = 0) ∧ (Tab (sl x y) TA ∨ Tab (sl x y) TB)) := by
  have hk := (P.card_le B C).1
  by_cases h4 : Fintype.card L ≤ 4
  · exact Or.inr (Or.inl (by omega))
  by_cases h4' : Fintype.card J ≤ 4
  · have := B.simplex (by omega); omega
  by_cases h5 : Fintype.card L = 5
  · exact P.caseL B C hd h5
  by_cases h5' : Fintype.card J = 5
  · exact (P.caseJ B C hd h5' (by omega)).imp id Or.inr
  exact Or.inl (P.of_slide hd B C (B.has_slide hd hI (by omega) (by omega)))

end

end PT4.M4

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

open PT4.G (Real Cls cl)

open PT4.GConv (Fac Pos IsSlack Vf)

open PT4Fin (Eh hom)

section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E}

theorem Cfg.face_pt (C : Cfg x y) (i₀ : ι) : ∃ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) ∧ ∀ i, f (x i) = 0 ↔ i = i₀ := by
  classical
  let f : Dual ℝ E := ∑ k, if y k (x i₀) = 0 then y k else 0
  have hf : ∀ z, f z = ∑ k, if y k (x i₀) = 0 then y k z else 0 := fun z => by
    show (∑ k, if y k (x i₀) = 0 then y k else 0) z = _
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
  have nn : ∀ i, ∀ k ∈ Finset.univ, 0 ≤ if y k (x i₀) = 0 then y k (x i) else 0 := fun i k _ => by split_ifs; exacts [C.nn i k, le_rfl]
  refine ⟨f, fun i => by rw [hf]; exact Finset.sum_nonneg (nn i), fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hf] at h
    refine (C.irrd i₀ i fun k hk => ?_).symm
    have := (Finset.sum_eq_zero_iff_of_nonneg (nn i)).1 h k (Finset.mem_univ _)
    rwa [ite_eq_left hk] at this
  · rw [hf, h]; exact Finset.sum_eq_zero fun k _ => by split_ifs with e; exacts [e, rfl]

theorem Cfg.face_em (C : Cfg x y) : ∃ f : Dual ℝ E, ∀ i, 0 < f (x i) := by
  refine ⟨∑ k, y k, fun i => ?_⟩
  rw [LinearMap.sum_apply]
  obtain ⟨k, hk⟩ : ∃ k, y k (x i) ≠ 0 := by
    by_contra w; push Not at w; exact C.ned i (C.kill _ w)
  exact Finset.sum_pos' (fun k _ => C.nn i k) ⟨k, Finset.mem_univ _, lt_of_le_of_ne (C.nn i k) (Ne.symm hk)⟩

/-- **THEOREM (reflection, closed side a facet), homogeneous form.** The reflection z ↦ z - 2 ω(z) n carries the family x to itself up to positive factors, and the closed side {ω ≥ 0} is a facet. -/
theorem Cfg.refl_facet (C : Cfg x y) (hd : finrank ℝ E = 5) (ω : Dual ℝ E) (n : E) (hn : ω n = 1) (hT : ∀ i, ∃ i', ∃ c : ℝ, 0 < c ∧ x i - (2 * ω (x i)) • n = c • x i')
    (k₀ : κ) (hk : ∀ i, y k₀ (x i) = 0 ↔ 0 ≤ ω (x i)) :
    Esc 5 (sl x y) ∨ Fintype.card κ ≤ 6 ∨ (Uniq 5 (sl x y) ∧ Fintype.card κ ≤ 7 ∧ Fintype.card ι ≤ 9 ∧ (Tab (sl x y) TA ∨ Tab (sl x y) TB)) := by
  classical
  let F := LinearMap.ker ω
  let pr : E →ₗ[ℝ] F := LinearMap.codRestrict F (LinearMap.id - ω.smulRight n) fun z => by
    rw [LinearMap.mem_ker]; simp [hn]
  have prv : ∀ z, ((pr z : F) : E) = z - ω z • n := fun z => rfl
  let A : E ≃ₗ[ℝ] F × ℝ := LinearEquiv.ofLinearMap (pr.prod ω) ((Submodule.subtype F).coprod (LinearMap.toSpanSingleton ℝ E n))
    (by
      refine LinearMap.ext fun u => ?_
      obtain ⟨u, t⟩ := u
      have hu : ω (u : E) = 0 := u.2
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((u : E) + t • n) - ω ((u : E) + t • n) • n = u
        rw [map_add, map_smul, hu, hn]; simp
      · show ω ((u : E) + t • n) = t
        rw [map_add, map_smul, hu, hn]; simp)
    (by
      refine LinearMap.ext fun z => ?_
      show (z - ω z • n) + ω z • n = z
      simp)
  have Av : ∀ z, A z = (pr z, ω z) := fun z => rfl
  have hF : finrank ℝ F = 4 := by
    have := A.finrank_eq
    rw [hd, finrank_prod, finrank_self] at this; omega
  -- the other side
  have oT : ∀ i i' (c : ℝ), x i - (2 * ω (x i)) • n = c • x i' → ω (x i) = -(c * ω (x i')) := fun i i' c e => by
    have := congrArg ω e
    rw [map_sub, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul] at this; linarith
  have pT : ∀ i i' (c : ℝ), x i - (2 * ω (x i)) • n = c • x i' → pr (x i) = c • pr (x i') := fun i i' c e => by
    have hpn : pr n = 0 := Subtype.ext (by rw [prv, hn]; simp)
    have := congrArg pr e
    rwa [map_sub, map_smul, map_smul, hpn, smul_zero, sub_zero] at this
  have gn : y k₀ n < 0 ∧ ∃ i, 0 < ω (x i) := by
    obtain ⟨i, hi⟩ : ∃ i, y k₀ (x i) ≠ 0 := by
      by_contra w; push Not at w; exact C.ne k₀ (C.zero _ _ w)
    have hi' : ω (x i) < 0 := not_le.1 fun w => hi ((hk i).2 w)
    obtain ⟨i', c, c0, e⟩ := hT i
    have h1 := oT i i' c e
    have h2 : 0 < ω (x i') := by by_contra w; push Not at w; nlinarith [mul_nonpos_of_nonneg_of_nonpos c0.le w]
    refine ⟨?_, i', h2⟩
    have h3 := congrArg (y k₀) e
    rw [map_sub, map_smul, map_smul, (hk i').2 h2.le, smul_zero, smul_eq_mul] at h3
    have h4 : 0 < y k₀ (x i) := lt_of_le_of_ne (C.nn _ _) (Ne.symm hi)
    by_contra w; push Not at w
    nlinarith [mul_nonneg w (neg_nonneg.2 hi'.le)]
  obtain ⟨gn, ip, hip⟩ := gn
  let J := {i // 0 ≤ ω (x i)}
  let q : J → F := fun j => pr (x j.1)
  let m : Dual ℝ F := (-(y k₀ n)⁻¹) • (y k₀).comp (Submodule.subtype F)
  have hm : ∀ j : J, m (q j) = ω (x j.1) := fun j => by
    show -(y k₀ n)⁻¹ * y k₀ (x j.1 - ω (x j.1) • n) = _
    rw [map_sub, (hk j.1).2 j.2, map_smul, smul_eq_mul]
    field_simp [gn.ne]
    ring
  have xj : ∀ j : J, x j.1 = (q j : E) + m (q j) • n := fun j => by rw [hm, prv]; simp
  -- each index lies over an index of J
  have hr : ∀ i, ∃ (j : J) (ε c : ℝ), 0 < c ∧ (ε = 1 ∨ ε = -1) ∧ A (x i) = c • (q j, ε * m (q j)) ∧ (∀ hi : 0 ≤ ω (x i), j = ⟨i, hi⟩ ∧ ε = 1) ∧ (ω (x i) < 0 → ε = -1) := fun i => by
    by_cases hi : 0 ≤ ω (x i)
    · refine ⟨⟨i, hi⟩, 1, 1, one_pos, Or.inl rfl, ?_, fun _ => ⟨rfl, rfl⟩, fun w => absurd hi (not_le.2 w)⟩
      rw [one_smul, one_mul, hm, Av]
    · push Not at hi
      obtain ⟨i', c, c0, e⟩ := hT i
      have h1 := oT i i' c e
      have h2 : 0 < ω (x i') := by by_contra w; push Not at w; nlinarith [mul_nonpos_of_nonneg_of_nonpos c0.le w]
      refine ⟨⟨i', h2.le⟩, -1, c, c0, Or.inr rfl, ?_, fun w => absurd w (not_le.2 hi), fun _ => rfl⟩
      rw [hm, Av]
      exact Prod.ext (pT i i' c e) (by show ω (x i) = c * (-1 * ω (x i')); rw [h1]; ring)
  choose r ε c c0 sg hA rJ rN using hr
  let x' : ι → F × ℝ := fun i => (q (r i), ε i * m (q (r i)))
  obtain ⟨C', hC'⟩ := C.map A c x' c0 hA
  have hsl : ∀ i k, sl x y i k = c i * sl x' (fun k => (y k).comp A.symm.toLinearMap) i k := hC'
  have P : Fold x' q m r ε :=
    { sg := sg
      eq := fun i => rfl
      nn := fun j => by rw [hm]; exact j.2
      m0 := fun e => by have := hm ⟨ip, hip.le⟩; rw [e] at this; exact hip.ne this
      ex := fun j σ hσ => by
        rcases hσ with rfl | rfl
        · exact ⟨j.1, (rJ j.1 j.2).1, Or.inl (rJ j.1 j.2).2⟩
        · by_cases h0 : ω (x j.1) = 0
          · exact ⟨j.1, (rJ j.1 j.2).1, Or.inr (by rw [hm, h0])⟩
          · have hp : 0 < ω (x j.1) := lt_of_le_of_ne j.2 (Ne.symm h0)
            obtain ⟨i', d, d0, e⟩ := hT j.1
            have h1 := oT _ i' d e
            have h2 : ω (x i') < 0 := by by_contra w; push Not at w; nlinarith [mul_nonneg d0.le w]
            refine ⟨i', ?_, Or.inl (rN i' h2)⟩
            -- the index over which i' lies
            have h3 : c i' • q (r i') = pr (x i') := (congrArg Prod.fst (hA i')).symm
            have h4 : c i' * m (q (r i')) = -ω (x i') := by
              have := congrArg Prod.snd (hA i')
              rw [rN i' h2] at this
              have : ω (x i') = c i' * (-1 * m (q (r i'))) := this
              linarith
            have h5 := pT _ i' d e
            have h6 : x j.1 = (d * c i') • x (r i').1 := by
              rw [xj j, xj (r i'), hm j, h1]
              have : q j = (d * c i') • q (r i') := by rw [mul_smul, h3]; exact h5
              rw [this, smul_add, smul_smul, mul_assoc, h4]
              rw [Submodule.coe_smul]; ring_nf
            have h7 : (r i').1 = j.1 := C.irrd _ _ fun k hk => by rw [h6, map_smul, hk, smul_zero]
            exact Subtype.ext h7 }
  have hq : PT4.Pu3.HP q := by
    have form : ∀ f : Dual ℝ E, ∃ g : Dual ℝ F, ∀ j, g (q j) = f (x j.1) := fun f =>
      ⟨f.comp (Submodule.subtype F + m.smulRight n), fun j => by rw [xj j]; rfl⟩
    refine ⟨?_, fun j => ?_, ?_⟩
    · have h1 : Submodule.map pr (Submodule.span ℝ (Set.range x)) = ⊤ := by
        rw [C.span, Submodule.map_top, LinearMap.range_eq_top]
        exact fun u => ⟨u, Subtype.ext (by rw [prv, show ω (u : E) = 0 from u.2]; simp)⟩
      rw [Submodule.map_span] at h1
      rw [eq_top_iff, ← h1, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have : pr (x i) = c i • q (r i) := congrArg Prod.fst (hA i)
      show pr (x i) ∈ _
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · obtain ⟨f, f1, f2⟩ := C.face_pt j.1
      obtain ⟨g, hg⟩ := form f
      exact PT4.Pu3.HF.mk' g (fun j => by rw [hg]; exact f1 _) fun j' => by rw [hg, f2, Set.mem_singleton_iff, Subtype.ext_iff]
    · obtain ⟨f, f1⟩ := C.face_em
      obtain ⟨g, hg⟩ := form f
      exact PT4.Pu3.HF.mk' g (fun j => by rw [hg]; exact (f1 _).le) fun j' => by rw [hg]; exact iff_of_false (f1 _).ne' (Set.notMem_empty _)
  obtain ⟨L, _, h, B, hI⟩ := cfg_hp hF q hq
  rcases P.main B C' hF hI with H | H | H
  · exact Or.inl (H.scale c c0 hsl)
  · exact Or.inr (Or.inl H)
  · obtain ⟨H1, H2, H3, ⟨j, hj⟩, H4⟩ := H
    have := P.card_vert B C' hF j hj
    exact Or.inr (Or.inr ⟨H1.scale c c0 hsl, H2, by omega, H4.imp (fun t => t.scale c c0 hsl) fun t => t.scale c c0 hsl⟩)

/-- **THEOREM (reflection, one vertex on one side), homogeneous form.** The polar of the first theorem. -/
theorem Cfg.refl_one (C : Cfg x y) (hd : finrank ℝ E = 5) (ω : Dual ℝ E) (n : E) (hn : ω n = 1) (hT : ∀ i, ∃ i', ∃ c : ℝ, 0 < c ∧ x i - (2 * ω (x i)) • n = c • x i')
    (i₀ i₁ : ι) (h0 : 0 < ω (x i₀)) (h1 : ∃ c : ℝ, 0 < c ∧ x i₀ - (2 * ω (x i₀)) • n = c • x i₁) (hu : ∀ i, 0 < ω (x i) → i = i₀) :
    Esc 5 (sl x y) ∨ Fintype.card ι ≤ 6 ∨ (Uniq 5 (sl x y) ∧ Fintype.card ι ≤ 7 ∧ Fintype.card κ ≤ 9 ∧ (Tab (fun k i => sl x y i k) TA ∨ Tab (fun k i => sl x y i k) TB)) := by
  -- the forms are carried to forms
  have refl2 : ∀ z : E, (z - (2 * ω z) • n) - (2 * ω (z - (2 * ω z) • n)) • n = z := fun z => by
    rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_sub, ← add_smul]
    rw [show 2 * ω z + 2 * (ω z - 2 * ω z) = 0 by ring, zero_smul, sub_zero]
  have hv : ∀ (f : Dual ℝ E) z, (f - (2 * f n) • ω) z = f (z - (2 * ω z) • n) := fun f z => by
    rw [map_sub, map_smul]; show f z - 2 * f n * ω z = f z - 2 * ω z * f n; ring
  have hTd : ∀ k, ∃ k', ∃ c : ℝ, 0 < c ∧ y k - (2 * y k n) • ω = c • y k' := fun k => by
    let g : Dual ℝ E := y k - (2 * y k n) • ω
    have gx : ∀ i, 0 ≤ g (x i) := fun i => by
      obtain ⟨i', c, c0, e⟩ := hT i
      rw [hv, e, map_smul]; exact mul_nonneg c0.le (C.nn _ _)
    have g0 : g ≠ 0 := fun e => C.ne k (LinearMap.ext fun z => by
      have := LinearMap.congr_fun e (z - (2 * ω z) • n)
      rw [hv, refl2] at this; exact this)
    obtain ⟨k', hk'⟩ := C.sub g gx g0
    obtain ⟨a, ha⟩ := C.rk k (y k' - (2 * y k' n) • ω) fun i hi => by
      obtain ⟨i', c, c0, e⟩ := hT i
      rw [hv, e, map_smul]
      have : g (x i') = 0 := by
        have e2 : g (x i - (2 * ω (x i)) • n) = 0 := by rw [hv, refl2, hi]
        rw [e, map_smul] at e2
        exact (mul_eq_zero.1 e2).resolve_left c0.ne'
      rw [hk' i' this, smul_zero]
    have h3 : y k' = a • g := LinearMap.ext fun z => by
      have := LinearMap.congr_fun ha (z - (2 * ω z) • n)
      rw [hv, refl2] at this
      rw [this, LinearMap.smul_apply, LinearMap.smul_apply, hv]
    have a0 : a ≠ 0 := fun e => C.ne k' (by rw [h3, e, zero_smul])
    have ap : 0 < a := by
      refine lt_of_le_of_ne ?_ a0.symm
      by_contra w; push Not at w
      refine C.ne k' (C.zero _ _ fun i => ?_)
      have := C.nn i k'
      rw [h3] at this ⊢
      have h5 : 0 ≤ a * g (x i) := this
      show a * g (x i) = 0
      nlinarith [mul_nonneg (neg_nonneg.2 w.le) (gx i)]
    exact ⟨k', a⁻¹, inv_pos.2 ap, by rw [h3, smul_smul, inv_mul_cancel₀ a0, one_smul]⟩
  obtain ⟨b, b0, e1⟩ := h1
  have o1 : ω (x i₁) < 0 := by
    have := congrArg ω e1
    rw [map_sub, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul] at this
    by_contra w; push Not at w
    nlinarith [mul_nonneg b0.le w]
  have hz : ∀ k, y k (x i₁) = 0 ↔ 0 ≤ y k n := fun k => by
    have e2 : y k (x i₀) - 2 * ω (x i₀) * y k n = b * y k (x i₁) := by
      have := congrArg (y k) e1
      rwa [map_sub, map_smul, map_smul] at this
    constructor
    · intro w
      rw [w, mul_zero] at e2
      have := C.nn i₀ k
      by_contra w'; push Not at w'
      nlinarith [mul_pos h0 (neg_pos.2 w')]
    · intro w
      by_contra w'
      have p1 : 0 < y k (x i₁) := lt_of_le_of_ne (C.nn _ _) (Ne.symm w')
      have p0 : 0 < y k (x i₀) := by nlinarith [mul_pos b0 p1, mul_nonneg h0.le w]
      -- then the facet k lies on the mirror
      obtain ⟨a, ha⟩ := C.rk k ω fun i hi => by
        rcases lt_trichotomy (ω (x i)) 0 with q | q | q
        · exfalso
          obtain ⟨i', c, c0, e⟩ := hT i
          have h3 := congrArg ω e
          rw [map_sub, map_smul, map_smul, hn, smul_eq_mul, smul_eq_mul] at h3
          have h4 : 0 < ω (x i') := by by_contra w; push Not at w; nlinarith [mul_nonpos_of_nonneg_of_nonpos c0.le w]
          have h5 := hu i' h4
          have h6 : i = i₁ := C.irrd i i₁ fun l hl => by
            -- x i and x i₁ are positive multiples
            have e3 : x i = (c * b) • x i₁ := by
              rw [mul_smul, ← e1, ← h5]
              have : x i = (x i - (2 * ω (x i)) • n) - (2 * ω (x i - (2 * ω (x i)) • n)) • n := (refl2 _).symm
              rw [this, e, map_smul, smul_sub, smul_smul, smul_eq_mul]
              congr 2; ring
            rw [e3, map_smul] at hl
            exact (mul_eq_zero.1 hl).resolve_left (mul_pos c0 b0).ne'
          exact w' (by rw [← h6]; exact hi)
        · exact q
        · exact absurd hi (by rw [hu i q]; exact p0.ne')
      have a1 : ω (x i₀) = a * y k (x i₀) := by rw [ha]; rfl
      have a2 : ω (x i₁) = a * y k (x i₁) := by rw [ha]; rfl
      have : 0 < a := by by_contra w; push Not at w; nlinarith [mul_nonpos_of_nonpos_of_nonneg w p0.le]
      nlinarith [mul_pos this p1]
  have := C.swap.refl_facet (by rw [Subspace.dual_finrank_eq]; exact hd) (Dual.eval ℝ E n) ω hn hTd i₁ hz
  rcases this with H | H | H
  · exact Or.inl H.swap
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr ⟨H.1.swap, H.2⟩)

/-- two configurations with the same matrix up to factors are linearly equivalent -/
theorem Cfg.iso {x₂ : ι → E} {y₂ : κ → Dual ℝ E} (C : Cfg x y) (C₂ : Cfg x₂ y₂) (a : ι → ℝ) (b : κ → ℝ) (a0 : ∀ i, 0 < a i) (b0 : ∀ k, 0 < b k) (h : ∀ i k, sl x₂ y₂ i k = a i * b k * sl x y i k) :
    ∃ (g : E ≃ₗ[ℝ] E) (k : ι → ℝ), ∀ i, 0 < k i ∧ g (x i) = k i • x₂ i := by
  let D : E →ₗ[ℝ] (κ → ℝ) := LinearMap.pi fun k => b k • y k
  let D₂ : E →ₗ[ℝ] (κ → ℝ) := LinearMap.pi y₂
  have i1 : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => C.kill z fun k => (mul_eq_zero.1 (congrFun hz k)).resolve_left (b0 k).ne'
  have i2 : Function.Injective D₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => C₂.kill z fun k => congrFun hz k
  have hD : ∀ i, D₂ (x₂ i) = a i • D (x i) := fun i => funext fun k => (h i k).trans (mul_assoc _ _ _)
  have hr : LinearMap.range D₂ = LinearMap.range D := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [LinearMap.finrank_range_of_inj i1, LinearMap.finrank_range_of_inj i2])
    rw [LinearMap.range_eq_map, ← C₂.span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show D₂ (x₂ i) ∈ _
    rw [hD]; exact Submodule.smul_mem _ _ ⟨x i, rfl⟩
  let g : E ≃ₗ[ℝ] E := (LinearEquiv.ofInjective D i1).trans ((LinearEquiv.ofEq _ _ hr.symm).trans (LinearEquiv.ofInjective D₂ i2).symm)
  refine ⟨g, fun i => (a i)⁻¹, fun i => ⟨inv_pos.2 (a0 i), ?_⟩⟩
  show (LinearEquiv.ofInjective D₂ i2).symm _ = _
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  show D (x i) = D₂ ((a i)⁻¹ • x₂ i)
  rw [map_smul, hD, smul_smul, inv_mul_cancel₀ (a0 i).ne', one_smul]

end

end PT4.M4
