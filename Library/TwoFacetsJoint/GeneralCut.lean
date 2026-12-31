/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.SlabTools
public import Library.MarkedFacesJoint.Paths

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A polytope cut by any hyperplane that contains no vertex.
The cone part (`cut_gen`), by induction on the number of facet forms that are not 0 at y: write y as a nonnegative combination of vertices. If a vertex w of negative sign occurs, a vertex v of positive sign occurs too. If v, w is an edge, move y along minus the point u of the edge with lam = 0 until a new facet is reached. If not, a third vertex t lies on all facets that contain v and w; a combination z of v, w, t has lam(z) = 0 and p(z) = 0, where p is positive on the cone; z is not 0, as t is no combination of v and w; move y along z and along -z until a new facet is reached. The other fields: a form that is 0 at the new vertices of a facet is 0 at each point of the new cone in this facet, so at x_v + e x_w for a positive v and any w of the facet.

Notes on the statements. Edges are read from the table (`Rdg` of the polar table). No cited theorem.

=== STATEMENTS
* sw, cut_pol : A polytope cut by any hyperplane that contains no vertex.
* ext3 : a vertex is no combination of two others
* tight : The vertices that occur in y lie on each facet of y
* mvto : Move until a new facet is reached
-/

/-! # Two facets joint: general cut

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm

section sw

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

/-- the polar cone -/
theorem Pol.sw (P : Pol x l) : Pol l x := by
  obtain ⟨-, -, ph, -, zx, -, -, -, -, -, -⟩ := P.dc
  refine ⟨fun v f => by rw [dotProduct_comm]; exact P.nn f v, ?_, fun v => ?_, fun f y h => P.kf f y fun v hv => ?_, fun v y h => P.kv v y fun f hf => ?_, P.jf, P.iv, fun y h => pol_dual P fun v => ?_⟩
  · obtain ⟨p, hp⟩ := ph; exact ⟨p, fun f => by rw [dotProduct_comm]; exact hp f⟩
  · obtain ⟨f, hf⟩ := zx v; exact ⟨f, by rw [dotProduct_comm]; exact pol_pos P hf⟩
  · rw [dotProduct_comm]; exact h v (by rw [dotProduct_comm]; exact hv)
  · rw [dotProduct_comm]; exact h f (by rw [dotProduct_comm]; exact hf)
  · rw [dotProduct_comm]; exact h v

/-- a vertex is no combination of two others -/
theorem ext3 (P : Pol x l) {v w t : V} (h1 : w ≠ v) (h2 : t ≠ v) (h3 : t ≠ w) (a b : ℝ) : x t ≠ a • x v + b • x w := by
  intro e
  have key : ∀ {v w : V}, w ≠ v → ∃ f, l f ⬝ᵥ x v = 0 ∧ 0 < l f ⬝ᵥ x w := fun {v w} h => by
    by_contra k; push Not at k
    obtain ⟨c, hc⟩ := P.kv v (x w) fun f hf => le_antisymm (k f hf) (P.nn f w)
    exact h (P.iv v w c hc)
  have ev : ∀ f, l f ⬝ᵥ x t = a * (l f ⬝ᵥ x v) + b * (l f ⬝ᵥ x w) := fun f => by rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl
  have b0 : 0 ≤ b := by
    obtain ⟨f, f1, f2⟩ := key h1
    have := P.nn f t; rw [ev, f1, mul_zero, zero_add] at this
    exact (mul_nonneg_iff_of_pos_right f2).1 this
  have a0 : 0 ≤ a := by
    obtain ⟨f, f1, f2⟩ := key h1.symm
    have := P.nn f t; rw [ev, f1, mul_zero, add_zero] at this
    exact (mul_nonneg_iff_of_pos_right f2).1 this
  rcases a0.eq_or_lt with q | q
  · exact h3 (P.iv w t b (by rw [e, ← q, zero_smul, zero_add]))
  · obtain ⟨c, hc⟩ := P.kv t (x v) fun f hf => by
      rw [ev] at hf
      have a1 := mul_nonneg q.le (P.nn f v); have a2 := mul_nonneg b0 (P.nn f w)
      exact (mul_eq_zero.1 (le_antisymm (by linarith) a1)).resolve_left q.ne'
    exact h2 (P.iv t v c hc).symm

/-- the vertices that occur in y lie on each facet of y -/
theorem tight (P : Pol x l) {y : EV m} {c : V → ℝ} (c0 : ∀ v, 0 ≤ c v) (hc : y = ∑ v, c v • x v) {f : Φ} (hf : l f ⬝ᵥ y = 0) {v : V} (hv : 0 < c v) : l f ⬝ᵥ x v = 0 := by
  rw [hc, dotProduct_sum] at hf
  simp only [dotProduct_smul, smul_eq_mul] at hf
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (c0 v) (P.nn f v)).1 hf v (Finset.mem_univ v))).resolve_left hv.ne'

/-- the number of the facets that do not contain y -/
noncomputable def nt (l : Φ → EV m) (y : EV m) : ℕ := by classical exact (Finset.univ.filter fun f => l f ⬝ᵥ y ≠ 0).card

/-- move until a new facet is reached -/
theorem mvto {y z : EV m} (hy : ∀ f, 0 ≤ l f ⬝ᵥ y) (hz : ∀ f, l f ⬝ᵥ y = 0 → l f ⬝ᵥ z = 0) (hn : ∃ f, l f ⬝ᵥ z < 0) : ∃ r : ℝ, 0 < r ∧ (∀ f, 0 ≤ l f ⬝ᵥ (y + r • z)) ∧ nt l (y + r • z) < nt l y := by
  classical
  obtain ⟨f1, h1⟩ := hn
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => l f ⬝ᵥ z < 0) (fun f => (l f ⬝ᵥ y) / -(l f ⬝ᵥ z)) ⟨f1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  have gz : l g ⬝ᵥ z < 0 := (Finset.mem_filter.1 hg).2
  have gy : 0 < l g ⬝ᵥ y := lt_of_le_of_ne (hy g) fun q => gz.ne (hz g q.symm)
  have ev : ∀ (r : ℝ) f, l f ⬝ᵥ (y + r • z) = l f ⬝ᵥ y + r * (l f ⬝ᵥ z) := fun r f => by rw [dotProduct_add, dotProduct_smul]; rfl
  have r0 : 0 < (l g ⬝ᵥ y) / -(l g ⬝ᵥ z) := div_pos gy (neg_pos.2 gz)
  have g0 : l g ⬝ᵥ y + (l g ⬝ᵥ y) / -(l g ⬝ᵥ z) * (l g ⬝ᵥ z) = 0 := by
    have := div_mul_cancel₀ (l g ⬝ᵥ y) (neg_pos.2 gz).ne'
    linarith
  refine ⟨_, r0, fun f => ?_, ?_⟩
  · rw [ev]
    by_cases q : l f ⬝ᵥ z < 0
    · have := hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
      have := (le_div_iff₀ (neg_pos.2 q)).1 this
      linarith
    · push Not at q
      exact add_nonneg (hy f) (mul_nonneg r0.le q)
  · unfold nt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun f hf => ?_, fun e => ?_⟩)
    · rw [Finset.mem_filter] at hf ⊢
      refine ⟨hf.1, fun q => hf.2 ?_⟩
      rw [ev, q, hz f q, mul_zero, add_zero]
    · have : g ∈ Finset.univ.filter fun f => l f ⬝ᵥ y ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, gy.ne'⟩
      rw [← e, Finset.mem_filter, ev] at this
      exact this.2 g0

theorem zero_of (P : Pol x l) (v0 : V) {y : EV m} (h : ∀ v, y ⬝ᵥ x v = 0) : y = 0 := by
  obtain ⟨f, -⟩ := (Pol.sw P).nz v0
  obtain ⟨c, hc⟩ := P.kf f y fun v _ => h v
  obtain ⟨i, hi⟩ := P.nz f
  have := h i
  rw [hc, smul_dotProduct, smul_eq_mul] at this
  rw [hc, (mul_eq_zero.1 this).resolve_right hi.ne', zero_smul]

/-- each facet has a vertex -/
theorem fac_ne (P : Pol x l) (h2 : 2 ≤ m) (f : Φ) : ∃ v, l f ⬝ᵥ x v = 0 := by
  by_contra k; push Not at k
  have : (⊤ : Submodule ℝ (EV m)) ≤ Submodule.span ℝ {l f} := fun u _ => by
    obtain ⟨c, hc⟩ := P.kf f u fun v hv => absurd hv (k v)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have := (Submodule.finrank_mono this).trans (rk1 (l f))
  rw [finrank_top, finrank_fin_fun] at this; omega

end sw

section cut

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] (x : V → EV m) (l : Φ → EV m) (lam : EV m)

/-- an edge with two signs, positive vertex first -/
def Eg (e : V × V) : Prop := 0 < lam ⬝ᵥ x e.1 ∧ lam ⬝ᵥ x e.2 < 0 ∧ Rdg (tb l x) e.1 e.2

/-- the point of the edge with lam = 0 -/
def eu (e : V × V) : EV m := (lam ⬝ᵥ x e.1) • x e.2 + (-(lam ⬝ᵥ x e.2)) • x e.1

/-- the vertices of the cut -/
def cvx : {v // 0 < lam ⬝ᵥ x v} ⊕ {e // Eg x l lam e} → EV m := Sum.elim (fun v => x v.1) fun e => eu x lam e.1

/-- the facet forms of the cut -/
def cl : {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0} ⊕ Unit → EV m := Sum.elim (fun f => l f.1) fun _ => lam

variable {x l lam}

theorem eu_lam (e : V × V) : lam ⬝ᵥ eu x lam e = 0 := by unfold eu; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem eu_dot (e : V × V) (y : EV m) : y ⬝ᵥ eu x lam e = (lam ⬝ᵥ x e.1) * (y ⬝ᵥ x e.2) + -(lam ⬝ᵥ x e.2) * (y ⬝ᵥ x e.1) := by unfold eu; rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl

variable (P : Pol x l) (hl : ∀ v, lam ⬝ᵥ x v ≠ 0) [Fintype {v // 0 < lam ⬝ᵥ x v}] [Fintype {e // Eg x l lam e}] [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}]

variable (x l lam) in
/-- the cone of the new vertices -/
def InG (y : EV m) : Prop := ∃ c : {v // 0 < lam ⬝ᵥ x v} ⊕ {e // Eg x l lam e} → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • cvx x l lam i

omit [Fintype V] [Fintype Φ] [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
theorem InG.add {y z : EV m} (h1 : InG x l lam y) (h2 : InG x l lam z) : InG x l lam (y + z) := by
  obtain ⟨c, c0, rfl⟩ := h1; obtain ⟨d, d0, rfl⟩ := h2
  exact ⟨fun i => c i + d i, fun i => add_nonneg (c0 i) (d0 i), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩

omit [Fintype V] [Fintype Φ] [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
theorem InG.smul {y : EV m} (h1 : InG x l lam y) {r : ℝ} (hr : 0 ≤ r) : InG x l lam (r • y) := by
  obtain ⟨c, c0, rfl⟩ := h1
  exact ⟨fun i => r * c i, fun i => mul_nonneg hr (c0 i), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _⟩

omit [Fintype V] [Fintype Φ] [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
theorem InG.zero : InG x l lam 0 := ⟨0, fun _ => le_rfl, by simp⟩

omit [Fintype V] [Fintype Φ] [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
theorem InG.gen (i) : InG x l lam (cvx x l lam i) := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases q : j = i
    · rw [q, Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne q]
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]

omit [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
theorem InG.sum (y : V → EV m) (h : ∀ v, InG x l lam (y v)) : InG x l lam (∑ v, y v) := by
  classical
  refine Finset.induction_on Finset.univ ?_ fun a s ha ih => ?_
  · rw [Finset.sum_empty]; exact InG.zero
  · rw [Finset.sum_insert ha]; exact (h a).add ih

include P hl

omit [Fintype {f // ∃ v, 0 < lam ⬝ᵥ x v ∧ l f ⬝ᵥ x v = 0}] in
/-- THE CONE PART -/
theorem cut_gen : ∀ (n : ℕ) (y : EV m), nt l y < n → (∀ f, 0 ≤ l f ⬝ᵥ y) → 0 ≤ lam ⬝ᵥ y → InG x l lam y := by
  classical
  intro n
  induction n with
  | zero => intro y h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro y hn hy h0
  obtain ⟨c, c0, hc⟩ := P.comp y hy
  by_cases H : ∀ w, lam ⬝ᵥ x w < 0 → c w = 0
  · rw [hc]
    refine InG.sum _ fun v => ?_
    rcases lt_or_gt_of_ne (hl v) with q | q
    · rw [H v q, zero_smul]; exact InG.zero
    · exact (InG.gen (.inl ⟨v, q⟩)).smul (c0 v)
  push Not at H
  obtain ⟨w, w1, w2⟩ := H
  have cw : 0 < c w := lt_of_le_of_ne (c0 w) w2.symm
  obtain ⟨v, v1, cv⟩ : ∃ v, 0 < lam ⬝ᵥ x v ∧ 0 < c v := by
    by_contra k; push Not at k
    have : lam ⬝ᵥ y < 0 := by
      rw [hc, dotProduct_sum]
      refine Finset.sum_neg' (fun v _ => ?_) ⟨w, Finset.mem_univ w, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul]
        rcases lt_or_gt_of_ne (hl v) with q | q
        · exact mul_nonpos_of_nonneg_of_nonpos (c0 v) q.le
        · rw [le_antisymm (k v q) (c0 v), zero_mul]
      · rw [dotProduct_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg cw w1
    exact absurd h0 (not_le.2 this)
  have wv : w ≠ v := fun e => by rw [e] at w1; exact lt_asymm w1 v1
  have tv : ∀ f, l f ⬝ᵥ y = 0 → l f ⬝ᵥ x v = 0 ∧ l f ⬝ᵥ x w = 0 := fun f hf => ⟨tight P c0 hc hf cv, tight P c0 hc hf cw⟩
  by_cases E : Rdg (tb l x) v w
  · -- an edge
    have hu : InG x l lam (eu x lam (v, w)) := InG.gen (.inr ⟨(v, w), v1, w1, E⟩)
    obtain ⟨f, hf⟩ : ∃ f, 0 < l f ⬝ᵥ x v := by
      obtain ⟨f, hf⟩ := (Pol.sw P).nz v; exact ⟨f, by rw [dotProduct_comm]; exact hf⟩
    obtain ⟨r, r0, r1, r2⟩ := mvto (l := l) (y := y) (z := -eu x lam (v, w)) hy (fun f hf => by rw [dotProduct_neg, eu_dot, (tv f hf).1, (tv f hf).2, mul_zero, mul_zero, add_zero, neg_zero])
      ⟨f, by rw [dotProduct_neg, eu_dot]; exact neg_neg_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg v1.le (P.nn f w)) (mul_pos (neg_pos.2 w1) hf))⟩
    have := ih _ (lt_of_lt_of_le r2 (Nat.lt_succ_iff.1 hn)) r1 (by rw [dotProduct_add, dotProduct_smul, dotProduct_neg, eu_lam, neg_zero, smul_zero, add_zero]; exact h0)
    have e : y = y + r • -eu x lam (v, w) + r • eu x lam (v, w) := by rw [smul_neg, neg_add_cancel_right]
    rw [e]; exact this.add (hu.smul r0.le)
  · -- no edge
    obtain ⟨t, t1, t2, t3⟩ : ∃ t, (∀ f, l f ⬝ᵥ x v = 0 → l f ⬝ᵥ x w = 0 → l f ⬝ᵥ x t = 0) ∧ t ≠ v ∧ t ≠ w := by
      by_contra k; push Not at k
      refine E ⟨wv, fun t ht => ?_⟩
      by_cases q : t = v
      · exact .inl q
      · exact .inr (k t (fun f h1 h2 => by have := ht f (by unfold tb; rw [dotProduct_comm]; exact h1) (by unfold tb; rw [dotProduct_comm]; exact h2); unfold tb at this; rw [dotProduct_comm]; exact this) q)
    obtain ⟨p, hp⟩ := P.pos
    let a := (lam ⬝ᵥ x w) * (p ⬝ᵥ x t) - (lam ⬝ᵥ x t) * (p ⬝ᵥ x w)
    let b := (lam ⬝ᵥ x t) * (p ⬝ᵥ x v) - (lam ⬝ᵥ x v) * (p ⬝ᵥ x t)
    let g := (lam ⬝ᵥ x v) * (p ⬝ᵥ x w) - (lam ⬝ᵥ x w) * (p ⬝ᵥ x v)
    have g0 : 0 < g := by have := mul_pos v1 (hp w); have := mul_neg_of_neg_of_pos w1 (hp v); show 0 < _ - _; linarith
    obtain ⟨z, hz⟩ : ∃ z, z = a • x v + b • x w + g • x t := ⟨_, rfl⟩
    have ez : ∀ q : EV m, q ⬝ᵥ z = a * (q ⬝ᵥ x v) + b * (q ⬝ᵥ x w) + g * (q ⬝ᵥ x t) := fun q => by simp only [hz, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have z1 : lam ⬝ᵥ z = 0 := by rw [ez]; simp only [a, b, g]; ring
    have z2 : p ⬝ᵥ z = 0 := by rw [ez]; simp only [a, b, g]; ring
    have z0 : z ≠ 0 := fun q => by
      refine ext3 P wv t2 t3 (-(g⁻¹ * a)) (-(g⁻¹ * b)) ?_
      have : x t = g⁻¹ • (z - a • x v - b • x w) := by
        have : z - a • x v - b • x w = g • x t := by rw [hz]; abel
        rw [this, smul_smul, inv_mul_cancel₀ g0.ne', one_smul]
      rw [this, q, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul, neg_smul, neg_smul]; abel
    have no : ∀ z : EV m, p ⬝ᵥ z = 0 → z ≠ 0 → ∃ f, l f ⬝ᵥ z < 0 := fun z h1 h2 => by
      by_contra k; push Not at k
      obtain ⟨d, d0, hd⟩ := P.comp z k
      rw [hd, dotProduct_sum] at h1
      simp only [dotProduct_smul, smul_eq_mul] at h1
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (d0 v) (hp v).le).1 h1
      exact h2 (by rw [hd]; exact Finset.sum_eq_zero fun v hv => by rw [(mul_eq_zero.1 (this v hv)).resolve_right (hp v).ne', zero_smul])
    have tz : ∀ f, l f ⬝ᵥ y = 0 → l f ⬝ᵥ z = 0 := fun f hf => by
      obtain ⟨h1, h2⟩ := tv f hf
      rw [ez, h1, h2, t1 f h1 h2]; ring
    obtain ⟨r, r0, r1, r2⟩ := mvto (l := l) (y := y) (z := z) hy tz (no z z2 z0)
    obtain ⟨s, s0, s1, s2⟩ := mvto (l := l) (y := y) (z := -z) hy (fun f hf => by rw [dotProduct_neg, tz f hf, neg_zero]) (no (-z) (by rw [dotProduct_neg, z2, neg_zero]) (neg_ne_zero.2 z0))
    have i1 := ih _ (lt_of_lt_of_le r2 (Nat.lt_succ_iff.1 hn)) r1 (by rw [dotProduct_add, dotProduct_smul, z1, smul_zero, add_zero]; exact h0)
    have i2 := ih _ (lt_of_lt_of_le s2 (Nat.lt_succ_iff.1 hn)) s1 (by rw [dotProduct_add, dotProduct_smul, dotProduct_neg, z1, neg_zero, smul_zero, add_zero]; exact h0)
    have rs : 0 < r + s := add_pos r0 s0
    have e : y = (r + s)⁻¹ • (s • (y + r • z) + r • (y + s • -z)) := by
      have : s • (y + r • z) + r • (y + s • -z) = (r + s) • y := by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, mul_comm r s, smul_neg]; abel
      rw [this, smul_smul, inv_mul_cancel₀ rs.ne', one_smul]
    rw [e]; exact ((i1.smul s0.le).add (i2.smul r0.le)).smul (inv_pos.2 rs).le

/-- THE CUT -/
theorem cut_pol (hp : ∃ v, 0 < lam ⬝ᵥ x v) (hn : ∃ v, lam ⬝ᵥ x v < 0) : Pol (cvx x l lam) (cl x l lam) := by
  classical
  have gen : ∀ y : EV m, (∀ f, 0 ≤ l f ⬝ᵥ y) → 0 ≤ lam ⬝ᵥ y → InG x l lam y := fun y => cut_gen P hl (nt l y + 1) y (Nat.lt_succ_self _)
  obtain ⟨p, pp⟩ := P.pos
  have nn : ∀ f i, 0 ≤ l f ⬝ᵥ cvx x l lam i := by
    rintro f (v | e)
    · exact P.nn f v.1
    · show 0 ≤ l f ⬝ᵥ eu x lam e.1
      rw [eu_dot]; exact add_nonneg (mul_nonneg e.2.1.le (P.nn f _)) (mul_nonneg (neg_pos.2 e.2.2.1).le (P.nn f _))
  have ll : ∀ i, 0 ≤ lam ⬝ᵥ cvx x l lam i := by
    rintro (v | e)
    · exact v.2.le
    · exact (eu_lam e.1).ge
  have px : ∀ i, 0 < p ⬝ᵥ cvx x l lam i := by
    rintro (v | e)
    · exact pp v.1
    · show 0 < p ⬝ᵥ eu x lam e.1
      rw [eu_dot]; exact add_pos (mul_pos e.2.1 (pp _)) (mul_pos (neg_pos.2 e.2.2.1) (pp _))
  -- a form that is 0 on the new vertices of a face is 0 on the face
  have fz : ∀ (g y z : EV m), (∀ i, 0 ≤ g ⬝ᵥ cvx x l lam i) → (∀ i, g ⬝ᵥ cvx x l lam i = 0 → y ⬝ᵥ cvx x l lam i = 0) → InG x l lam z → g ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 := by
    rintro g y z h1 h2 ⟨c, c0, rfl⟩ h
    rw [dotProduct_sum] at h ⊢
    simp only [dotProduct_smul, smul_eq_mul] at h ⊢
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (c0 i) (h1 i)).1 h
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.1 (this i hi) with q | q
    · rw [q, zero_mul]
    · rw [h2 i q, mul_zero]
  -- a short step from a positive vertex
  have seg : ∀ v, 0 < lam ⬝ᵥ x v → ∀ w, ∃ e : ℝ, 0 < e ∧ InG x l lam (x v + e • x w) := fun v hv w => by
    obtain ⟨e, e0, he⟩ := small (ι := Unit) (fun _ => lam ⬝ᵥ x v) (fun _ => lam ⬝ᵥ x w) fun _ => hv
    refine ⟨e, e0, gen _ (fun f => ?_) ?_⟩
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact add_nonneg (P.nn f v) (mul_nonneg e0.le (P.nn f w))
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact (he ()).1.le
  have lne : ∀ f, l f ≠ 0 := fun f e => by obtain ⟨i, hi⟩ := P.nz f; rw [e, zero_dotProduct] at hi; exact lt_irrefl _ hi
  refine ⟨?_, ⟨p, px⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (f | _) i
    exacts [nn f.1 i, ll i]
  · rintro (f | _)
    · obtain ⟨v, v1, v2⟩ := f.2
      obtain ⟨i, hi⟩ := P.nz f.1
      obtain ⟨e, e0, he⟩ := seg v v1 i
      by_contra k; push Not at k
      have := fz 0 (l f.1) _ (fun i => by rw [zero_dotProduct]) (fun i _ => le_antisymm (k i) (nn f.1 i)) he (zero_dotProduct _)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, v2, zero_add] at this
      exact (mul_pos e0 hi).ne' this
    · obtain ⟨v, hv⟩ := hp; exact ⟨.inl ⟨v, hv⟩, hv⟩
  · rintro (v | e) y h
    · exact P.kv v.1 y fun f hf => h (.inl ⟨f, v.1, v.2, hf⟩) hf
    · obtain ⟨a, b, hab⟩ := rdg_kf (Pol.sw P) e.1.1 e.2.2.2 (y := y) fun f h1 h2 => by
        rw [dotProduct_comm] at h1 h2 ⊢
        refine h (.inl ⟨f, e.1.1, e.2.1, h1⟩) ?_
        show l f ⬝ᵥ eu x lam e.1 = 0
        rw [eu_dot, h1, h2, mul_zero, mul_zero, add_zero]
      have := h (.inr ()) (eu_lam e.1)
      change lam ⬝ᵥ y = 0 at this
      rw [hab, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
      refine ⟨b / (lam ⬝ᵥ x e.1.1), ?_⟩
      show y = _ • eu x lam e.1
      have h0 := e.2.1.ne'
      have a' : a = b / (lam ⬝ᵥ x e.1.1) * -(lam ⬝ᵥ x e.1.2) := by
        rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
      unfold eu
      rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ h0, ← a', add_comm]; exact hab
  · rintro (f | _) y h
    · obtain ⟨v, v1, v2⟩ := f.2
      refine P.kf f.1 y fun w hw => ?_
      obtain ⟨e, e0, he⟩ := seg v v1 w
      have := fz (l f.1) y _ (nn f.1) h he (by rw [dotProduct_add, dotProduct_smul, v2, hw, smul_zero, add_zero])
      have yv : y ⬝ᵥ x v = 0 := h (.inl ⟨v, v1⟩) v2
      rw [dotProduct_add, dotProduct_smul, yv, zero_add, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left e0.ne'
    · obtain ⟨v0, hv0⟩ := hp
      obtain ⟨w0, hw0⟩ := hn
      have pr : ∀ v w, 0 < lam ⬝ᵥ x v → lam ⬝ᵥ x w < 0 → (lam ⬝ᵥ x v) * (y ⬝ᵥ x w) = (lam ⬝ᵥ x w) * (y ⬝ᵥ x v) := fun v w h1 h2 => by
        have := fz lam y (eu x lam (v, w)) ll h (gen _ (fun f => by rw [eu_dot]; exact add_nonneg (mul_nonneg h1.le (P.nn f _)) (mul_nonneg (neg_pos.2 h2).le (P.nn f _))) (eu_lam _).ge) (eu_lam _)
        rw [eu_dot] at this; simp only at this; linarith
      refine ⟨(y ⬝ᵥ x v0) / (lam ⬝ᵥ x v0), ?_⟩
      have w1 : ∀ w, lam ⬝ᵥ x w < 0 → y ⬝ᵥ x w = (y ⬝ᵥ x v0) / (lam ⬝ᵥ x v0) * (lam ⬝ᵥ x w) := fun w hw => by
        have := pr v0 w hv0 hw
        rw [div_mul_eq_mul_div, eq_div_iff hv0.ne']; linarith
      have v1 : ∀ v, 0 < lam ⬝ᵥ x v → y ⬝ᵥ x v = (y ⬝ᵥ x v0) / (lam ⬝ᵥ x v0) * (lam ⬝ᵥ x v) := fun v hv => by
        have := pr v w0 hv hw0
        rw [w1 w0 hw0] at this
        exact mul_left_cancel₀ hw0.ne (by linarith)
      refine sub_eq_zero.1 (zero_of P v0 fun v => ?_)
      show (y - _ • lam) ⬝ᵥ x v = 0
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases lt_or_gt_of_ne (hl v) with q | q
      · rw [← w1 v q, sub_self]
      · rw [← v1 v q, sub_self]
  · have mix : ∀ (v : {v // 0 < lam ⬝ᵥ x v}) (e : {e // Eg x l lam e}) (c : ℝ), x v.1 ≠ c • eu x lam e.1 := fun v e c h => by
      have := congrArg (lam ⬝ᵥ ·) h
      simp only [dotProduct_smul, eu_lam, smul_zero] at this
      exact v.2.ne' this
    have pn : ∀ i (c : ℝ), c = 0 → ∀ z : EV m, cvx x l lam i ≠ c • z := fun i c hc z e => by
      have := px i; rw [e, hc, zero_smul, dotProduct_zero] at this; exact lt_irrefl _ this
    have tt : ∀ (e : {e // Eg x l lam e}) f, l f ⬝ᵥ eu x lam e.1 = 0 ↔ l f ⬝ᵥ x e.1.1 = 0 ∧ l f ⬝ᵥ x e.1.2 = 0 := fun e f => by
      rw [eu_dot]
      have a := mul_nonneg e.2.1.le (P.nn f e.1.2)
      have b := mul_nonneg (neg_pos.2 e.2.2.1).le (P.nn f e.1.1)
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2, mul_zero, mul_zero, add_zero]⟩
      · exact (mul_eq_zero.1 (show -(lam ⬝ᵥ x e.1.2) * (l f ⬝ᵥ x e.1.1) = 0 by linarith)).resolve_left (neg_pos.2 e.2.2.1).ne'
      · exact (mul_eq_zero.1 (show (lam ⬝ᵥ x e.1.1) * (l f ⬝ᵥ x e.1.2) = 0 by linarith)).resolve_left e.2.1.ne'
    rintro (v | e) (w | d) c h
    · exact congrArg _ (Subtype.ext (P.iv v.1 w.1 c h))
    · have h : eu x lam d.1 = c • x v.1 := h
      have c0 : c ≠ 0 := fun q => pn (.inr d) c q (x v.1) h
      exact absurd (show x v.1 = c⁻¹ • eu x lam d.1 by rw [h, smul_smul, inv_mul_cancel₀ c0, one_smul]) (mix v d _)
    · exact absurd h (mix w e c)
    · have h : eu x lam d.1 = c • eu x lam e.1 := h
      have s : ∀ f, l f ⬝ᵥ x e.1.1 = 0 → l f ⬝ᵥ x e.1.2 = 0 → l f ⬝ᵥ x d.1.1 = 0 ∧ l f ⬝ᵥ x d.1.2 = 0 := fun f h1 h2 =>
        (tt d f).1 (by rw [h, dotProduct_smul, (tt e f).2 ⟨h1, h2⟩, smul_zero])
      have cm : ∀ f v, tb l x v f ↔ l f ⬝ᵥ x v = 0 := fun f v => by unfold tb; rw [dotProduct_comm]
      have s1 := e.2.2.2.2 d.1.1 fun f h1 h2 => (cm _ _).2 (s f ((cm _ _).1 h1) ((cm _ _).1 h2)).1
      have s2 := e.2.2.2.2 d.1.2 fun f h1 h2 => (cm _ _).2 (s f ((cm _ _).1 h1) ((cm _ _).1 h2)).2
      refine congrArg _ (Subtype.ext (Prod.ext (s1.resolve_right fun q => ?_) (s2.resolve_left fun q => ?_)))
      · have := d.2.1; rw [q] at this; exact lt_asymm this e.2.2.1
      · have := d.2.2.1; rw [q] at this; exact lt_asymm this e.2.1
  · rintro (f | _) (g | _) c h
    · exact congrArg _ (Subtype.ext (P.jf f.1 g.1 c h))
    · obtain ⟨v, v1, v2⟩ := f.2
      have h : lam = c • l f.1 := h
      rw [h, smul_dotProduct, v2, smul_zero] at v1
      exact absurd v1 (lt_irrefl _)
    · obtain ⟨v, v1, v2⟩ := g.2
      have h : l g.1 = c • lam := h
      rw [h, smul_dotProduct, smul_eq_mul] at v2
      exact absurd (by rw [h, (mul_eq_zero.1 v2).resolve_right v1.ne', zero_smul]) (lne g.1)
    · rfl
  · intro y h
    refine gen y ?_ (h (.inr ()))
    -- the old forms without a positive vertex: go from an inner point to y
    by_contra k; push Not at k
    obtain ⟨f1, h1⟩ := k
    obtain ⟨v0, hv0⟩ := hp
    obtain ⟨e, e0, he⟩ := small (ι := Unit) (fun _ => lam ⬝ᵥ x v0) (fun _ => lam ⬝ᵥ ∑ v, x v) fun _ => hv0
    obtain ⟨z, hz⟩ : ∃ z, z = x v0 + e • ∑ v, x v := ⟨_, rfl⟩
    have zl : 0 < lam ⬝ᵥ z := by rw [hz, dotProduct_add, dotProduct_smul]; exact (he ()).1
    have zf : ∀ f, 0 < l f ⬝ᵥ z := fun f => by
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_sum]
      obtain ⟨i, hi⟩ := P.nz f
      exact add_pos_of_nonneg_of_pos (P.nn f v0) (mul_pos e0 (Finset.sum_pos' (fun v _ => P.nn f v) ⟨i, Finset.mem_univ i, hi⟩))
    obtain ⟨r, r0, r1, r2⟩ := mvto (l := l) (y := z) (z := y - z) (fun f => (zf f).le) (fun f hf => absurd hf (zf f).ne') ⟨f1, by rw [dotProduct_sub]; linarith [zf f1]⟩
    have ev : ∀ g : EV m, g ⬝ᵥ (z + r • (y - z)) = g ⬝ᵥ z + r * (g ⬝ᵥ y - g ⬝ᵥ z) := fun g => by rw [dotProduct_add, dotProduct_smul, dotProduct_sub]; rfl
    have rl : r < 1 := by
      have := r1 f1; rw [ev] at this
      by_contra q; push Not at q
      nlinarith [zf f1]
    obtain ⟨g, hg⟩ : ∃ g, l g ⬝ᵥ (z + r • (y - z)) = 0 := by
      by_contra q; push Not at q
      refine absurd r2 (not_lt.2 (Finset.card_le_card fun f _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, q f⟩))
    have gl : 0 < lam ⬝ᵥ (z + r • (y - z)) := by
      have h0 := h (.inr ()); change 0 ≤ lam ⬝ᵥ y at h0
      rw [ev]; nlinarith [mul_nonneg r0.le h0, mul_pos (sub_pos.2 rl) zl]
    obtain ⟨c, c0, hc⟩ := P.comp _ r1
    obtain ⟨v, v1, v2⟩ : ∃ v, 0 < c v ∧ 0 < lam ⬝ᵥ x v := by
      by_contra q; push Not at q
      rw [hc, dotProduct_sum] at gl
      refine absurd gl (not_lt.2 (Finset.sum_nonpos fun v _ => ?_))
      rw [dotProduct_smul, smul_eq_mul]
      rcases (c0 v).eq_or_lt with a | a
      · rw [← a, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos a.le (q v a)
    have gy := h (.inl ⟨g, v, v2, tight P c0 hc hg v1⟩)
    change 0 ≤ l g ⬝ᵥ y at gy
    rw [ev] at hg
    nlinarith [mul_nonneg r0.le gy, mul_pos (sub_pos.2 rl) (zf g)]

end cut

end PT4.Jl
