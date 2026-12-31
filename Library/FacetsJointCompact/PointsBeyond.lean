/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallChanges
public import Library.MarkedFacesJoint.Paths

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Bey x l Z w phi`: D with the vertices x_v, the facet forms l_A and the table Z in the hyperplane phi = 1 of R^4; one point w_A for each facet A, beyond A only, and so low that l_A(w_A) l_C(w_C) < l_A(w_C) l_C(w_A) for A /= C.

One point beyond each facet of A 3-polytope.
Signs: at x_v both terms are >= 0; at w_C they are > 0 for C /= A, B, and at w_B the last condition gives > 0. The forms describe K (`Bey.dec`): if a point z has l_A(z) < 0 for one A, take r with l_A(z - r w_A) = 0; the forms of the edges of A are then >= 0 at z - r w_A, so it is in the cone of the facet A (`facet_cone`). `edge2`: the span of an edge has dimension 2 (`rdg_kf`), and of three points on a line one is between two others, so it is no vertex.

Notes on the statements. One point y, dimension 3. No cited theorem.

=== STATEMENTS
* Bey, kpol, edge2 : One point beyond each facet of A 3-polytope. `Bey x l Z w phi`: D with the vertices x_v, the facet forms l_A and the table Z in the hyperplane phi = 1 of R^4; one point w_A for each facet A, beyond A only, and so low that l_A(w_A) l_C(w_C) < l_A(w_C) l_C(w_A) for A /= C.
* all0 : a vector with form values 0 is 0
* spn0 : a form with the values 0 at all vertices is 0
* dec : a point that all forms of K admit is in D, or it is on one segment from the facet A to w_A
-/

/-! # Facets joint compact: points beyond

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqT

open PT4.Dm PT4.Jc PT4.Jl PT4.Jp PT4.Fp PT4.Fdm

variable {V Φ : Type} [Fintype V] [Fintype Φ]

/-- the ordered pairs of facets with a common edge -/
abbrev Rg (Z : Φ → V → Prop) : Type := {p : Φ × Φ // Rdg Z p.1 p.2}

/-- the vertices of K: those of D, and one for each facet of D -/
def kX (x : V → EV 4) (w : Φ → EV 4) : V ⊕ Φ → EV 4 := Sum.elim x w

/-- the forms of K: the plane of the edge A ∩ B and the point w_A -/
def kL (Z : Φ → V → Prop) (l : Φ → EV 4) (w : Φ → EV 4) (p : Rg Z) : EV 4 := rf l p.1.1 (w p.1.1) p.1.2

/-- the table of K -/
def kT (Z : Φ → V → Prop) (p : Rg Z) : V ⊕ Φ → Prop := Sum.elim (fun v => Z p.1.1 v ∧ Z p.1.2 v) fun C => C = p.1.1

/-- the points w_A are beyond the facet A only, and low -/
structure Bey (x : V → EV 4) (l : Φ → EV 4) (Z : Φ → V → Prop) (w : Φ → EV 4) (φ : EV 4) : Prop where
  P : Pol x l
  tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v
  h1 : ∀ v, φ ⬝ᵥ x v = 1
  hw : ∀ A, φ ⬝ᵥ w A = 1
  ng : ∀ A, l A ⬝ᵥ w A < 0
  ps : ∀ A C, A ≠ C → 0 < l A ⬝ᵥ w C
  dt : ∀ A C, A ≠ C → (l A ⬝ᵥ w A) * (l C ⬝ᵥ w C) < (l A ⬝ᵥ w C) * (l C ⬝ᵥ w A)

variable {x : V → EV 4} {l : Φ → EV 4} {Z : Φ → V → Prop} {w : Φ → EV 4} {φ : EV 4}

theorem kd (p : Rg Z) (y : EV 4) : kL Z l w p ⬝ᵥ y = -(l p.1.1 ⬝ᵥ w p.1.1) * (l p.1.2 ⬝ᵥ y) + (l p.1.2 ⬝ᵥ w p.1.1) * (l p.1.1 ⬝ᵥ y) := by
  simp only [kL, rf, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem Rdg.sy {A B : Φ} (h : Rdg Z A B) : Rdg Z B A := ⟨h.1.symm, fun g hg => (h.2 g fun v a b => hg v b a).symm⟩

/-- a vector with form values 0 is 0 -/
theorem all0 {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → EV m} {l : κ → EV m} (P : Pol x l) {y : EV m} (h : ∀ f, l f ⬝ᵥ y = 0) : y = 0 := by
  obtain ⟨L, hL⟩ := P.pos
  obtain ⟨c, c0, hc⟩ := P.comp y fun f => (h f).ge
  obtain ⟨d, d0, hd⟩ := P.comp (-y) fun f => by rw [dotProduct_neg, h f, neg_zero]
  have e1 : L ⬝ᵥ y = ∑ i, c i * (L ⬝ᵥ x i) := by
    conv_lhs => rw [hc]
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have e2 : L ⬝ᵥ (-y) = ∑ i, d i * (L ⬝ᵥ x i) := by
    conv_lhs => rw [hd]
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have p1 : 0 ≤ ∑ i, c i * (L ⬝ᵥ x i) := Finset.sum_nonneg fun i _ => mul_nonneg (c0 i) (hL i).le
  have p2 : 0 ≤ ∑ i, d i * (L ⬝ᵥ x i) := Finset.sum_nonneg fun i _ => mul_nonneg (d0 i) (hL i).le
  rw [dotProduct_neg] at e2
  have z : ∑ i, c i * (L ⬝ᵥ x i) = 0 := by linarith
  have := fun i => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (c0 i) (hL i).le).1 z i (Finset.mem_univ i))).resolve_right (hL i).ne'
  rw [hc]; exact Finset.sum_eq_zero fun i _ => by rw [this i, zero_smul]

/-- a form with the values 0 at all vertices is 0 -/
theorem spn0 {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → EV m} {l : κ → EV m} (P : Pol x l) {y : EV m} (h : ∀ v, y ⬝ᵥ x v = 0) : y = 0 := by
  by_cases n : Nonempty κ
  · obtain ⟨f⟩ := n
    obtain ⟨c, hc⟩ := P.kf f y fun i _ => h i
    obtain ⟨i, hi⟩ := P.nz f
    have := h i; rw [hc, smul_dotProduct, smul_eq_mul] at this
    rw [hc, (mul_eq_zero.1 this).resolve_right hi.ne', zero_smul]
  · exact all0 P fun f => (n ⟨f⟩).elim

namespace Bey

variable (H : Bey x l Z w φ)

include H

theorem tz : tb x l = Z := funext fun f => funext fun v => propext (H.tab f v)

theorem nn (f v) : 0 ≤ l f ⬝ᵥ x v := H.P.nn f v

theorem kval (p : Rg Z) (u : V ⊕ Φ) : 0 ≤ kL Z l w p ⬝ᵥ kX x w u ∧ (kL Z l w p ⬝ᵥ kX x w u = 0 ↔ kT Z p u) := by
  obtain ⟨⟨A, B⟩, R⟩ := p
  have BA : B ≠ A := R.1
  have a := H.ng A; have b := H.ps B A BA
  rw [kd]
  rcases u with v | C
  · show 0 ≤ -(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) ∧ (-(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) = 0 ↔ Z A v ∧ Z B v)
    rw [← H.tab, ← H.tab]
    have q1 := mul_nonneg (neg_pos.2 a).le (H.nn B v); have q2 := mul_nonneg b.le (H.nn A v)
    refine ⟨add_nonneg q1 q2, fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']; ring⟩
    exact ⟨(mul_eq_zero.1 (by linarith : (l B ⬝ᵥ w A) * (l A ⬝ᵥ x v) = 0)).resolve_left b.ne', (mul_eq_zero.1 (by linarith : -(l A ⬝ᵥ w A) * (l B ⬝ᵥ x v) = 0)).resolve_left (neg_pos.2 a).ne'⟩
  · show 0 ≤ -(l A ⬝ᵥ w A) * (l B ⬝ᵥ w C) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ w C) ∧ (-(l A ⬝ᵥ w A) * (l B ⬝ᵥ w C) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ w C) = 0 ↔ C = A)
    by_cases h : C = A
    · subst h; exact ⟨by linarith, iff_of_true (by ring) rfl⟩
    · have : 0 < -(l A ⬝ᵥ w A) * (l B ⬝ᵥ w C) + (l B ⬝ᵥ w A) * (l A ⬝ᵥ w C) := by
        by_cases h' : C = B
        · subst h'; have := H.dt A C (Ne.symm h); nlinarith
        · exact add_pos (mul_pos (neg_pos.2 a) (H.ps B C (Ne.symm h'))) (mul_pos b (H.ps A C (Ne.symm h)))
      exact ⟨this.le, iff_of_false this.ne' h⟩

/-- a point that all forms of K admit is in D, or it is on one segment from the facet A to w_A -/
theorem dec {z : EV 4} (hz : ∀ p, 0 ≤ kL Z l w p ⬝ᵥ z) : (∀ A, 0 ≤ l A ⬝ᵥ z) ∨ ∃ (A : Φ) (r : ℝ) (z' : EV 4), 0 < r ∧ z = z' + r • w A ∧ (∀ B, 0 ≤ l B ⬝ᵥ z') ∧ l A ⬝ᵥ z = r * (l A ⬝ᵥ w A) := by
  by_cases h : ∀ A, 0 ≤ l A ⬝ᵥ z
  · exact .inl h
  push Not at h
  obtain ⟨A, hA⟩ := h
  have a := H.ng A
  set r := (l A ⬝ᵥ z) / (l A ⬝ᵥ w A) with hr
  have r0 : 0 < r := div_pos_of_neg_of_neg hA a
  have e : l A ⬝ᵥ z = r * (l A ⬝ᵥ w A) := by rw [hr, div_mul_cancel₀ _ a.ne]
  refine .inr ⟨A, r, z - r • w A, r0, by abel, ?_, e⟩
  refine facet_cone H.P A (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, e, sub_self]) fun B R => ?_
  have k := hz ⟨(A, B), H.tz ▸ R⟩
  rw [kd] at k
  have k' : 0 ≤ -(l A ⬝ᵥ w A) * (l B ⬝ᵥ (z - r • w A)) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; simp only [e] at k; nlinarith
  exact nonneg_of_mul_nonneg_right k' (neg_pos.2 a)

theorem kkv (u : V ⊕ Φ) (y : EV 4) (h : ∀ p, kT Z p u → kL Z l w p ⬝ᵥ y = 0) : ∃ c : ℝ, y = c • kX x w u := by
  rcases u with v | A
  · refine H.P.kv v y fun A hA => ?_
    obtain ⟨B, R, hB⟩ := vtx_rdg H.P A (by norm_num) hA
    rw [H.tz] at R
    have k1 := h ⟨(A, B), R⟩ ⟨(H.tab _ _).1 hA, (H.tab _ _).1 hB⟩
    have k2 := h ⟨(B, A), Rdg.sy R⟩ ⟨(H.tab _ _).1 hB, (H.tab _ _).1 hA⟩
    rw [kd] at k1 k2
    have d := H.dt A B R.1.symm
    simp only at k1 k2
    have : ((l A ⬝ᵥ w B) * (l B ⬝ᵥ w A) - (l A ⬝ᵥ w A) * (l B ⬝ᵥ w B)) * (l A ⬝ᵥ y) = 0 := by linear_combination (l A ⬝ᵥ w B) * k1 + (l A ⬝ᵥ w A) * k2
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  · have a := H.ng A
    set r := (l A ⬝ᵥ y) / (l A ⬝ᵥ w A) with hr
    have e : l A ⬝ᵥ y = r * (l A ⬝ᵥ w A) := by rw [hr, div_mul_cancel₀ _ a.ne]
    have z0 : l A ⬝ᵥ (y - r • w A) = 0 := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, e, sub_self]
    have zB : ∀ B, Rdg (tb x l) A B → l B ⬝ᵥ (y - r • w A) = 0 := fun B R => by
      have k := h ⟨(A, B), H.tz ▸ R⟩ rfl
      rw [kd] at k
      have : (l A ⬝ᵥ w A) * (l B ⬝ᵥ (y - r • w A)) = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; simp only [e] at k; linear_combination -k
      exact (mul_eq_zero.1 this).resolve_left a.ne
    have p1 := facet_cone H.P A z0 fun B R => (zB B R).ge
    have p2 := facet_cone H.P A (z := -(y - r • w A)) (by rw [dotProduct_neg, z0, neg_zero]) fun B R => by rw [dotProduct_neg, zB B R, neg_zero]
    exact ⟨r, sub_eq_zero.1 (all0 H.P fun B => le_antisymm (by have q := p2 B; rw [dotProduct_neg (l B) (y - r • w A)] at q; exact neg_nonneg.1 q) (p1 B))⟩

theorem kkf (p : Rg Z) (y : EV 4) (h : ∀ u, kT Z p u → y ⬝ᵥ kX x w u = 0) : ∃ c : ℝ, y = c • kL Z l w p := by
  obtain ⟨⟨A, B⟩, R⟩ := p
  obtain ⟨a, b, rfl⟩ := rdg_kf H.P A (g := B) (H.tz.symm ▸ R) (y := y) fun v h1 h2 => h (.inl v) ⟨(H.tab _ _).1 h1, (H.tab _ _).1 h2⟩
  have k : (a • l A + b • l B) ⬝ᵥ w A = 0 := h (.inr A) rfl
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at k
  have n := (H.ng A).ne
  have e : a = -(b * (l B ⬝ᵥ w A)) / (l A ⬝ᵥ w A) := by rw [eq_div_iff n]; linarith
  refine ⟨-b / (l A ⬝ᵥ w A), ?_⟩
  show _ = (-b / (l A ⬝ᵥ w A)) • ((-(l A ⬝ᵥ w A)) • l B + (l B ⬝ᵥ w A) • l A)
  rw [smul_add, smul_smul, smul_smul, e]
  rw [show -b / (l A ⬝ᵥ w A) * -(l A ⬝ᵥ w A) = b by field_simp, show -(b * (l B ⬝ᵥ w A)) / (l A ⬝ᵥ w A) = -b / (l A ⬝ᵥ w A) * (l B ⬝ᵥ w A) by ring, add_comm]

theorem knz (p : Rg Z) : ∃ v, 0 < kL Z l w p ⬝ᵥ x v := by
  obtain ⟨v, hv⟩ := H.P.nz p.1.1
  exact ⟨v, lt_of_le_of_ne (H.kval p (.inl v)).1 fun k => hv.ne' ((H.tab _ _).2 ((H.kval p (.inl v)).2.1 k.symm).1)⟩

theorem kph (u : V ⊕ Φ) : φ ⬝ᵥ kX x w u = 1 := by rcases u with v | A; exacts [H.h1 v, H.hw A]

theorem kiv (u u' : V ⊕ Φ) (h : kX x w u' = kX x w u) : u' = u := by
  rcases u with v | A <;> rcases u' with v' | A'
  · exact congrArg _ (H.P.iv v v' 1 (by rw [one_smul]; exact h))
  · have a := H.ng A'; have b := H.nn A' v
    rw [show w A' = x v from h] at a; linarith
  · have a := H.ng A; have b := H.nn A v'
    rw [show x v' = w A from h] at b; linarith
  · by_contra n
    have a := H.ng A; have b := H.ps A A' fun k => n (by rw [k])
    rw [show w A' = w A from h] at b; linarith

theorem kjf (p q : Rg Z) (c : ℝ) (h : kL Z l w q = c • kL Z l w p) : q = p := by
  have z : ∀ u, kT Z p u → kT Z q u := fun u hu => (H.kval q u).2.1 (by rw [h, smul_dotProduct, (H.kval p u).2.2 hu, smul_zero])
  obtain ⟨⟨A, B⟩, R⟩ := p; obtain ⟨⟨A', B'⟩, R'⟩ := q
  have e : A = A' := z (.inr A) rfl
  subst e
  have : B' = A ∨ B' = B := R.2 B' fun v a b => (z (.inl v) ⟨a, b⟩).2
  rcases this with k | k
  · exact (R'.1 k).elim
  · subst k; rfl

/-- **K IS A POLYTOPE** with triangles as facets -/
theorem kpol [Fintype (Rg Z)] : Pol (kX x w) (kL Z l w) where
  nn p u := (H.kval p u).1
  pos := ⟨φ, fun u => by rw [H.kph]; exact one_pos⟩
  nz p := by obtain ⟨v, hv⟩ := H.knz p; exact ⟨.inl v, hv⟩
  kv u y h := H.kkv u y fun p hp => h p ((H.kval p u).2.2 hp)
  kf p y h := H.kkf p y fun u hu => h u ((H.kval p u).2.2 hu)
  iv u u' c h := H.kiv u u' (by
    have := congrArg (φ ⬝ᵥ ·) h
    simp only [dotProduct_smul, H.kph, smul_eq_mul, mul_one] at this
    rw [h, ← this, one_smul])
  jf p q c h := H.kjf p q c h
  comp z hz := by
    classical
    obtain h | ⟨A, r, z', r0, rfl, h, -⟩ := H.dec hz
    · obtain ⟨c, c0, rfl⟩ := H.P.comp z h
      exact ⟨Sum.elim c 0, by rintro (v | A); exacts [c0 v, le_rfl], by simp [kX]⟩
    · obtain ⟨c, c0, rfl⟩ := H.P.comp z' h
      refine ⟨Sum.elim c (Pi.single A r), ?_, ?_⟩
      · rintro (v | B)
        · exact c0 v
        · show 0 ≤ (Pi.single A r : Φ → ℝ) B
          by_cases k : B = A
          · subst k; rw [Pi.single_eq_same]; exact r0.le
          · rw [Pi.single_eq_of_ne k]
      · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, kX]
        congr 1
        rw [Finset.sum_eq_single A (fun B _ k => by rw [Pi.single_eq_of_ne k, zero_smul]) fun k => (k (Finset.mem_univ _)).elim, Pi.single_eq_same]

end Bey

/-- an edge of D has exactly two vertices -/
theorem edge2 (P : Pol x l) (tab : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) (h1 : ∀ v, φ ⬝ᵥ x v = 1) {A B : Φ} (R : Rdg Z A B) : ∃ a b, a ≠ b ∧ ∀ v, (Z A v ∧ Z B v) ↔ v = a ∨ v = b := by
  have tz : tb x l = Z := funext fun f => funext fun v => propext (tab f v)
  -- the span of the vertices of the edge has dimension 2
  have kerd : finrank ℝ (LinearMap.ker (vd (l A)) ⊓ LinearMap.ker (vd (l B)) : Submodule ℝ (EV 4)) ≤ 2 := by
    obtain ⟨i, hi⟩ := P.nz A
    have a : LinearMap.ker (vd (l A)) < ⊤ := lt_top_iff_ne_top.2 fun k => hi.ne' (by
      have : x i ∈ LinearMap.ker (vd (l A)) := by rw [k]; trivial
      exact this)
    have a' := Submodule.finrank_lt_finrank_of_lt a
    rw [finrank_top, finrank_fin_fun] at a'
    by_contra k
    have e := Submodule.eq_of_le_of_finrank_le (inf_le_left : LinearMap.ker (vd (l A)) ⊓ LinearMap.ker (vd (l B)) ≤ LinearMap.ker (vd (l A))) (by omega)
    exact R.1 (sub_eq P fun v hv => by
      have : x v ∈ LinearMap.ker (vd (l A)) := hv
      rw [← e] at this; exact this.2)
  -- two vertices
  have two : ∀ a, ∃ b, b ≠ a ∧ Z A b ∧ Z B b := fun a => by
    by_contra k; push Not at k
    -- all forms that are 0 at x a are combinations of l A and l B
    have q : ∀ y : EV 4, y ⬝ᵥ x a = 0 → ∃ s t : ℝ, y = s • l A + t • l B := fun y hy => rdg_kf P A (g := B) (tz.symm ▸ R) fun v h1 h2 => by
      by_cases j : v = a
      · rw [j]; exact hy
      · exact (k v j ((tab _ _).1 h1) ((tab _ _).1 h2)).elim
    have d1 : LinearMap.ker (vd (x a)) ≤ Submodule.span ℝ {l A, l B} := fun y hy => by
      obtain ⟨s, t, rfl⟩ := q y (by rw [dotProduct_comm]; exact hy)
      exact Submodule.mem_span_pair.2 ⟨s, t, rfl⟩
    have d2 := (Submodule.finrank_mono d1).trans ((finrank_span_le_card (R := ℝ) ({l A, l B} : Set (EV 4))).trans (by simpa using Finset.card_le_two))
    have d3 := LinearMap.finrank_range_add_finrank_ker (vd (x a))
    have d4 := (LinearMap.range (vd (x a))).finrank_le
    rw [finrank_self] at d4; rw [finrank_fin_fun] at d3; omega
  obtain ⟨v0⟩ : Nonempty V := by obtain ⟨i, -⟩ := P.nz A; exact ⟨i⟩
  obtain ⟨a, -, a1, a2⟩ := two v0
  obtain ⟨b, ba, b1, b2⟩ := two a
  refine ⟨a, b, ba.symm, fun v => ⟨fun ⟨v1, v2⟩ => ?_, by rintro (rfl | rfl); exacts [⟨a1, a2⟩, ⟨b1, b2⟩]⟩⟩
  by_contra n; push Not at n
  -- three points on a line: one is between the others
  have mem : ∀ u, Z A u → Z B u → x u ∈ (LinearMap.ker (vd (l A)) ⊓ LinearMap.ker (vd (l B)) : Submodule ℝ (EV 4)) := fun u h h' => ⟨(tab _ _).2 h, (tab _ _).2 h'⟩
  have inj : ∀ u u', x u = x u' → u = u' := fun u u' h => P.iv u' u 1 (by rw [one_smul]; exact h)
  have dep : ¬ LinearIndependent ℝ ![x a, x b, x v] := fun li => by
    have c1 := finrank_span_eq_card li
    have c2 : Submodule.span ℝ (Set.range ![x a, x b, x v]) ≤ LinearMap.ker (vd (l A)) ⊓ LinearMap.ker (vd (l B)) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [mem a a1 a2, mem b b1 b2, mem v v1 v2])
    have := (Submodule.finrank_mono c2).trans kerd
    rw [c1, Fintype.card_fin] at this; omega
  rw [Fintype.not_linearIndependent_iff] at dep
  obtain ⟨g, hg, i, hi⟩ := dep
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  have hs : g 0 + g 1 + g 2 = 0 := by have := congrArg (φ ⬝ᵥ ·) hg; simpa [dotProduct_add, dotProduct_smul, h1] using this
  -- the point with the sign alone is a positive combination of the two others
  have key : ∀ (p q r : V) (s t : ℝ), p ≠ q → 0 ≤ s → 0 ≤ t → s + t = 1 → x r = s • x p + t • x q → r = p ∨ r = q := fun p q r s t n s0 t0 st e => by
    rcases s0.eq_or_lt with k | k
    · right; apply inj; rw [e, ← k]; rw [← k] at st; rw [show t = 1 by linarith]; simp
    rcases t0.eq_or_lt with k' | k'
    · left; apply inj; rw [e, ← k']; rw [← k'] at st; rw [show s = 1 by linarith]; simp
    have z : ∀ f, l f ⬝ᵥ x r = 0 → l f ⬝ᵥ x p = 0 := fun f hf => by
      rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hf
      have := mul_nonneg t0 (P.nn f q); have := mul_nonneg s0 (P.nn f p)
      exact (mul_eq_zero.1 (by linarith : s * (l f ⬝ᵥ x p) = 0)).resolve_left k.ne'
    obtain ⟨c, hc⟩ := P.kv r (x p) z
    exact .inl (P.iv r p c hc).symm
  have tri : ∀ (p q r : V) (α β γ : ℝ), p ≠ q → r ≠ p → r ≠ q → α • x p + β • x q + γ • x r = 0 → α + β + γ = 0 → 0 ≤ α * β → γ = 0 := fun p q r α β γ n n1 n2 e s ab => by
    by_contra g0
    have e' : x r = (-α / γ) • x p + (-β / γ) • x q := by
      have : γ • x r = (-α) • x p + (-β) • x q := by rw [neg_smul, neg_smul]; linear_combination (exp := 1) e
      calc x r = γ⁻¹ • γ • x r := by rw [smul_smul, inv_mul_cancel₀ g0, one_smul]
        _ = _ := by rw [this, smul_add, smul_smul, smul_smul]; congr 2 <;> ring
    have sg : 0 ≤ -α / γ ∧ 0 ≤ -β / γ := by
      have s1 : -α / γ + -β / γ = 1 := by field_simp; linarith
      have s2 : 0 ≤ (-α / γ) * (-β / γ) := by rw [show (-α / γ) * (-β / γ) = (α * β) / (γ * γ) by field_simp]; exact div_nonneg ab (mul_self_nonneg _)
      constructor <;> by_contra k <;> push Not at k <;> nlinarith
    rcases key p q r _ _ n sg.1 sg.2 (by field_simp; linarith) e' with k | k
    exacts [n1 k, n2 k]
  -- two of the three numbers have a product ≥ 0
  have pos3 : 0 ≤ g 0 * g 1 ∨ 0 ≤ g 0 * g 2 ∨ 0 ≤ g 1 * g 2 := by
    by_contra k; push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    nlinarith [mul_pos_of_neg_of_neg k1 k2, mul_pos_of_neg_of_neg k1 k3, sq_nonneg (g 0), sq_nonneg (g 1), mul_nonneg (sq_nonneg (g 0)) (mul_pos_of_neg_of_neg k1 k3).le]
  have z3 : ∀ (p q : V) (α β : ℝ), p ≠ q → α • x p + β • x q = 0 → α + β = 0 → α = 0 ∧ β = 0 := fun p q α β n e s => by
    have b' : β = -α := by linarith
    have : α = 0 := by
      by_contra k
      rw [b', neg_smul, ← sub_eq_add_neg, ← smul_sub] at e
      exact n (inj _ _ (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left k)))
    exact ⟨this, by rw [b', this, neg_zero]⟩
  have all : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    rcases pos3 with k | k | k
    · have := tri a b v _ _ _ ba.symm n.1 n.2 hg hs k
      rw [this, zero_smul, add_zero] at hg; rw [this, add_zero] at hs
      have := z3 a b _ _ ba.symm hg hs; tauto
    · have := tri a v b _ _ _ n.1.symm ba n.2.symm (by rw [← hg]; abel) (by linarith) k
      rw [this, zero_smul, add_zero] at hg; rw [this, add_zero] at hs
      have := z3 a v _ _ n.1.symm hg hs; tauto
    · have := tri b v a _ _ _ n.2.symm ba.symm n.1.symm (by rw [← hg]; abel) (by linarith) k
      rw [this, zero_smul, zero_add] at hg; rw [this, zero_add] at hs
      have := z3 b v _ _ n.2.symm hg hs; tauto
  fin_cases i
  exacts [hi all.1, hi all.2.1, hi all.2.2]

end PT4.JqT
