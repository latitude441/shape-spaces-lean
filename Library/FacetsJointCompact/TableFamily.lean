/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LEMMA `TabFam`.
Words: L_p finitely many forms with no common zero but 0; a vector z is nonneg if all L_p.z >= 0; its zero set is {p : L_p.z = 0}. (`step`) If z is nonneg and b_p > 0 only where L_p.z > 0, some b_p > 0, there is a largest s > 0 with L_p.z - s b_p >= 0 for all p, and one new zero. (`ray`) g nonneg, L_p.u = 0 on the zeros of g, u no multiple of g: g + s u (or g - s u) is nonneg, not 0, and has more zeros than g. (`gen`) If for each nonneg z /= 0 there is a g_k, nonneg, with some L_p.g_k > 0 and the zeros of z, then each nonneg z is in the cone of the g_k: subtract s g_k, induction on the number of p with L_p.z /= 0. Use 1: L = the forms m, g = the vectors x. A nonneg z /= 0 is a sum of x_w; one x_w with factor > 0 has the zeros of z; enlarge its zero set to a maximal one. Use 2 (dual): L = the vectors x, g = the forms m. Let u /= 0 be >= 0 on all x_w. Some m_f is 0 at all x_w with u.x_w = 0: else the sum q of these x_w has m_f.q > 0 for all f, so q - e v is in the cone for each v and small e > 0; with u.v > 0 this contradicts u >= 0 on the cone and u.q = 0. So: vectors with maximal zero sets generate; forms with maximal zero sets generate all m_f, so they describe the cone; `ray` gives that the zeros fix the vector and the form up to a factor. One vector and one form for each maximal zero set, chosen from the table, so the same for all y. The last clause: if f has four independent zeros and f' has the zeros of f, both forms are 0 on one 4-dimensional space of R^5, so they are proportional, and f is maximal.

Notes on the statements. F is any set of functions. No cited theorem.

=== STATEMENTS
* cone_pol : One point, any dimension: a pointed cone with vectors x that span, forms m that describe it: the vectors and the forms with maximal zero sets, one for each zero set, are a `Pol`.
* reps : One row for each maximal set
* up1 : a vector with the zeros of z
* up2 : a form with the zeros of u
* two_on : Two forms that are 0 on one space of dimension 4 in R^5
-/

/-! # Facets joint compact: table family

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp

section

variable {n : ℕ} {P : Type} [Fintype P]

theorem step {a b : P → ℝ} (a0 : ∀ p, 0 ≤ a p) (ab : ∀ p, 0 < b p → 0 < a p) (h : ∃ p, 0 < b p) : ∃ s : ℝ, 0 < s ∧ (∀ p, 0 ≤ a p - s * b p) ∧ ∃ p, 0 < b p ∧ a p - s * b p = 0 := by
  classical
  obtain ⟨p0, h0⟩ := h
  obtain ⟨p, hp, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun p => 0 < b p) (fun p => a p / b p) ⟨p0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have bp := (Finset.mem_filter.1 hp).2
  refine ⟨a p / b p, div_pos (ab p bp) bp, fun q => ?_, p, bp, by rw [div_mul_cancel₀ _ bp.ne', sub_self]⟩
  by_cases k : 0 < b q
  · have := hm q (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩)
    rw [le_div_iff₀ k] at this; linarith
  · have := mul_nonpos_of_nonneg_of_nonpos (div_pos (ab p bp) bp).le (not_lt.1 k); linarith [a0 q]

variable {L : P → EV n} (pt : ∀ z, (∀ p, L p ⬝ᵥ z = 0) → z = 0)

include pt

theorem ray {g u : EV n} (g0 : ∀ p, 0 ≤ L p ⬝ᵥ g) (hu : ∀ p, L p ⬝ᵥ g = 0 → L p ⬝ᵥ u = 0) (nu : ¬ ∃ c : ℝ, u = c • g) :
    ∃ z, z ≠ 0 ∧ (∀ p, 0 ≤ L p ⬝ᵥ z) ∧ (∀ p, L p ⬝ᵥ g = 0 → L p ⬝ᵥ z = 0) ∧ ∃ p, L p ⬝ᵥ z = 0 ∧ L p ⬝ᵥ g ≠ 0 := by
  have main : ∀ u : EV n, (∀ p, L p ⬝ᵥ g = 0 → L p ⬝ᵥ u = 0) → (¬ ∃ c : ℝ, u = c • g) → (∃ p, 0 < L p ⬝ᵥ u) →
      ∃ z, z ≠ 0 ∧ (∀ p, 0 ≤ L p ⬝ᵥ z) ∧ (∀ p, L p ⬝ᵥ g = 0 → L p ⬝ᵥ z = 0) ∧ ∃ p, L p ⬝ᵥ z = 0 ∧ L p ⬝ᵥ g ≠ 0 := fun u hu nu hp => by
    have gp : ∀ p, 0 < L p ⬝ᵥ u → 0 < L p ⬝ᵥ g := fun p k => lt_of_le_of_ne (g0 p) fun q => k.ne' (hu p q.symm)
    obtain ⟨s, s0, h1, p, h2, h3⟩ := step g0 gp hp
    have e : ∀ p, L p ⬝ᵥ (g - s • u) = L p ⬝ᵥ g - s * (L p ⬝ᵥ u) := fun p => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    refine ⟨g - s • u, fun q => nu ⟨s⁻¹, ?_⟩, fun p => by rw [e]; exact h1 p, fun p k => by rw [e, k, hu p k, mul_zero, sub_zero], p, by rw [e]; exact h3, (gp p h2).ne'⟩
    rw [sub_eq_zero.1 q, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
  by_cases k : ∃ p, 0 < L p ⬝ᵥ u
  · exact main u hu nu k
  · push Not at k
    refine main (-u) (fun p h => by rw [dotProduct_neg, hu p h, neg_zero]) (fun ⟨c, hc⟩ => nu ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩) ?_
    by_contra q; push Not at q
    refine nu ⟨0, ?_⟩
    rw [zero_smul]
    exact pt u fun p => le_antisymm (k p) (by have := q p; rw [dotProduct_neg] at this; linarith)

theorem gen {K : Type} [Fintype K] {g : K → EV n} (G0 : ∀ k p, 0 ≤ L p ⬝ᵥ g k) (H : ∀ z, z ≠ 0 → (∀ p, 0 ≤ L p ⬝ᵥ z) → ∃ k, (∀ p, L p ⬝ᵥ z = 0 → L p ⬝ᵥ g k = 0) ∧ ∃ p, 0 < L p ⬝ᵥ g k) (z : EV n) (hz : ∀ p, 0 ≤ L p ⬝ᵥ z) : InC g z := by
  classical
  suffices S : ∀ N : ℕ, ∀ z : EV n, (∀ p, 0 ≤ L p ⬝ᵥ z) → (Finset.univ.filter fun p => L p ⬝ᵥ z ≠ 0).card ≤ N → InC g z from S _ z hz le_rfl
  intro N
  induction N with
  | zero =>
    intro z _ hN
    have : z = 0 := pt z fun p => by
      by_contra q
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 hN)
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ p, q⟩) (this ▸ Finset.notMem_empty p)
    exact ⟨0, fun _ => le_rfl, by rw [this]; simp⟩
  | succ N ih =>
    intro z hz hN
    by_cases z0 : z = 0
    · exact ⟨0, fun _ => le_rfl, by rw [z0]; simp⟩
    obtain ⟨k, h1, h2⟩ := H z z0 hz
    have gp : ∀ p, 0 < L p ⬝ᵥ g k → 0 < L p ⬝ᵥ z := fun p q => lt_of_le_of_ne (hz p) fun r => q.ne' (h1 p r.symm)
    obtain ⟨s, s0, h3, p, h4, h5⟩ := step hz gp h2
    have e : ∀ p, L p ⬝ᵥ (z - s • g k) = L p ⬝ᵥ z - s * (L p ⬝ᵥ g k) := fun p => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    obtain ⟨b, b0, hb⟩ := ih (z - s • g k) (fun p => by rw [e]; exact h3 p) (by
      refine Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card ⟨fun q hq => ?_, fun r => ?_⟩) hN)
      · have hq := (Finset.mem_filter.1 hq).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun r => hq ?_⟩
        rw [e, r, h1 q r, mul_zero, sub_zero]
      · have := (Finset.mem_filter.1 (r (Finset.mem_filter.2 ⟨Finset.mem_univ p, (gp p h4).ne'⟩))).2
        exact this (by rw [e]; exact h5))
    refine ⟨b + Pi.single k s, fun i => add_nonneg (b0 i) (by rw [Pi.single_apply]; split_ifs; exacts [s0.le, le_rfl]), ?_⟩
    have : ∑ i, (b + Pi.single k s : K → ℝ) i • g i = ∑ i, b i • g i + s • g k := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k (fun i _ q => by rw [Pi.single_eq_of_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ k) q), Pi.single_eq_same]
    rw [this, ← hb, sub_add_cancel]

end

/-! ### representatives of the maximal sets of a table -/
/-- the row a has a maximal set of zeros -/
def Mx {W Φ : Type} (R : W → Φ → Prop) (w : W) : Prop := ∀ w', (∀ f, R w f → R w' f) → ∀ f, R w' f → R w f

theorem mx_above {W Φ : Type} [Finite W] (R : W → Φ → Prop) (w : W) : ∃ w', Mx R w' ∧ ∀ f, R w f → R w' f := by
  classical
  have := Fintype.ofFinite W
  let X : Set (Set Φ) := {s | ∃ w', s = {f | R w' f} ∧ {f | R w f} ⊆ s}
  have fX : X.Finite := (Set.finite_range fun w' => {f | R w' f}).subset fun s ⟨w', h, _⟩ => ⟨w', h.symm⟩
  obtain ⟨s, hs⟩ := fX.exists_maximal ⟨_, w, rfl, subset_rfl⟩
  obtain ⟨w', rfl, h⟩ := hs.1
  exact ⟨w', fun w'' k => hs.2 ⟨w'', rfl, fun f q => k f (h q)⟩ k, h⟩

/-- one row for each maximal set -/
theorem reps {W Φ : Type} [Fintype W] (R : W → Φ → Prop) : ∃ A : Finset W, (∀ w ∈ A, Mx R w) ∧ (∀ w, Mx R w → ∃ w' ∈ A, ∀ f, R w' f ↔ R w f) ∧ ∀ w ∈ A, ∀ w' ∈ A, (∀ f, R w f ↔ R w' f) → w = w' := by
  classical
  let r : Setoid W := ⟨fun w w' => ∀ f, R w f ↔ R w' f, fun _ _ => Iff.rfl, fun h f => (h f).symm, fun h h' f => (h f).trans (h' f)⟩
  let o : W → W := fun w => (Quotient.mk r w).out
  have ho : ∀ w f, R (o w) f ↔ R w f := fun w => Quotient.exact (Quotient.out_eq (Quotient.mk r w))
  have oo : ∀ w w', (∀ f, R w f ↔ R w' f) → o w = o w' := fun w w' h => by
    show (Quotient.mk r w).out = (Quotient.mk r w').out
    rw [Quotient.sound (s := r) (a := w) (b := w') h]
  have mo : ∀ w, Mx R w → Mx R (o w) := fun w h w' k f hf => (ho w f).2 (h w' (fun f q => k f ((ho w f).2 q)) f hf)
  refine ⟨Finset.univ.filter fun w => Mx R w ∧ o w = w, fun w h => (Finset.mem_filter.1 h).2.1, fun w h => ⟨o w, Finset.mem_filter.2 ⟨Finset.mem_univ _, mo w h, oo _ _ (ho w)⟩, ho w⟩, fun w h w' h' k => ?_⟩
  rw [← (Finset.mem_filter.1 h).2.2, ← (Finset.mem_filter.1 h').2.2]; exact oo _ _ k

section

variable {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {m : Φ → EV n} {Z : Φ → W → Prop}
  (nn : ∀ f w, 0 ≤ m f ⬝ᵥ x w) (tb : ∀ f w, m f ⬝ᵥ x w = 0 ↔ Z f w) (pos : ∃ l : EV n, ∀ w, 0 < l ⬝ᵥ x w) (sp : Submodule.span ℝ (Set.range x) = ⊤) (nz : ∀ f, ∃ w, ¬ Z f w) (co : ∀ z, (∀ f, 0 ≤ m f ⬝ᵥ z) → InC x z)

include sp in
theorem sp0 (u : EV n) (h : ∀ w, x w ⬝ᵥ u = 0) : u = 0 := by
  have : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker (vd u) := Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; show u ⬝ᵥ x w = 0; rw [dotProduct_comm]; exact h w)
  refine dotProduct_eq _ _ fun z => ?_
  rw [zero_dotProduct]
  exact this (sp ▸ Submodule.mem_top : z ∈ Submodule.span ℝ (Set.range x))

include pos co in
theorem pt0 (z : EV n) (h : ∀ f, m f ⬝ᵥ z = 0) : z = 0 := by
  obtain ⟨l, hl⟩ := pos
  obtain ⟨b, b0, hb⟩ := co z fun f => (h f).ge
  obtain ⟨b', b0', hb'⟩ := co (-z) fun f => by rw [dotProduct_neg, h f, neg_zero]
  have e : ∀ b : W → ℝ, l ⬝ᵥ ∑ w, b w • x w = ∑ w, b w * (l ⬝ᵥ x w) := fun b => by rw [dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]
  have p1 : ∀ b : W → ℝ, (∀ w, 0 ≤ b w) → ∀ w ∈ Finset.univ, 0 ≤ b w * (l ⬝ᵥ x w) := fun b b0 w _ => mul_nonneg (b0 w) (hl w).le
  have h1 : l ⬝ᵥ z = ∑ w, b w * (l ⬝ᵥ x w) := (congrArg (l ⬝ᵥ ·) hb).trans (e b)
  have h2 : -(l ⬝ᵥ z) = ∑ w, b' w * (l ⬝ᵥ x w) := by rw [← dotProduct_neg]; exact (congrArg (l ⬝ᵥ ·) hb').trans (e b')
  have h3 : ∑ w, b w * (l ⬝ᵥ x w) = 0 := le_antisymm (by have := Finset.sum_nonneg (p1 b' b0'); linarith) (Finset.sum_nonneg (p1 b b0))
  rw [hb]
  exact Finset.sum_eq_zero fun w _ => by rw [(mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (p1 b b0)).1 h3 w (Finset.mem_univ w))).resolve_right (hl w).ne', zero_smul]

include nn tb co in
/-- a vector with the zeros of z -/
theorem up1 {z : EV n} (z0 : z ≠ 0) (hz : ∀ f, 0 ≤ m f ⬝ᵥ z) : ∃ w, Mx (fun w f => Z f w) w ∧ ∀ f, m f ⬝ᵥ z = 0 → Z f w := by
  obtain ⟨b, b0, hb⟩ := co z hz
  obtain ⟨w, hw⟩ : ∃ w, b w ≠ 0 := by
    by_contra q; push Not at q; exact z0 (by rw [hb]; exact Finset.sum_eq_zero fun w _ => by rw [q w, zero_smul])
  obtain ⟨w', h1, h2⟩ := mx_above (fun w f => Z f w) w
  refine ⟨w', h1, fun f hf => h2 f ((tb f w).1 ?_)⟩
  rw [hb, dotProduct_sum] at hf
  have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (b0 w) (nn f w)).1 hf w (Finset.mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hw

include nn tb sp co in
/-- a form with the zeros of u -/
theorem up2 {u : EV n} (u0 : u ≠ 0) (hu : ∀ w, 0 ≤ x w ⬝ᵥ u) : ∃ f, Mx Z f ∧ ∀ w, x w ⬝ᵥ u = 0 → Z f w := by
  classical
  suffices h : ∃ f, ∀ w, x w ⬝ᵥ u = 0 → Z f w by
    obtain ⟨f, hf⟩ := h; obtain ⟨f', h1, h2⟩ := mx_above Z f; exact ⟨f', h1, fun w q => h2 w (hf w q)⟩
  by_contra k; push Not at k
  obtain ⟨v, hv⟩ : ∃ w, x w ⬝ᵥ u ≠ 0 := by by_contra q; push Not at q; exact u0 (sp0 sp u q)
  let q : EV n := ∑ w, (if x w ⬝ᵥ u = 0 then (1 : ℝ) else 0) • x w
  have qv : ∀ Q : EV n, Q ⬝ᵥ q = ∑ w, if x w ⬝ᵥ u = 0 then Q ⬝ᵥ x w else 0 := fun Q => by
    show Q ⬝ᵥ ∑ w, _ = _
    rw [dotProduct_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [dotProduct_smul, smul_eq_mul]; split_ifs <;> simp
  have q1 : ∀ f, 0 < m f ⬝ᵥ q := fun f => by
    obtain ⟨w, h1, h2⟩ := k f
    rw [qv]
    exact Finset.sum_pos' (fun w _ => by split_ifs; exacts [nn f w, le_rfl]) ⟨w, Finset.mem_univ w, by rw [ite_eq_left h1]; exact lt_of_le_of_ne (nn f w) fun r => h2 ((tb f w).1 r.symm)⟩
  have q2 : u ⬝ᵥ q = 0 := by rw [qv]; exact Finset.sum_eq_zero fun w _ => by split_ifs with r; exacts [by rw [dotProduct_comm]; exact r, rfl]
  -- q - e x_v is in the cone
  obtain ⟨e, e0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ f, 0 ≤ m f ⬝ᵥ q - e * (m f ⬝ᵥ x v) := by
    by_cases r : ∃ f, 0 < m f ⬝ᵥ x v
    · obtain ⟨s, s0, h, -⟩ := step (fun f => (q1 f).le) (fun f _ => q1 f) r; exact ⟨s, s0, h⟩
    · push Not at r; exact ⟨1, one_pos, fun f => by have := r f; have := q1 f; linarith⟩
  obtain ⟨b, b0, hb⟩ := co (q - e • x v) fun f => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; exact he f
  have h1 : u ⬝ᵥ (q - e • x v) = -(e * (x v ⬝ᵥ u)) := by rw [dotProduct_sub, q2, dotProduct_smul, smul_eq_mul, dotProduct_comm u]; ring
  have h2 : 0 ≤ u ⬝ᵥ (q - e • x v) := by
    rw [hb, dotProduct_sum]
    exact Finset.sum_nonneg fun w _ => by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]; exact mul_nonneg (b0 w) (hu w)
  have := mul_pos e0 (lt_of_le_of_ne (hu v) (Ne.symm hv))
  linarith

include nn tb pos co in
theorem kv0 {w : W} (M : Mx (fun w f => Z f w) w) {u : EV n} (hu : ∀ f, Z f w → m f ⬝ᵥ u = 0) : ∃ c : ℝ, u = c • x w := by
  by_contra k
  obtain ⟨z, z0, h1, h2, f, h3, h4⟩ := ray (pt0 pos co) (fun f => nn f w) (fun f q => hu f ((tb f w).1 q)) k
  obtain ⟨w', -, h5⟩ := up1 nn tb co z0 h1
  exact h4 ((tb f w).2 (M w' (fun f q => h5 f (h2 f ((tb f w).2 q))) f (h5 f h3)))

include nn tb sp co in
theorem kf0 {f : Φ} (M : Mx Z f) {u : EV n} (hu : ∀ w, Z f w → x w ⬝ᵥ u = 0) : ∃ c : ℝ, u = c • m f := by
  have tb' : ∀ w, x w ⬝ᵥ m f = 0 ↔ Z f w := fun w => by rw [dotProduct_comm]; exact tb f w
  by_contra k
  obtain ⟨z, z0, h1, h2, w, h3, h4⟩ := ray (sp0 sp) (fun w => by rw [dotProduct_comm]; exact nn f w) (fun w q => hu w ((tb' w).1 q)) k
  obtain ⟨f', -, h5⟩ := up2 nn tb sp co z0 h1
  exact h4 ((tb' w).2 (M f' (fun w q => h5 w (h2 w ((tb' w).2 q))) w (h5 w h3)))

include nn tb pos sp nz co in
theorem cone_pol {A : Finset W} {B : Finset Φ} (A1 : ∀ w ∈ A, Mx (fun w f => Z f w) w) (A2 : ∀ w, Mx (fun w f => Z f w) w → ∃ w' ∈ A, ∀ f, Z f w' ↔ Z f w) (A3 : ∀ w ∈ A, ∀ w' ∈ A, (∀ f, Z f w ↔ Z f w') → w = w')
    (B1 : ∀ f ∈ B, Mx Z f) (B2 : ∀ f, Mx Z f → ∃ f' ∈ B, ∀ w, Z f' w ↔ Z f w) (B3 : ∀ f ∈ B, ∀ f' ∈ B, (∀ w, Z f w ↔ Z f' w) → f = f') : Pol (fun w : A => x w.1) fun f : B => m f.1 := by
  have pt := pt0 pos co
  have x0 : ∀ w, x w ≠ 0 := fun w q => by obtain ⟨l, hl⟩ := pos; have := hl w; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
  have m0 : ∀ f, m f ≠ 0 := fun f q => by obtain ⟨w, hw⟩ := nz f; exact hw ((tb f w).1 (by rw [q, zero_dotProduct]))
  -- the vectors of A generate
  have gA : ∀ z, (∀ f, 0 ≤ m f ⬝ᵥ z) → InC (fun w : A => x w.1) z := gen pt (fun w f => nn f w.1) fun z z0 hz => by
    obtain ⟨w, h1, h2⟩ := up1 nn tb co z0 hz
    obtain ⟨w', h3, h4⟩ := A2 w h1
    refine ⟨⟨w', h3⟩, fun f q => (tb f w').2 ((h4 f).2 (h2 f q)), ?_⟩
    by_contra k; push Not at k
    exact x0 w' (pt _ fun f => le_antisymm (k f) (nn f w'))
  -- the forms of B generate the forms m
  have gB : ∀ u, (∀ w, 0 ≤ x w ⬝ᵥ u) → InC (fun f : B => m f.1) u := gen (sp0 sp) (fun f w => by rw [dotProduct_comm]; exact nn f.1 w) fun u u0 hu => by
    obtain ⟨f, h1, h2⟩ := up2 nn tb sp co u0 hu
    obtain ⟨f', h3, h4⟩ := B2 f h1
    refine ⟨⟨f', h3⟩, fun w q => by rw [dotProduct_comm]; exact (tb f' w).2 ((h4 w).2 (h2 w q)), ?_⟩
    obtain ⟨w, hw⟩ := nz f'
    exact ⟨w, by rw [dotProduct_comm]; exact lt_of_le_of_ne (nn f' w) fun r => hw ((tb f' w).1 r.symm)⟩
  -- so the zeros can be seen in B and in A
  have zB : ∀ (w : W) (u : EV n), (∀ f : B, m f.1 ⬝ᵥ x w = 0 → m f.1 ⬝ᵥ u = 0) → ∀ f, Z f w → m f ⬝ᵥ u = 0 := fun w u h f hf => by
    obtain ⟨b, b0, hb⟩ := gB (m f) fun w => by rw [dotProduct_comm]; exact nn f w
    have s := (tb f w).2 hf
    rw [hb, sum_dotProduct] at s
    have s := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => by rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (b0 f) (nn _ w)).1 s
    rw [hb, sum_dotProduct]
    refine Finset.sum_eq_zero fun g hg => ?_
    have := s g hg
    rw [smul_dotProduct, smul_eq_mul] at this ⊢
    rcases mul_eq_zero.1 this with q | q
    · rw [q, zero_mul]
    · rw [h g q, mul_zero]
  have zA : ∀ (f : Φ) (u : EV n), (∀ w : A, m f ⬝ᵥ x w.1 = 0 → u ⬝ᵥ x w.1 = 0) → ∀ w, Z f w → u ⬝ᵥ x w = 0 := fun f u h w hw => by
    obtain ⟨b, b0, hb⟩ := gA (x w) fun f => nn f w
    have s := (tb f w).2 hw
    rw [hb, dotProduct_sum] at s
    have s := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (b0 w) (nn f _)).1 s
    rw [hb, dotProduct_sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    have := s g hg
    rw [dotProduct_smul, smul_eq_mul] at this ⊢
    rcases mul_eq_zero.1 this with q | q
    · rw [q, zero_mul]
    · rw [h g q, mul_zero]
  refine ⟨fun f w => nn _ _, ?_, fun f => ?_, fun w u h => ?_, fun f u h => ?_, fun w w' c h => ?_, fun f f' c h => ?_, fun z hz => ?_⟩
  · obtain ⟨l, hl⟩ := pos; exact ⟨l, fun w => hl _⟩
  · by_contra k; push Not at k
    obtain ⟨w, hw⟩ := nz f.1
    exact hw ((tb _ _).1 (by
      obtain ⟨b, b0, hb⟩ := gA (x w) fun f => nn f w
      rw [hb, dotProduct_sum]
      exact Finset.sum_eq_zero fun v _ => by rw [dotProduct_smul, le_antisymm (k v) (nn _ _), smul_zero]))
  · exact kv0 nn tb pos co (A1 _ w.2) (zB w.1 u h)
  · exact kf0 nn tb sp co (B1 _ f.2) fun w q => by rw [dotProduct_comm]; exact zA f.1 u h w q
  · have h : x w'.1 = c • x w.1 := h
    have c0 : c ≠ 0 := fun q => x0 w'.1 (by rw [h, q, zero_smul])
    exact Subtype.ext (A3 _ w'.2 _ w.2 fun f => by rw [← tb, ← tb, h, dotProduct_smul, smul_eq_mul, mul_eq_zero]; exact ⟨fun q => q.resolve_left c0, .inr⟩)
  · have h : m f'.1 = c • m f.1 := h
    have c0 : c ≠ 0 := fun q => m0 f'.1 (by rw [h, q, zero_smul])
    exact Subtype.ext (B3 _ f'.2 _ f.2 fun w => by rw [← tb, ← tb, h, smul_dotProduct, smul_eq_mul, mul_eq_zero]; exact ⟨fun q => q.resolve_left c0, .inr⟩)
  · refine gA z fun f => ?_
    obtain ⟨b, b0, hb⟩ := gB (m f) fun w => by rw [dotProduct_comm]; exact nn f w
    rw [hb, sum_dotProduct]
    exact Finset.sum_nonneg fun g _ => by rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (b0 g) (hz g)

end

/-- two forms that are 0 on one space of dimension 4 in R^5 -/
theorem two_on {T : Submodule ℝ (EV 5)} (h4 : 4 ≤ finrank ℝ T) {g g' : EV 5} (g0 : g ≠ 0) (h : ∀ z ∈ T, g ⬝ᵥ z = 0) (h' : ∀ z ∈ T, g' ⬝ᵥ z = 0) : ∃ c : ℝ, g' = c • g := by
  have gg : g ⬝ᵥ g ≠ 0 := fun q => g0 (dotProduct_self_eq_zero.1 q)
  have le : T ≤ LinearMap.ker (vd g) := fun z hz => h z hz
  have lt : finrank ℝ (LinearMap.ker (vd g)) < 5 := by
    have := Submodule.finrank_lt (s := LinearMap.ker (vd g)) fun q => gg (show vd g g = 0 from LinearMap.mem_ker.1 (q ▸ Submodule.mem_top))
    rwa [finrank_fin_fun] at this
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  refine ⟨(g' ⬝ᵥ g) / (g ⬝ᵥ g), dotProduct_eq _ _ fun z => ?_⟩
  have k : z - ((g ⬝ᵥ z) / (g ⬝ᵥ g)) • g ∈ T := by
    rw [eq]; show g ⬝ᵥ _ = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ gg, sub_self]
  have := h' _ k
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  rw [smul_dotProduct, smul_eq_mul]; linear_combination this

theorem tabFam : TabFam := by
  intro S _ F W Φ _ _ x m Z xr lr nn tb pos sp nz co
  obtain ⟨A, A1, A2, A3⟩ := reps fun w f => Z f w
  obtain ⟨B, B1, B2, B3⟩ := reps Z
  obtain ⟨y0⟩ := ‹Nonempty S›
  refine ⟨A, B, ⟨fun y => cone_pol (nn y) (tb y) (pos y) (sp y) nz (co y) A1 A2 A3 B1 B2 B3, fun y f w => tb y _ _, fun w => xr _, fun f => lr _⟩, fun w M => ?_, fun f h => ?_⟩
  · obtain ⟨w', h1, h2⟩ := A2 w M
    refine ⟨w', h1, h2, fun y => ?_⟩
    obtain ⟨t, ht⟩ := kv0 (nn y) (tb y) (pos y) (co y) M (u := x y w') fun f q => (tb y f w').2 ((h2 f).2 q)
    obtain ⟨l, hl⟩ := pos y
    refine ⟨t, ?_, ht⟩
    have := hl w'
    rw [ht, dotProduct_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_left this (hl w).le
  · refine B2 f fun f' k w hw => ?_
    have on : ∀ g, (∀ w, Z f w → Z g w) → ∀ z ∈ Submodule.span ℝ (x y0 '' {w | Z f w}), m y0 g ⬝ᵥ z = 0 := fun g hg z hz =>
      (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact (tb y0 g w).2 (hg w hw)) : _ ≤ LinearMap.ker (vd (m y0 g))) hz
    have ne : ∀ g, m y0 g ≠ 0 := fun g q => by obtain ⟨w, hw⟩ := nz g; exact hw ((tb y0 g w).1 (by rw [q, zero_dotProduct]))
    obtain ⟨c, hc⟩ := two_on (h y0) (ne f') (on f' k) (on f fun _ q => q)
    exact (tb y0 f w).1 (by rw [hc, smul_dotProduct, (tb y0 f' w).2 hw, smul_zero])

end PT4.Jq
