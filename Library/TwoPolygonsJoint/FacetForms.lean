/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueTheorem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

B is `Clo` when it is the intersection of the facets round it.

Facts on polytopes given by vertices and facet forms.
In the doc comments.
The Lean proof of the half "only if" is another one from step 3 on, without loops and without the spin cover: complete flags of faces give frames of R^5; two adjacent flags differ by a matrix with one new column whose diagonal entry is negative, so the change is null-homotopic; the end frames are moved to the frames of the text; SO(3) is a retract of GL_4 (columns read as quaternions, then Gram-Schmidt).

Notes on the statements. No cited theorem.

=== STATEMENTS
* clo_of_form, not_sub : Facts on polytopes given by vertices and facet forms.
* clo_one : a vertex is closed.
* ind3 : Three vertices are independent.
* span_clo : a vector that is 0 at all facets round a closed B is in the span of B.
* step_in : a step from the sum of B in a direction that is not negative at the facets round B stays in the polytope
* step_clo : As `step_in`, for a direction that is 0 at the facets round B: the new vector is made of the closed set of B
-/

/-! # Two polygons joint: facet forms

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

/-- B is the intersection of the facets round it -/
def Clo {V Φ : Type} (Z : Φ → V → Prop) (B : Set V) : Prop := ∀ v, (∀ F, (∀ w ∈ B, Z F w) → Z F v) → v ∈ B

/-- the sum of the facet forms round B -/
noncomputable def al {V Φ : Type} [Fintype Φ] (l : Φ → EV 5) (Z : Φ → V → Prop) (B : Set V) : EV 5 := by classical exact ∑ F, if ∀ w ∈ B, Z F w then l F else 0

section

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5}

theorem lt_of_ne' (P : Pol x l) {F : Φ} {v : V} (h : l F ⬝ᵥ x v ≠ 0) : 0 < l F ⬝ᵥ x v := lt_of_le_of_ne (P.nn F v) h.symm

theorem clo_one (P : Pol x l) (v : V) : Clo (fun F v => l F ⬝ᵥ x v = 0) {v} := fun w h => by
  obtain ⟨c, hc⟩ := P.kv v (x w) fun F hF => h F (by rintro _ rfl; exact hF)
  exact P.iv v w c hc

theorem al_dot (l : Φ → EV 5) (Z : Φ → V → Prop) (B : Set V) (z : EV 5) [∀ F, Decidable (∀ w ∈ B, Z F w)] : al l Z B ⬝ᵥ z = ∑ F, if ∀ w ∈ B, Z F w then l F ⬝ᵥ z else 0 := by
  unfold al; rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs <;> simp

theorem al_nn (P : Pol x l) (B : Set V) (v : V) : 0 ≤ al l (fun F v => l F ⬝ᵥ x v = 0) B ⬝ᵥ x v := by
  classical
  rw [al_dot]; exact Finset.sum_nonneg fun F _ => by split_ifs; exacts [P.nn F v, le_rfl]

theorem al_mem (P : Pol x l) {B : Set V} {v : V} (h : v ∈ B) : al l (fun F v => l F ⬝ᵥ x v = 0) B ⬝ᵥ x v = 0 := by
  classical
  rw [al_dot]; exact Finset.sum_eq_zero fun F _ => by split_ifs with q; exacts [q v h, rfl]

theorem al_pos (P : Pol x l) {B : Set V} (hB : Clo (fun F v => l F ⬝ᵥ x v = 0) B) {v : V} (h : v ∉ B) : 0 < al l (fun F v => l F ⬝ᵥ x v = 0) B ⬝ᵥ x v := by
  classical
  have : ∃ F, (∀ w ∈ B, l F ⬝ᵥ x w = 0) ∧ l F ⬝ᵥ x v ≠ 0 := by
    by_contra k; push Not at k; exact h (hB v k)
  obtain ⟨F, h1, h2⟩ := this
  rw [al_dot]
  exact Finset.sum_pos' (fun F _ => by split_ifs; exacts [P.nn F v, le_rfl]) ⟨F, Finset.mem_univ _, by rw [ite_eq_left h1]; exact lt_of_ne' P h2⟩

/-- three vertices are independent: at each of them the form of this vertex is 0, and positive at the other two; so the three coefficients have pairwise opposite signs -/
theorem ind3 (P : Pol x l) {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) {r s t : ℝ} (h : r • x a + s • x b + t • x c = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
  have val : ∀ v, r * (al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ x a) + s * (al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ x b) + t * (al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ x c) = 0 := fun v => by
    have := congrArg (al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ ·) h
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using this
  have pos : ∀ v w, w ≠ v → 0 < al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ x w := fun v w q => al_pos P (clo_one P v) q
  have z : ∀ v, al l (fun F v => l F ⬝ᵥ x v = 0) {v} ⬝ᵥ x v = 0 := fun v => al_mem P rfl
  have ea := val a; have eb := val b; have ec := val c
  rw [z] at ea eb ec
  have a1 := pos a b h1.symm; have a2 := pos a c h2.symm; have b1 := pos b a h1; have b2 := pos b c h3.symm; have c1 := pos c a h2; have c2 := pos c b h3
  have opp : ∀ {u v p q : ℝ}, 0 < p → 0 < q → u * p + v * q = 0 → (0 < u → v < 0) ∧ (u < 0 → 0 < v) ∧ (u = 0 → v = 0) := fun {u v p q} hp hq e => by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · by_contra n; push Not at n; have := mul_pos k hp; have := mul_nonneg n hq.le; linarith
    · by_contra n; push Not at n; have := mul_neg_of_neg_of_pos k hp; have := mul_nonneg (neg_nonneg.2 n) hq.le; linarith
    · rw [k, zero_mul, zero_add] at e; exact (mul_eq_zero.1 e).resolve_right hq.ne'
  have st := opp a1 a2 (by linarith : s * _ + t * _ = 0)
  have rt := opp b1 b2 (by linarith : r * _ + t * _ = 0)
  have rs := opp c1 c2 (by linarith : r * _ + s * _ = 0)
  rcases lt_trichotomy r 0 with k | k | k
  · have q1 := rs.2.1 k; have q2 := rt.2.1 k; have q3 := st.1 q1; linarith
  · exact ⟨k, rs.2.2 k, rt.2.2 k⟩
  · have q1 := rs.1 k; have q2 := rt.1 k; have q3 := st.2.1 q1; linarith

/-- a step from the sum of B in a direction that is not negative at the facets round B stays in the polytope -/
theorem step_in (P : Pol x l) (B : Set V) {z : EV 5} (hz : ∀ F, (∀ w ∈ B, l F ⬝ᵥ x w = 0) → 0 ≤ l F ⬝ᵥ z) : ∃ (b : V → ℝ) (ε : ℝ) (c : V → ℝ), (∀ v, v ∉ B → b v = 0) ∧ 0 < ε ∧ (∀ v, 0 ≤ c v) ∧ ∑ v, b v • x v + ε • z = ∑ v, c v • x v := by
  classical
  let b : V → ℝ := fun v => if v ∈ B then 1 else 0
  set x0 := ∑ v, b v • x v with hx0
  have v0 : ∀ F, l F ⬝ᵥ x0 = ∑ v, b v * (l F ⬝ᵥ x v) := fun F => by rw [hx0, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]
  have b0 : ∀ v, 0 ≤ b v := fun v => by simp only [b]; split_ifs <;> norm_num
  have nn : ∀ F, 0 ≤ l F ⬝ᵥ x0 := fun F => by rw [v0]; exact Finset.sum_nonneg fun v _ => mul_nonneg (b0 v) (P.nn F v)
  have ps : ∀ F, ¬ (∀ w ∈ B, l F ⬝ᵥ x w = 0) → 0 < l F ⬝ᵥ x0 := fun F h => by
    push Not at h; obtain ⟨w, h1, h2⟩ := h
    rw [v0]; exact Finset.sum_pos' (fun v _ => mul_nonneg (b0 v) (P.nn F v)) ⟨w, Finset.mem_univ _, by simp only [b, ite_eq_left h1, one_mul]; exact lt_of_ne' P h2⟩
  have ev : ∀ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ l F ⬝ᵥ (x0 + ε • z) := fun F => by
    have val : ∀ ε, l F ⬝ᵥ (x0 + ε • z) = l F ⬝ᵥ x0 + ε * (l F ⬝ᵥ z) := fun ε => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [val]
    by_cases q : ∀ w ∈ B, l F ⬝ᵥ x w = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε; exact add_nonneg (nn F) (mul_nonneg (le_of_lt hε) (hz F q))
    · have c : Tendsto (fun ε : ℝ => l F ⬝ᵥ x0 + ε * (l F ⬝ᵥ z)) (𝓝 0) (𝓝 (l F ⬝ᵥ x0 + 0 * (l F ⬝ᵥ z))) := (by fun_prop : Continuous fun ε : ℝ => l F ⬝ᵥ x0 + ε * (l F ⬝ᵥ z)).tendsto 0
      rw [zero_mul, add_zero] at c
      exact ((c.eventually (lt_mem_nhds (ps F q))).filter_mono nhdsWithin_le_nhds).mono fun ε h => h.le
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 ev).and self_mem_nhdsWithin).exists
  obtain ⟨c, c0, hc⟩ := P.comp _ h1
  exact ⟨b, ε, c, fun v hv => by simp only [b, ite_eq_right hv], h2, c0, hc⟩

theorem sum_zero (P : Pol x l) {c : V → ℝ} (c0 : ∀ v, 0 ≤ c v) {F : Φ} (h : l F ⬝ᵥ ∑ v, c v • x v = 0) {v : V} (hv : c v ≠ 0) : l F ⬝ᵥ x v = 0 := by
  rw [dotProduct_sum] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 v) (P.nn F v)).1 h v (Finset.mem_univ _)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left hv

/-- as `step_in`, for a direction that is 0 at the facets round B: the new vector is made of the closed set of B -/
theorem step_clo (P : Pol x l) (B : Set V) {z : EV 5} (hz : ∀ F, (∀ w ∈ B, l F ⬝ᵥ x w = 0) → l F ⬝ᵥ z = 0) : ∃ (b : V → ℝ) (ε : ℝ) (c : V → ℝ), (∀ v, v ∉ B → b v = 0) ∧ 0 < ε ∧ (∀ v, 0 ≤ c v) ∧ ∑ v, b v • x v + ε • z = ∑ v, c v • x v ∧
    ∀ v, c v ≠ 0 → ∀ F, (∀ w ∈ B, l F ⬝ᵥ x w = 0) → l F ⬝ᵥ x v = 0 := by
  obtain ⟨b, ε, c, h1, h2, h3, h4⟩ := step_in P B fun F hF => (hz F hF).ge
  refine ⟨b, ε, c, h1, h2, h3, h4, fun v hv F hF => sum_zero P h3 ?_ hv⟩
  rw [← h4, dotProduct_add, dotProduct_smul, hz F hF, smul_zero, add_zero, dotProduct_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases q : w ∈ B
  · rw [hF w q, mul_zero]
  · rw [h1 w q, zero_mul]

theorem span_clo (P : Pol x l) {B : Set V} (hB : Clo (fun F v => l F ⬝ᵥ x v = 0) B) {z : EV 5} (hz : ∀ F, (∀ w ∈ B, l F ⬝ᵥ x w = 0) → l F ⬝ᵥ z = 0) : z ∈ Submodule.span ℝ (x '' B) := by
  obtain ⟨b, ε, c, h1, h2, h3, h4, h5⟩ := step_clo P B hz
  have m : ∀ a : V → ℝ, (∀ v, a v ≠ 0 → v ∈ B) → ∑ v, a v • x v ∈ Submodule.span ℝ (x '' B) := fun a ha => Submodule.sum_mem _ fun v _ => by
    by_cases q : a v = 0
    · rw [q, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, ha v q, rfl⟩)
  have e : z = ε⁻¹ • (∑ v, c v • x v - ∑ v, b v • x v) := by rw [← h4, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (m c fun v hv => hB v (h5 v hv)) (m b fun v hv => by by_contra q; exact hv (h1 v q)))

/-- a part B of a facet F with a linear form that is 0 on B and positive on the rest of F: take x_B - eps x_v -/
theorem clo_of_form (P : Pol x l) {B : Set V} {F : Φ} (hF : ∀ w ∈ B, l F ⬝ᵥ x w = 0) (φ : EV 5) (h0 : ∀ w ∈ B, φ ⬝ᵥ x w = 0) (h1 : ∀ w, l F ⬝ᵥ x w = 0 → w ∉ B → 0 < φ ⬝ᵥ x w) : Clo (fun F v => l F ⬝ᵥ x v = 0) B := fun v hv => by
  by_contra q
  obtain ⟨b, ε, c, k1, k2, k3, k4, k5⟩ := step_clo P B (z := -x v) fun F hF => by rw [dotProduct_neg, hv F hF, neg_zero]
  have pv := h1 v (hv F hF) q
  have e := congrArg (φ ⬝ᵥ ·) k4
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_sum, smul_eq_mul] at e
  have e1 : ∑ v, b v * (φ ⬝ᵥ x v) = 0 := Finset.sum_eq_zero fun w _ => by
    by_cases qw : w ∈ B
    · rw [h0 w qw, mul_zero]
    · rw [k1 w qw, zero_mul]
  have e2 : 0 ≤ ∑ v, c v * (φ ⬝ᵥ x v) := Finset.sum_nonneg fun w _ => by
    by_cases qc : c w = 0
    · rw [qc, zero_mul]
    · by_cases qw : w ∈ B
      · rw [h0 w qw, mul_zero]
      · exact mul_nonneg (k3 w) (h1 w (k5 w qc F hF) qw).le
  have := mul_pos k2 pv
  rw [e1] at e; linarith

/-- two facets do not contain each other -/
theorem not_sub (P : Pol x l) {F F' : Φ} (h : F ≠ F') : ∃ w, l F ⬝ᵥ x w = 0 ∧ 0 < l F' ⬝ᵥ x w := by
  by_contra k; push Not at k
  obtain ⟨c, hc⟩ := P.kf F (l F') fun w hw => le_antisymm (k w hw) (P.nn _ _)
  exact h (P.jf F F' c hc).symm

end

end PT4.Jc
