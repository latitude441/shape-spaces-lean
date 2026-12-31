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
Lipschitz lemmas for lemma 7.2.
lip_seg: cut the segment into M equal parts. lip_cover: the function is continuous; the set of t in [0, 1] with |h(t) - h(0)| <= c t is closed, contains 0, and is not stopped at t < 1: one of the closed sets contains points of the segment with parameters t' > t, t' -> t, so it contains the point t. bij_pert: injective by the two bounds; x = F^-1(p - g x) has a fixed point (contraction with the factor c/n). d_unif: true near each point by continuity of the derivative; then compactness.

Notes on the statements. `d_unif` uses the field `df` of `Iso` as it is.

=== STATEMENTS
* lip_seg : a function on a convex set that is c-Lipschitz on all pairs with distance < e is c-Lipschitz.
* lip_cover : a function that is c-Lipschitz on each of finitely many closed sets that cover is c-Lipschitz (the sets need not be convex).
* bij_pert : F bijective with n|x - x'| <= |F x - F x'| and g c-Lipschitz, c < n: F + g is bijective.
* d_unif : For the maps of `Iso` the derivative at q is e-near the derivative at p, uniformly for (y, p) in a compact set away from 0 and |q - p| < d.
-/

/-! # Facets joint compact: push lipschitz

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lip_seg {X : Set E} (cv : Convex ℝ X) {f : E → F} {c e : ℝ} (e0 : 0 < e) (h : ∀ x ∈ X, ∀ x' ∈ X, ‖x' - x‖ < e → ‖f x' - f x‖ ≤ c * ‖x' - x‖) {x x' : E} (hx : x ∈ X) (hx' : x' ∈ X) : ‖f x' - f x‖ ≤ c * ‖x' - x‖ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (‖x' - x‖ / e)
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (div_nonneg (norm_nonneg _) e0.le) hM
  let γ : ℕ → E := fun k => x + ((k : ℝ) / M) • (x' - x)
  have g0 : γ 0 = x := by simp [γ]
  have g1 : γ M = x' := by simp only [γ]; rw [div_self M0.ne', one_smul]; abel
  have gX : ∀ k ≤ M, γ k ∈ X := fun k hk => cv.add_smul_sub_mem hx hx' ⟨by positivity, (div_le_one M0).2 (Nat.cast_le.2 hk)⟩
  have gd : ∀ k, γ (k + 1) - γ k = (1 / M : ℝ) • (x' - x) := fun k => by simp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
  have gn : ∀ k, ‖γ (k + 1) - γ k‖ = ‖x' - x‖ / M := fun k => by rw [gd, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  calc ‖f x' - f x‖ = ‖∑ k ∈ Finset.range M, (f (γ (k + 1)) - f (γ k))‖ := by rw [Finset.sum_range_sub fun k => f (γ k), g0, g1]
    _ ≤ ∑ k ∈ Finset.range M, c * (‖x' - x‖ / M) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => by
        have := h (γ k) (gX k (Finset.mem_range.1 hk).le) (γ (k + 1)) (gX _ (Finset.mem_range.1 hk)) (by rw [gn, div_lt_iff₀ M0]; rwa [div_lt_iff₀ e0, mul_comm] at hM)
        rwa [gn] at this)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

theorem lip_cover {ι : Type} [Finite ι] {C : ι → Set E} (cl : ∀ i, IsClosed (C i)) (co : ∀ x, ∃ i, x ∈ C i) {f : E → F} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ i, ∀ x ∈ C i, ∀ x' ∈ C i, ‖f x' - f x‖ ≤ c * ‖x' - x‖) (x x' : E) : ‖f x' - f x‖ ≤ c * ‖x' - x‖ := by
  have fc : Continuous f := by
    refine (locallyFinite_of_finite C).continuous (Set.iUnion_eq_univ_iff.2 co) cl fun i => ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨c, c0⟩) fun a ha b hb => ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm]; exact h i b hb a ha
  let γ : ℝ → E := fun t => x + t • (x' - x)
  have gc : Continuous γ := by fun_prop
  have gd : ∀ s t, ‖γ t - γ s‖ = |t - s| * ‖x' - x‖ := fun s t => by simp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  let T : Set ℝ := {t | ‖f (γ t) - f x‖ ≤ c * (t * ‖x' - x‖)}
  have Tc : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have key : Set.Icc (0 : ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (Tc.inter isClosed_Icc) (by simp [T, γ]) fun t ht r hr => ?_
    have fr : ∃ᶠ s in 𝓝[>] t, ∃ i, γ s ∈ C i := (Eventually.of_forall fun s => co _).frequently
    obtain ⟨i, hi⟩ := frequently_exists.1 fr
    have ti : γ t ∈ C i := (cl i).mem_of_frequently_of_tendsto hi ((gc.tendsto t).mono_left nhdsWithin_le_nhds)
    obtain ⟨s, si, sr⟩ := (hi.and_eventually (Ioc_mem_nhdsGT (Set.mem_Ioi.1 hr))).exists
    refine ⟨s, ?_, sr⟩
    have h1 := h i _ ti _ si
    rw [gd, abs_of_pos (sub_pos.2 sr.1)] at h1
    have h2 : ‖f (γ t) - f x‖ ≤ c * (t * ‖x' - x‖) := ht.1
    show ‖f (γ s) - f x‖ ≤ c * (s * ‖x' - x‖)
    calc _ ≤ ‖f (γ s) - f (γ t)‖ + ‖f (γ t) - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c * ((s - t) * ‖x' - x‖) + c * (t * ‖x' - x‖) := add_le_add h1 h2
      _ = _ := by ring
  have := key (Set.right_mem_Icc.2 zero_le_one)
  simpa [T, γ] using this

theorem bij_pert [CompleteSpace E] {Ψ g : E → F} {n c : ℝ} (n0 : 0 < n) (c0 : 0 ≤ c) (cn : c < n) (bi : Function.Bijective Ψ) (lo : ∀ x x', n * ‖x - x'‖ ≤ ‖Ψ x - Ψ x'‖) (hg : ∀ x x', ‖g x - g x'‖ ≤ c * ‖x - x'‖) : Function.Bijective fun x => Ψ x + g x := by
  constructor
  · intro x x' q
    have e : Ψ x - Ψ x' = -(g x - g x') := by simp only at q; rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, q, sub_self]
    have h1 := lo x x'; rw [e, norm_neg] at h1
    have h2 := h1.trans (hg x x')
    by_contra ne
    have : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 ne)
    nlinarith
  · intro p
    let R := (Equiv.ofBijective Ψ bi).symm
    have hR : ∀ z, Ψ (R z) = z := fun z => (Equiv.ofBijective Ψ bi).apply_symm_apply z
    have ctr : ContractingWith (Real.toNNReal (c / n)) fun x => R (p - g x) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
      · exact Real.toNNReal_lt_one.2 ((div_lt_one n0).2 cn)
      · rw [dist_eq_norm, dist_eq_norm]
        have h1 := lo (R (p - g x)) (R (p - g x'))
        rw [hR, hR, sub_sub_sub_cancel_left] at h1
        have h2 := h1.trans (hg x' x)
        rw [norm_sub_rev x' x] at h2
        rw [Real.coe_toNNReal _ (div_nonneg c0 n0.le)]
        rw [div_mul_eq_mul_div, le_div_iff₀ n0]; linarith
    refine ⟨ContractingWith.fixedPoint _ ctr, ?_⟩
    have := ctr.fixedPoint_isFixedPt
    have e : R (p - g (ContractingWith.fixedPoint _ ctr)) = ContractingWith.fixedPoint _ ctr := this
    have e2 := congrArg Ψ e
    rw [hR] at e2
    show Ψ _ + g _ = p
    rw [← e2]; abel

end

/-- uniform continuity of the derivative -/
theorem d_unif {S : Type} [TopologicalSpace S] {Ψ : S → EV 4 → EV 4} (H : Iso Ψ) {X : Set (S × EV 4)} (co : IsCompact X) (nz : ∀ z ∈ X, z.2 ≠ 0) {e : ℝ} (e0 : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ X, ∃ L : EV 4 →L[ℝ] EV 4, ∀ q q', ‖q - z.2‖ < d → ‖q' - z.2‖ < d → ‖Ψ z.1 q' - Ψ z.1 q - L (q' - q)‖ ≤ e * ‖q' - q‖ := by
  obtain ⟨D, hD, cD⟩ := H.df
  suffices h : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ X, ∀ q, ‖q - z.2‖ < d → q ≠ 0 ∧ ‖D z.1 q - D z.1 z.2‖ ≤ e by
    obtain ⟨d, d0, h⟩ := h
    refine ⟨d, d0, fun z hz => ⟨D z.1 z.2, fun q q' hq hq' => ?_⟩⟩
    have m : ∀ q, q ∈ Metric.ball z.2 d ↔ ‖q - z.2‖ < d := fun q => by rw [Metric.mem_ball, dist_eq_norm]
    exact (convex_ball z.2 d).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := D z.1) (fun x hx => (hD z.1 x (h z hz x ((m x).1 hx)).1).hasFDerivWithinAt) (fun x hx => (h z hz x ((m x).1 hx)).2) ((m q).2 hq) ((m q').2 hq')
  refine co.induction_on (p := fun A => ∃ d : ℝ, 0 < d ∧ ∀ z ∈ A, ∀ q, ‖q - z.2‖ < d → q ≠ 0 ∧ ‖D z.1 q - D z.1 z.2‖ ≤ e) ⟨1, one_pos, fun z hz => hz.elim⟩ (fun A B AB ⟨d, d0, h⟩ => ⟨d, d0, fun z hz => h z (AB hz)⟩) (fun A B ⟨d, d0, h⟩ ⟨d', d0', h'⟩ => ⟨min d d', lt_min d0 d0', fun z hz q hq => ?_⟩) fun z hz => ?_
  · rcases hz with hz | hz
    · exact h z hz q (hq.trans_le (min_le_left _ _))
    · exact h' z hz q (hq.trans_le (min_le_right _ _))
  · have op : IsOpen {z : S × EV 4 | z.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have ca := (cD z (nz z hz)).continuousAt (op.mem_nhds (nz z hz))
    have ev : ∀ᶠ w in 𝓝 z, w.2 ≠ 0 ∧ ‖D w.1 w.2 - D z.1 z.2‖ < e / 2 := Filter.Eventually.and (op.mem_nhds (nz z hz)) (by
      have := ca (Metric.ball_mem_nhds _ (half_pos e0))
      filter_upwards [this] with w hw; rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hw)
    obtain ⟨y0, x0⟩ := z
    rw [nhds_prod_eq] at ev
    obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 ev
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 hB
    refine ⟨{w | A w.1 ∧ ‖w.2 - x0‖ < r / 2}, mem_nhdsWithin_of_mem_nhds ?_, r / 2, half_pos r0, fun w hw q hq => ?_⟩
    · rw [nhds_prod_eq]
      have hB' : {a : EV 4 | ‖a - x0‖ < r / 2} ∈ 𝓝 x0 := by
        filter_upwards [Metric.ball_mem_nhds x0 (half_pos r0)] with a ha; rwa [Metric.mem_ball, dist_eq_norm] at ha
      exact prod_mem_prod hA hB'
    · have b1 : B w.2 := hr (by rw [dist_eq_norm]; linarith [hw.2])
      have b2 : B q := hr (by rw [dist_eq_norm]; have := norm_sub_le_norm_sub_add_norm_sub q w.2 x0; linarith [hw.2])
      have c1 := AB hw.1 b1; have c2 := AB hw.1 b2
      refine ⟨c2.1, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (D w.1 q) (D y0 x0) (D w.1 w.2)
      rw [norm_sub_rev (D y0 x0)] at this
      linarith [c1.2, c2.2]

end PT4.Jq
