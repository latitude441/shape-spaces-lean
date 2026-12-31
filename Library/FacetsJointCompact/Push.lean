/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.PushEstimate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
LEMMA 7.2, `Push`.
Let Sh_y(a) = sum a_i w_i(y), a bijection from the cone complex of K to R^4, and T_y(a) = sum_d beta_d(a) Psi_y(Sh_y(d/n)) for lists d of integers 0..n.
(1) The rays of s in K are independent (a vector with support in s is a difference of two elements of the complex), so |Sh_y(v)| >= mu |v| with one mu > 0 for all y and s.
(2) Let k > 0 be the lower Lipschitz constant of Psi. For n large E = T - Psi o Sh has a Lipschitz constant <= k mu / 2 on each cone (`slice_est`, `cone_lip`).
(3) g = E o Sh^-1 is (k/2)-Lipschitz on the closed sets Sh(cone of s), so on R^4 (`lip_cover`). T o Sh^-1 = Psi + g is a bijection (`bij_pert`).
(4) On a marked cell (c_j, A) Psi o Sh = G o Sh is linear, the rounded vectors have support in the cell, and their mean is the vector: T = G o Sh there.

Notes on the statements. `push` has the type `Push` with no change; no hypothesis is added.

=== STATEMENTS
* fan_ind : The rays of a cone of the fan are independent
* sh_closed : The image of a cone is closed
* ts_bij : T IS A BIJECTION for one large n and all y
* ts_lin : On a cell where Psi o Sh is linear, T = Psi o Sh
-/

/-! # Facets joint compact: push

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jl

section

variable {W : Type} [Fintype W] [DecidableEq W] {N : ℕ} (en : W ≃ Fin N) {S : Type} [TopologicalSpace S] [CompactSpace S]

/-- the rays of a cone of the fan are independent -/
theorem fan_ind {K : Set (Set W)} (k1 : ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K) {w : S → W → EV 4} (y : S) (inj : Function.Injective fun a : Ck K => ∑ i, a.1 i • w y i) {s : Set W} (hs : s ∈ K) (v : W → ℝ) (hv : ∀ i, i ∉ s → v i = 0) (h : Sh w y v = 0) : v = 0 := by
  let p : Ck K := ⟨fun i => max (v i) 0, fun i => le_max_right _ _, k1 s hs _ fun i hi => by by_contra q; exact hi (by simp [hv i q])⟩
  let m : Ck K := ⟨fun i => max (-v i) 0, fun i => le_max_right _ _, k1 s hs _ fun i hi => by by_contra q; exact hi (by simp [hv i q])⟩
  have e : p.1 - m.1 = v := by funext i; exact max_zero_sub_max_neg_zero_eq_self (v i)
  have : p = m := inj (by
    simp only [← sh_ap]; rw [← sub_eq_zero, ← map_sub, e, h])
  rw [← e, this, sub_self]

/-- the image of a cone is closed -/
theorem sh_closed {w : S → W → EV 4} {s : Set W} {μ : ℝ} (m0 : 0 < μ) (y : S) (h : ∀ v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖) : IsClosed (Sh w y '' Co s) := by
  have : CompleteSpace (Co s) := (co_closed s).completeSpace_coe
  have al : AntilipschitzWith (Real.toNNReal μ⁻¹) fun a : Co s => Sh w y a.1 := AntilipschitzWith.of_le_mul_dist fun a b => by
    rw [Real.coe_toNNReal _ (inv_pos.2 m0).le, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub, ← div_eq_inv_mul, le_div_iff₀ m0, mul_comm]
    exact h _ fun i hi => by rw [Pi.sub_apply, a.2.2 i hi, b.2.2 i hi, sub_zero]
  have := al.isClosed_range ((Sh w y).uniformContinuous.comp uniformContinuous_subtype_val)
  rwa [show Set.range (fun a : Co s => Sh w y a.1) = Sh w y '' Co s by rw [Set.image_eq_range]] at this

/-- T IS A BIJECTION for one large n and all y -/
theorem ts_bij {K : Set (Set W)} (k1 : ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K) {w : S → W → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) (bi : ∀ y, Function.Bijective fun a : Ck K => ∑ i, a.1 i • w y i) {Ψ : S → EV 4 → EV 4} (H : Iso Ψ) :
    ∃ n : ℕ, 0 < n ∧ ∀ y, Function.Bijective fun a : Ck K => Ts en w Ψ n y a.1 := by
  obtain ⟨k, k0, lo⟩ := H.low
  have ind : ∀ s ∈ K, ∀ y v, (∀ i, i ∉ s → v i = 0) → Sh w y v = 0 → v = 0 := fun s hs y v => fan_ind k1 y (bi y).1 hs v

  have h1 : ∀ s : Set W, ∃ μ : ℝ, 0 < μ ∧ (s ∈ K → ∀ y v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖) := fun s => by
    by_cases hs : s ∈ K
    · obtain ⟨μ, m0, h⟩ := sh_low cw (ind s hs); exact ⟨μ, m0, fun _ => h⟩
    · exact ⟨1, one_pos, fun q => absurd q hs⟩
  choose μ' m0' hμ' using h1
  obtain ⟨s0, hs0⟩ := Finite.exists_min μ'
  set μ := μ' s0
  have m0 : 0 < μ := m0' s0
  have hμ : ∀ s ∈ K, ∀ y v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖ := fun s hs y v hv => (mul_le_mul_of_nonneg_right (hs0 s) (norm_nonneg v)).trans (hμ' s hs y v hv)
  -- one large n for all cones
  set e : ℝ := k * μ / 2 / (1 + 2 * Fintype.card W) with he
  have e0 : 0 < e := by positivity
  have ee : e * (1 + 2 * Fintype.card W) = k / 2 * μ := by rw [he]; field_simp
  have h2 : ∀ s : Set W, ∃ n0 : ℕ, s ∈ K → ∀ n, n0 < n → ∀ y, (∀ b ∈ Dl s, ∀ b' ∈ Dl s, ‖Es en w Ψ n y b' - Es en w Ψ n y b‖ ≤ e * ‖b' - b‖) ∧ ∀ b ∈ Dl s, ‖Es en w Ψ n y b‖ ≤ e := fun s => by
    by_cases hs : s ∈ K
    · obtain ⟨n0, h⟩ := slice_est en cw H (ind s hs) e0; exact ⟨n0, fun _ => h⟩
    · exact ⟨0, fun q => absurd q hs⟩
  choose n0 hn0 using h2
  obtain ⟨s1, hs1⟩ := Finite.exists_max n0
  refine ⟨n0 s1 + 1, Nat.succ_pos _, fun y => ?_⟩
  set n := n0 s1 + 1
  have hE : ∀ s ∈ K, ∀ a ∈ Co s, ∀ a' ∈ Co s, ‖Es en w Ψ n y a' - Es en w Ψ n y a‖ ≤ k / 2 * μ * ‖a' - a‖ := fun s hs a ha a' ha' => by
    have q := hn0 s hs n (Nat.lt_succ_of_le (hs1 s)) y
    rw [← ee]; exact cone_lip (es_hom en H n y) e0.le q.1 q.2 ha ha'
  let ρ := (Equiv.ofBijective _ (bi y)).symm
  have hρ : ∀ x, Sh w y (ρ x).1 = x := fun x => by rw [sh_ap]; exact (Equiv.ofBijective _ (bi y)).apply_symm_apply x
  have hρ' : ∀ s ∈ K, ∀ a ∈ Co s, (ρ (Sh w y a)).1 = a := fun s hs a ha => by
    have mK : {i | a i ≠ 0} ∈ K := k1 s hs _ fun i hi => by by_contra q; exact hi (ha.2 i q)
    have : ρ (Sh w y a) = (⟨a, ha.1, mK⟩ : Ck K) := (Equiv.symm_apply_eq _).2 (sh_ap w y a)
    rw [this]
  have hg : ∀ x x', ‖Es en w Ψ n y (ρ x').1 - Es en w Ψ n y (ρ x).1‖ ≤ k / 2 * ‖x' - x‖ := by
    refine lip_cover (ι := {s // s ∈ K}) (C := fun s => Sh w y '' Co s.1) (f := fun x => Es en w Ψ n y (ρ x).1) (fun s => sh_closed m0 y (hμ s.1 s.2 y)) (fun x => ?_) (by positivity) fun s => ?_
    · exact ⟨⟨_, (ρ x).2.2⟩, (ρ x).1, ⟨(ρ x).2.1, fun i hi => not_not.1 hi⟩, hρ x⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      rw [hρ' s.1 s.2 a ha, hρ' s.1 s.2 a' ha', ← map_sub]
      refine (hE s.1 s.2 a ha a' ha').trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hμ s.1 s.2 y _ fun i hi => by rw [Pi.sub_apply, ha.2 i hi, ha'.2 i hi, sub_zero]) (by positivity)
  have key := bij_pert k0 (by positivity : 0 ≤ k / 2) (by linarith) (H.bij y) (lo y) (g := fun x => Es en w Ψ n y (ρ x).1) fun x x' => hg x' x
  have := key.comp (Equiv.ofBijective _ (bi y)).bijective
  convert this using 1
  funext a
  have q : ρ (Equiv.ofBijective _ (bi y) a) = a := Equiv.symm_apply_apply _ a
  have q2 : Equiv.ofBijective _ (bi y) a = Sh w y a.1 := (sh_ap w y a.1).symm
  simp only [Function.comp_apply]
  rw [q, q2]; unfold Es Fs; abel

/-- on a cell where Psi o Sh is linear, T = Psi o Sh -/
theorem ts_lin {w : S → W → EV 4} {Ψ : S → EV 4 → EV 4} {n : ℕ} (n0 : 0 < n) (y : S) (M : EV 4 →L[ℝ] EV 4) {s : Set W} (h : ∀ a ∈ Co s, Ψ y (Sh w y a) = M (Sh w y a)) {a : W → ℝ} (ha : a ∈ Co s) : Ts en w Ψ n y a = M (Sh w y a) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => ha.1 i : 0 ≤ ∑ i, a i) with q | q
  · have : a = 0 := by funext i; exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha.1 i).1 q.symm i (Finset.mem_univ i)
    have z := ts_hom en w Ψ n y 0 0 le_rfl
    rw [zero_smul, zero_smul] at z
    rw [this, z, map_zero, map_zero]
  · set t := ∑ i, a i with ht
    have b0 : ∀ i, 0 ≤ (t⁻¹ • a) i := fun i => mul_nonneg (inv_nonneg.2 q.le) (ha.1 i)
    have b1 : ∑ i, (t⁻¹ • a) i = 1 := by simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, ← ht, inv_mul_cancel₀ q.ne']
    have e : a = t • (t⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ q.ne', one_smul]
    have r : ∀ u, Rd en n u (t⁻¹ • a) ∈ Co s := fun u => ⟨rd_nn en u b0, fun i hi => rd_zero en u (by simp [ha.2 i hi])⟩
    have k : Ts en w Ψ n y (t⁻¹ • a) = M (Sh w y (t⁻¹ • a)) := by
      unfold Ts
      rw [be_int en n0 b0 b1]
      have : ∀ u, Fs w Ψ y (Rd en n u (t⁻¹ • a)) = (M.comp (Sh w y)) (Rd en n u (t⁻¹ • a)) := fun u => h _ (r u)
      simp only [this]
      have m := (M.comp (Sh w y)).integral_comp_comm (rd_integrable en n0 b0 b1 id)
      simp only [id] at m; rw [m, rd_mean en n0 b0 b1]; rfl
    calc _ = Ts en w Ψ n y (t • (t⁻¹ • a)) := by rw [← e]
      _ = t • M (Sh w y (t⁻¹ • a)) := by rw [ts_hom en w Ψ n y t _ q.le, k]
      _ = _ := by rw [← map_smul, ← map_smul, ← e]

end

/-- LEMMA 7.2 -/
theorem push : Push := by
  classical
  intro S _ _ _ J _ U Φ _ _ q c Z Ψ G _ h i0 i1 H lin inc
  obtain ⟨W, iW, K, w, e0, e, k1, k2, k3, k4, k5, k6⟩ := h
  obtain ⟨y0⟩ := ‹Nonempty S›
  have ei : ∀ j, Function.Injective (e j) := fun j u v h => i0 y0 j (by rw [← k5, ← k5, h])
  have en : ∀ j v, e j v ≠ e0 j := fun j v h => i1 y0 j v (by rw [← k5, ← k4, h])
  let nu := Fintype.equivFin W
  obtain ⟨n, n0, hb⟩ := ts_bij nu k1 k2 k3 H
  refine ⟨W, iW, K, W → Fin (n + 1), inferInstance, be nu, fun y d => Fs w Ψ y ((1 / n : ℝ) • dv d), e0, e, k1, be_pl nu, fun d => ?_, hb, ei, en, k6, fun y j A a ha => ?_⟩
  · have : Continuous fun y => Fs w Ψ y ((1 / n : ℝ) • dv d) := H.ct.comp (continuous_id.prodMk ((sh_ct k2).comp (continuous_id.prodMk continuous_const)))
    exact fun k => (continuous_apply k).comp this
  -- the marks
  have sum : ∀ a : W → ℝ, a ∈ Co (insert (e0 j) (e j '' {v | Z j A v})) → Sh w y a = a (e0 j) • c j y + ∑ v, a (e j v) • q y j v := fun a ha => by
    rw [sh_ap]
    have : ∑ i, a i • w y i = ∑ i ∈ insert (e0 j) (Finset.univ.image (e j)), a i • w y i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [ha.2 i fun r => hi ?_, zero_smul]
      rcases r with r | ⟨v, -, r⟩
      · rw [r]; exact Finset.mem_insert_self _ _
      · rw [← r]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    rw [this, Finset.sum_insert (by simp [en]), Finset.sum_image fun u _ v _ h => ei j h, k4]
    simp only [k5]
  have ln : ∀ a ∈ Co (insert (e0 j) (e j '' {v | Z j A v})), Ψ y (Sh w y a) = (Matrix.mulVecLin (G y j)).toContinuousLinearMap (Sh w y a) := fun a ha => by
    refine lin y j _ ?_
    obtain ⟨b, b0, hb⟩ := inc y j
    refine ⟨fun v => a (e0 j) * b v + a (e j v), fun v => add_nonneg (mul_nonneg (ha.1 _) (b0 v)) (ha.1 _), ?_⟩
    rw [sum a ha, hb, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [add_smul, mul_smul]
  have ma : a.1 ∈ Co (insert (e0 j) (e j '' {v | Z j A v})) := ⟨a.2.1, fun i hi => by by_contra r; exact hi (ha r)⟩
  have := ts_lin nu n0 y _ ln ma
  refine this.trans ?_
  rw [sum a.1 ma]
  show G y j *ᵥ _ = _
  rw [mulVec_add, mulVec_smul, mulVec_sum]
  simp only [mulVec_smul]

end PT4.Jq
