/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.PushAlgebra
public import Library.FacetsJointCompact.PushLipschitz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Sh_y(a) = sum a_i w_i(y), F_y = Psi_y o Sh_y, T_y(a) = sum_d beta_d(a) F_y(d/n), E = T - F. s is a set of rays that are independent for each y.

The error estimate of lemma 7.2.
slice_est: near b let L be the derivative of Psi_y at Sh_y(b), and G = F - L o Sh; G is e'B-Lipschitz near b (`d_unif`, B a bound for Sh). T(b) - L Sh(b) = the mean of G(R_u b) over u, because the mean of R_u(b) is b. So the difference of T - L Sh at b, b' is <= e'B times the mean of |R_u b - R_u b'| <= 2 N^2 |b - b'| (`rd_var`). Then segments (`lip_seg`).   cone_lip: E is homogeneous.   sh_low: compactness.

Notes on the statements. The functions beta_d are those;

=== STATEMENTS
* slice_est, cone_lip, sh_low : The error estimate of lemma 7.2. Sh_y(a) = sum a_i w_i(y), F_y = Psi_y o Sh_y, T_y(a) = sum_d beta_d(a) F_y(d/n), E = T - F. s is a set of rays that are independent for each y.
-/

/-! # Facets joint compact: push estimate

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jl

section

variable {W : Type} [Fintype W] [DecidableEq W] {N : ℕ} (en : W ≃ Fin N)

/-- the simplex of s -/
def Dl (s : Set W) : Set (W → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∀ i, i ∉ s → a i = 0}

/-- the cone of s -/
def Co (s : Set W) : Set (W → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∀ i, i ∉ s → a i = 0}

theorem dl_convex (s : Set W) : Convex ℝ (Dl s) := by
  rintro a ⟨a0, a1, a2⟩ b ⟨b0, b1, b2⟩ p q p0 q0 pq
  refine ⟨fun i => add_nonneg (mul_nonneg p0 (a0 i)) (mul_nonneg q0 (b0 i)), ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, b1]; linarith
  · simp [a2 i hi, b2 i hi]

theorem dl_norm {s : Set W} {a : W → ℝ} (h : a ∈ Dl s) : ‖a‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_of_nonneg (h.1 i), ← h.2.1]
  exact Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)

theorem nn_closed : IsClosed {a : W → ℝ | ∀ i, 0 ≤ a i} := by simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

theorem sp_closed (s : Set W) : IsClosed {a : W → ℝ | ∀ i, i ∉ s → a i = 0} := by simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

theorem dl_closed (s : Set W) : IsClosed (Dl s) := nn_closed.inter ((isClosed_eq (by fun_prop) continuous_const : IsClosed {a : W → ℝ | ∑ i, a i = 1}).inter (sp_closed s))

theorem dl_compact (s : Set W) : IsCompact (Dl s) :=
  (isCompact_closedBall (0 : W → ℝ) 1).of_isClosed_subset (dl_closed s) fun a h => by rw [mem_closedBall_zero_iff]; exact dl_norm h

theorem co_closed (s : Set W) : IsClosed (Co s) := nn_closed.inter (sp_closed s)

variable {S : Type}

/-- the linear map of the rays -/
noncomputable def Sh (w : S → W → EV 4) (y : S) : (W → ℝ) →L[ℝ] EV 4 := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W => ℝ) i).smulRight (w y i)

theorem sh_ap (w : S → W → EV 4) (y : S) (a : W → ℝ) : Sh w y a = ∑ i, a i • w y i := by simp [Sh]

/-- F_y = Psi_y o Sh_y -/
noncomputable def Fs (w : S → W → EV 4) (Ψ : S → EV 4 → EV 4) (y : S) (a : W → ℝ) : EV 4 := Ψ y (Sh w y a)

/-- the interpolation -/
noncomputable def Ts (w : S → W → EV 4) (Ψ : S → EV 4 → EV 4) (n : ℕ) (y : S) (a : W → ℝ) : EV 4 := ∑ d : W → Fin (n + 1), be en d a • Fs w Ψ y ((1 / n : ℝ) • dv d)

/-- the error -/
noncomputable def Es (w : S → W → EV 4) (Ψ : S → EV 4 → EV 4) (n : ℕ) (y : S) (a : W → ℝ) : EV 4 := Ts en w Ψ n y a - Fs w Ψ y a

theorem be_hom {n : ℕ} (d : W → Fin (n + 1)) (t : ℝ) (a : W → ℝ) (ht : 0 ≤ t) : be en d (t • a) = t * be en d a := by
  obtain ⟨A, -, h⟩ := be_pl en d; exact h t a ht

theorem ts_hom (w : S → W → EV 4) (Ψ : S → EV 4 → EV 4) (n : ℕ) (y : S) (t : ℝ) (a : W → ℝ) (ht : 0 ≤ t) : Ts en w Ψ n y (t • a) = t • Ts en w Ψ n y a := by
  unfold Ts; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ => by rw [be_hom en d t a ht, mul_smul]

variable [TopologicalSpace S]

theorem es_hom {w : S → W → EV 4} {Ψ : S → EV 4 → EV 4} (H : Iso Ψ) (n : ℕ) (y : S) (t : ℝ) (a : W → ℝ) (ht : 0 ≤ t) : Es en w Ψ n y (t • a) = t • Es en w Ψ n y a := by
  unfold Es Fs; rw [ts_hom en w Ψ n y t a ht, map_smul, H.hom y t _ ht, smul_sub]

theorem sh_ct {w : S → W → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) : Continuous fun z : S × (W → ℝ) => Sh w z.1 z.2 := by
  simp only [sh_ap]
  refine continuous_finsetSum _ fun i _ => ?_
  have : Continuous fun y => w y i := continuous_pi fun a => cw i a
  exact ((continuous_apply i).comp continuous_snd).smul (this.comp continuous_fst)

theorem sh_bd [CompactSpace S] {w : S → W → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) : ∃ B : ℝ, 0 < B ∧ ∀ y a, ‖Sh w y a‖ ≤ B * ‖a‖ := by
  have h : ∀ i, ∃ C, ∀ y ∈ (Set.univ : Set S), ‖w y i‖ ≤ C := fun i => isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun a => cw i a).continuousOn
  choose C hC using h
  refine ⟨∑ i, |C i| + 1, by positivity, fun y a => ?_⟩
  rw [sh_ap]
  calc _ ≤ ∑ i, |C i| * ‖a‖ := norm_sum_le_of_le _ fun i _ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul ((hC i y (Set.mem_univ y)).trans (le_abs_self _)) (norm_le_pi_norm a i) (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [norm_nonneg a]

theorem sh_low [CompactSpace S] {w : S → W → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) {s : Set W} (ind : ∀ y v, (∀ i, i ∉ s → v i = 0) → Sh w y v = 0 → v = 0) : ∃ μ : ℝ, 0 < μ ∧ ∀ y v, (∀ i, i ∉ s → v i = 0) → μ * ‖v‖ ≤ ‖Sh w y v‖ := by
  have co := (isCompact_univ (X := S)).prod ((isCompact_sphere (0 : W → ℝ) 1).inter_right (sp_closed s))
  obtain ⟨μ, m0, h⟩ := co.exists_forall_le' (f := fun z : S × (W → ℝ) => ‖Sh w z.1 z.2‖) (sh_ct cw).norm.continuousOn (a := 0) fun z hz => norm_pos_iff.2 fun q => by
    have := ind z.1 z.2 hz.2.2 q
    have h1 := mem_sphere_zero_iff_norm.1 hz.2.1
    rw [this, norm_zero] at h1; exact zero_ne_one h1
  refine ⟨μ, m0, fun y v hv => ?_⟩
  rcases eq_or_ne v 0 with q | q
  · rw [q, norm_zero, mul_zero]; exact norm_nonneg _
  have vp : 0 < ‖v‖ := norm_pos_iff.2 q
  have := h (y, ‖v‖⁻¹ • v) ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ vp.ne']), fun i hi => by simp [hv i hi]⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
  rwa [← div_eq_inv_mul, le_div_iff₀ vp] at this

/-- THE ERROR ESTIMATE on a simplex -/
theorem slice_est [CompactSpace S] {w : S → W → EV 4} (cw : ∀ i, CV (Cn S) fun y => w y i) {Ψ : S → EV 4 → EV 4} (H : Iso Ψ) {s : Set W} (ind : ∀ y v, (∀ i, i ∉ s → v i = 0) → Sh w y v = 0 → v = 0) {e : ℝ} (e0 : 0 < e) :
    ∃ n0 : ℕ, ∀ n, n0 < n → ∀ y, (∀ b ∈ Dl s, ∀ b' ∈ Dl s, ‖Es en w Ψ n y b' - Es en w Ψ n y b‖ ≤ e * ‖b' - b‖) ∧ ∀ b ∈ Dl s, ‖Es en w Ψ n y b‖ ≤ e := by
  obtain ⟨B, B0, hB⟩ := sh_bd cw
  set Q : ℝ := 2 * (Fintype.card W : ℝ) ^ 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  set e' := e / (B * (Q + 1)) with he'
  have e'0 : 0 < e' := by positivity
  have ee : e' * B * (Q + 1) = e := by rw [he']; field_simp
  have X := ((isCompact_univ (X := S)).prod (dl_compact s)).image (f := fun z : S × (W → ℝ) => (z.1, Sh w z.1 z.2)) (continuous_fst.prodMk (sh_ct cw))
  obtain ⟨δ, δ0, hd⟩ := d_unif H X (by
    rintro _ ⟨⟨y, a⟩, ⟨-, ha⟩, rfl⟩ q
    have := ind y a ha.2.2 q
    have h1 := ha.2.1; rw [this] at h1; simp at h1) e'0
  set r := δ / (2 * B) with hr
  have r0 : 0 < r := by positivity
  have rB : B * (2 * r) = δ := by rw [hr]; field_simp
  obtain ⟨n0, hn0⟩ := exists_nat_gt (1 / r)
  refine ⟨n0, fun n hn y => ?_⟩
  have np : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have np' : (0 : ℝ) < n := Nat.cast_pos.2 np
  have nr : 1 / (n : ℝ) < r := by
    rw [div_lt_iff₀ np']; rw [div_lt_iff₀ r0] at hn0
    have : (n0 : ℝ) < n := Nat.cast_lt.2 hn
    nlinarith
  -- the function near b, without its linear part
  have loc : ∀ b ∈ Dl s, ∃ Λ : (W → ℝ) →L[ℝ] EV 4, ∀ x x', ‖x - b‖ < 2 * r → ‖x' - b‖ < 2 * r → ‖(Fs w Ψ y x' - Λ x') - (Fs w Ψ y x - Λ x)‖ ≤ e' * B * ‖x' - x‖ := fun b hb => by
    obtain ⟨L, hL⟩ := hd (y, Sh w y b) ⟨(y, b), ⟨Set.mem_univ _, hb⟩, rfl⟩
    have nb : ∀ x, ‖x - b‖ < 2 * r → ‖Sh w y x - Sh w y b‖ < δ := fun x hx => by
      rw [← map_sub]; refine (hB y _).trans_lt ?_; rw [← rB]; exact mul_lt_mul_of_pos_left hx B0
    refine ⟨L.comp (Sh w y), fun x x' hx hx' => ?_⟩
    have := hL _ _ (nb x hx) (nb x' hx')
    calc _ = ‖Ψ y (Sh w y x') - Ψ y (Sh w y x) - L (Sh w y x' - Sh w y x)‖ := by
          congr 1; simp only [Fs, ContinuousLinearMap.comp_apply, map_sub]; abel
      _ ≤ e' * ‖Sh w y x' - Sh w y x‖ := this
      _ ≤ e' * (B * ‖x' - x‖) := by rw [← map_sub]; exact mul_le_mul_of_nonneg_left (hB y _) e'0.le
      _ = _ := by ring
  -- the interpolation is a mean
  have mean : ∀ (Λ : (W → ℝ) →L[ℝ] EV 4), ∀ b ∈ Dl s, Ts en w Ψ n y b - Λ b = ∫ u in Set.Ico (0 : ℝ) 1, (Fs w Ψ y (Rd en n u b) - Λ (Rd en n u b)) := fun Λ b hb => by
    have m : ∫ u in Set.Ico (0 : ℝ) 1, Λ (Rd en n u b) = Λ b := by
      have := Λ.integral_comp_comm (rd_integrable en np hb.1 hb.2.1 id)
      simp only [id] at this; rw [this, rd_mean en np hb.1 hb.2.1]
    rw [integral_sub (rd_integrable en np hb.1 hb.2.1 _) (rd_integrable en np hb.1 hb.2.1 _), ← be_int en np hb.1 hb.2.1, m]; rfl
  constructor
  · intro b hb b' hb'
    refine lip_seg (dl_convex s) r0 (fun b hb b' hb' hh => ?_) hb hb'
    obtain ⟨Λ, hΛ⟩ := loc b hb
    have n1 : ∀ u, ‖Rd en n u b - b‖ < 2 * r := fun u => (rd_near en np u b).trans_lt (by linarith)
    have n2 : ∀ u, ‖Rd en n u b' - b‖ < 2 * r := fun u => by
      have := norm_sub_le_norm_sub_add_norm_sub (Rd en n u b') b' b
      have := rd_near en np u b'
      linarith
    obtain ⟨vi, vv⟩ := rd_var en np hb'.1 hb'.2.1 hb.1 hb.2.1
    have t1 : ‖(Ts en w Ψ n y b' - Λ b') - (Ts en w Ψ n y b - Λ b)‖ ≤ e' * B * (Q * ‖b' - b‖) := by
      rw [mean Λ b' hb', mean Λ b hb, ← integral_sub (rd_integrable en np hb'.1 hb'.2.1 fun x => Fs w Ψ y x - Λ x) (rd_integrable en np hb.1 hb.2.1 fun x => Fs w Ψ y x - Λ x)]
      refine (norm_integral_le_of_norm_le (vi.const_mul (e' * B)) (Eventually.of_forall fun u => hΛ _ _ (n1 u) (n2 u))).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left vv (by positivity)
    have t2 := hΛ b b' (by rw [sub_self, norm_zero]; linarith) (by linarith)
    calc _ = ‖((Ts en w Ψ n y b' - Λ b') - (Ts en w Ψ n y b - Λ b)) - ((Fs w Ψ y b' - Λ b') - (Fs w Ψ y b - Λ b))‖ := by congr 1; unfold Es; abel
      _ ≤ e' * B * (Q * ‖b' - b‖) + e' * B * ‖b' - b‖ := (norm_sub_le _ _).trans (add_le_add t1 t2)
      _ = _ := by rw [← ee]; ring
  · intro b hb
    obtain ⟨Λ, hΛ⟩ := loc b hb
    have n1 : ∀ u, ‖Rd en n u b - b‖ < 2 * r := fun u => (rd_near en np u b).trans_lt (by linarith)
    have e1 : Es en w Ψ n y b = ∫ u in Set.Ico (0 : ℝ) 1, ((Fs w Ψ y (Rd en n u b) - Λ (Rd en n u b)) - (Fs w Ψ y b - Λ b)) := by
      rw [integral_sub (rd_integrable en np hb.1 hb.2.1 fun x => Fs w Ψ y x - Λ x) (integrableOn_const (by simp)), ← mean Λ b hb, setIntegral_const, Real.volume_real_Ico]
      unfold Es; simp
    rw [e1]
    have n3 : 1 / (n : ℝ) ≤ 1 := (div_le_one np').2 (by exact_mod_cast np)
    have i1 : IntegrableOn (fun _ : ℝ => e' * B * 1) (Set.Ico (0 : ℝ) 1) := integrableOn_const (by simp)
    refine (norm_integral_le_of_norm_le i1 (Eventually.of_forall fun u => (hΛ _ _ (by rw [sub_self, norm_zero]; linarith) (n1 u)).trans (mul_le_mul_of_nonneg_left ((rd_near en np u b).trans n3) (by positivity)))).trans ?_
    rw [setIntegral_const, Real.volume_real_Ico, ← ee]
    have : 0 ≤ e' * B * Q := by positivity
    simp; linarith

/-- from the simplex to the cone -/
theorem cone_lip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : (W → ℝ) → V} (hom : ∀ (t : ℝ) a, 0 ≤ t → E (t • a) = t • E a) {s : Set W} {e : ℝ} (e0 : 0 ≤ e)
    (h1 : ∀ b ∈ Dl s, ∀ b' ∈ Dl s, ‖E b' - E b‖ ≤ e * ‖b' - b‖) (h2 : ∀ b ∈ Dl s, ‖E b‖ ≤ e) {a a' : W → ℝ} (ha : a ∈ Co s) (ha' : a' ∈ Co s) : ‖E a' - E a‖ ≤ e * (1 + 2 * Fintype.card W) * ‖a' - a‖ := by
  have z : E 0 = 0 := by have := hom 0 0 le_rfl; rwa [zero_smul, zero_smul] at this
  have sp : ∀ a ∈ Co s, (a = 0) ∨ ∃ b ∈ Dl s, 0 < ∑ i, a i ∧ a = (∑ i, a i) • b := fun a ha => by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ => ha.1 i : 0 ≤ ∑ i, a i) with q | q
    · left; funext i; exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha.1 i).1 q.symm i (Finset.mem_univ i)
    · right; refine ⟨(∑ i, a i)⁻¹ • a, ⟨fun i => mul_nonneg (inv_nonneg.2 q.le) (ha.1 i), ?_, fun i hi => by simp [ha.2 i hi]⟩, q, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, inv_mul_cancel₀ q.ne']
      · rw [smul_smul, mul_inv_cancel₀ q.ne', one_smul]
  have sd : ∀ a a' : W → ℝ, |∑ i, a' i - ∑ i, a i| ≤ Fintype.card W * ‖a' - a‖ := fun a a' => by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : W, ‖a' - a‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm (a' - a) i
      _ = _ := by simp
  have one : ∀ a ∈ Co s, ‖E a‖ ≤ e * (1 + 2 * Fintype.card W) * ‖a‖ := fun a ha => by
    rcases sp a ha with q | ⟨b, hb, t0, q⟩
    · rw [q, z, norm_zero, norm_zero, mul_zero]
    · have k := sd 0 a; simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero] at k; rw [abs_of_pos t0] at k
      have : ‖E a‖ = (∑ i, a i) * ‖E b‖ := by conv_lhs => rw [q, hom _ _ t0.le, norm_smul, Real.norm_of_nonneg t0.le]
      rw [this]
      have k1 := mul_le_mul_of_nonneg_left (h2 b hb) t0.le
      have k2 := mul_le_mul_of_nonneg_right k e0
      have k3 : 0 ≤ e * ‖a‖ := by positivity
      have k4 : 0 ≤ e * (Fintype.card W * ‖a‖) := by positivity
      nlinarith
  rcases sp a ha with q | ⟨b, hb, t0, q⟩
  · rw [q, z, sub_zero, sub_zero]; exact one a' ha'
  rcases sp a' ha' with q' | ⟨b', hb', t0', q'⟩
  · rw [q', z, zero_sub, zero_sub, norm_neg, norm_neg]; exact one a ha
  have k := sd a a'
  generalize ∑ i, a i = t at *
  generalize ∑ i, a' i = t' at *
  have e1 : E a' - E a = t' • (E b' - E b) + (t' - t) • E b := by rw [q, q', hom _ _ t0.le, hom _ _ t0'.le]; module
  have e2 : t' • (b' - b) = (a' - a) - (t' - t) • b := by rw [q, q']; module
  have n1 : t' * ‖b' - b‖ ≤ ‖a' - a‖ + |t' - t| := by
    have := congrArg norm e2; rw [norm_smul, Real.norm_of_nonneg t0'.le] at this; rw [this]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (dl_norm hb)
  calc ‖E a' - E a‖ ≤ t' * (e * ‖b' - b‖) + |t' - t| * e := by
        rw [e1]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg t0'.le]; exact mul_le_mul_of_nonneg_left (h1 b hb b' hb') t0'.le
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h2 b hb) (abs_nonneg _)
    _ = e * (t' * ‖b' - b‖ + |t' - t|) := by ring
    _ ≤ e * ((1 + 2 * Fintype.card W) * ‖a' - a‖) := mul_le_mul_of_nonneg_left (by linarith) e0
    _ = _ := by ring

end

end PT4.Jq
