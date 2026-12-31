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
CALCULUS FOR `Move`.
E(sx) = sE(x) gives DE(sx) = DE(x), so |DE| <= 1/2 off 0. On a segment without 0 the mean value inequality gives |E x - E x'| <= |x - x'|/2. For x' = x/2 this is |E x| <= |x|/2. If 0 is on the segment, |x| + |x'| = |x - x'|. So E is a contraction up to 1/2; z - E(x) has a fixed point (onto), and |x - x'|/2 <= |Phi x - Phi x'| (one to one, lower bound).

Notes on the statements. `Iso` is used with no change.

=== STATEMENTS
* neg_sq : The square of the negative part
-/

/-! # Facets joint compact: move calculus

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval Topology

section

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- differentiable in x off 0, with value and derivative continuous in (a, x) off 0 -/
def CD (f : X → EV 4 → F) : Prop := ∃ D : X → EV 4 → (EV 4 →L[ℝ] F), (∀ a x, x ≠ 0 → HasFDerivAt (f a) (D a x) x) ∧
  ContinuousOn (fun z : X × EV 4 => D z.1 z.2) {z | z.2 ≠ 0} ∧ ContinuousOn (fun z : X × EV 4 => f z.1 z.2) {z | z.2 ≠ 0}

theorem CD.zero : CD fun (_ : X) (_ : EV 4) => (0 : F) := ⟨fun _ _ => 0, fun _ _ _ => hasFDerivAt_const _ _, continuousOn_const, continuousOn_const⟩

theorem CD.const (c : F) : CD fun (_ : X) (_ : EV 4) => c := ⟨fun _ _ => 0, fun _ _ _ => hasFDerivAt_const _ _, continuousOn_const, continuousOn_const⟩

theorem CD.add {f g : X → EV 4 → F} (hf : CD f) (hg : CD g) : CD fun a x => f a x + g a x := by
  obtain ⟨D, d1, d2, d3⟩ := hf; obtain ⟨D', e1, e2, e3⟩ := hg
  exact ⟨fun a x => D a x + D' a x, fun a x h => (d1 a x h).add (e1 a x h), d2.add e2, d3.add e3⟩

theorem CD.sum {ι : Type} (s : Finset ι) {f : ι → X → EV 4 → F} (h : ∀ i, CD (f i)) : CD fun a x => ∑ i ∈ s, f i a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem CD.mul {f g : X → EV 4 → ℝ} (hf : CD f) (hg : CD g) : CD fun a x => f a x * g a x := by
  obtain ⟨D, d1, d2, d3⟩ := hf; obtain ⟨D', e1, e2, e3⟩ := hg
  exact ⟨fun a x => f a x • D' a x + g a x • D a x, fun a x h => (d1 a x h).mul (e1 a x h), (d3.smul e2).add (e3.smul d2), d3.mul e3⟩

theorem CD.prod {ι : Type} (s : Finset ι) {f : ι → X → EV 4 → ℝ} (h : ∀ i, CD (f i)) : CD fun a x => ∏ i ∈ s, f i a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CD.const (1 : ℝ)
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem CD.inv {f : X → EV 4 → ℝ} (hf : CD f) (h0 : ∀ a x, x ≠ 0 → f a x ≠ 0) : CD fun a x => (f a x)⁻¹ := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  have i : ContinuousOn (fun z : X × EV 4 => (f z.1 z.2)⁻¹) {z | z.2 ≠ 0} := d3.inv₀ fun z hz => h0 z.1 z.2 hz
  refine ⟨fun a x => (-(f a x ^ 2)⁻¹) • D a x, fun a x h => (hasDerivAt_inv (h0 a x h)).comp_hasFDerivAt x (d1 a x h), ?_, i⟩
  exact ((d3.pow 2).inv₀ fun z hz => pow_ne_zero 2 (h0 z.1 z.2 hz)).neg.smul d2

theorem CD.vec {f : X → EV 4 → ℝ} (hf : CD f) (v : F) : CD fun a x => f a x • v := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  refine ⟨fun a x => (ContinuousLinearMap.toSpanSingleton ℝ v).comp (D a x), fun a x h => ?_, continuousOn_const.clm_comp d2, d3.smul continuousOn_const⟩
  exact (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.comp x (d1 a x h)

theorem CD.lin {k : X → EV 4} (hk : Continuous k) : CD fun a x => k a ⬝ᵥ x := by
  have hc : ∀ i, Continuous fun a => k a i := fun i => (continuous_apply i).comp hk
  have : ∀ i : Fin 4, CD fun (a : X) (x : EV 4) => k a i * x i := fun i =>
    ⟨fun a x => k a i • (ContinuousLinearMap.proj i : EV 4 →L[ℝ] ℝ), fun a x _ => ((ContinuousLinearMap.proj i : EV 4 →L[ℝ] ℝ).hasFDerivAt).const_smul (k a i),
      ((hc i).comp continuous_fst).continuousOn.smul continuousOn_const, (((hc i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)).continuousOn⟩
  exact CD.sum Finset.univ this

/-- the square of the negative part -/
theorem neg_sq (t : ℝ) : HasDerivAt (fun s : ℝ => (min s 0) ^ 2) (2 * min t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [min_eq_left h.le]
    have : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [min_eq_left (le_of_lt hs)]
  · subst h
    rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have z : Filter.Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
    refine squeeze_zero_norm (fun s => ?_) z
    rw [zero_add, min_self, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases eq_or_ne s 0 with q | q
    · simp [q]
    · rw [inv_mul_le_iff₀ (abs_pos.2 q), ← abs_mul]
      rcases le_total s 0 with r | r
      · rw [min_eq_left r]; exact le_of_eq (by congr 1; ring)
      · rw [min_eq_right r]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, abs_zero]; exact abs_nonneg _
  · rw [min_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [min_eq_right (le_of_lt hs)]; simp

theorem CD.neg2 {f : X → EV 4 → ℝ} (hf : CD f) : CD fun a x => (min (f a x) 0) ^ 2 := by
  obtain ⟨D, d1, d2, d3⟩ := hf
  have m : ContinuousOn (fun z : X × EV 4 => min (f z.1 z.2) 0) {z | z.2 ≠ 0} := (continuous_id.min continuous_const).comp_continuousOn d3
  exact ⟨fun a x => (2 * min (f a x) 0) • D a x, fun a x h => (neg_sq (f a x)).comp_hasFDerivAt x (d1 a x h), (continuousOn_const.mul m).smul d2, m.pow 2⟩

end

section

variable {S : Type} [TopologicalSpace S]

theorem Iso.zero {Ψ : S → EV 4 → EV 4} (h : Iso Ψ) (y : S) : Ψ y 0 = 0 := by simpa using h.hom y 0 0 le_rfl

theorem iso_id : Iso fun (_ : S) (x : EV 4) => x where
  hom _ _ _ _ := rfl
  ct := continuous_snd
  bij _ := Function.bijective_id
  df := ⟨fun _ _ => ContinuousLinearMap.id ℝ _, fun _ x _ => hasFDerivAt_id x, continuousOn_const⟩
  low := ⟨1, one_pos, fun _ _ _ => by rw [one_mul]⟩

/-- PRODUCTS -/
theorem iso_comp {Ψ Θ : S → EV 4 → EV 4} (h : Iso Ψ) (k : Iso Θ) : Iso fun y x => Θ y (Ψ y x) where
  hom y t x ht := by rw [h.hom y t x ht, k.hom y t _ ht]
  ct := k.ct.comp (continuous_fst.prodMk h.ct)
  bij y := (k.bij y).comp (h.bij y)
  df := by
    obtain ⟨D, d1, d2⟩ := h.df; obtain ⟨D', e1, e2⟩ := k.df
    have nz : ∀ y x, x ≠ 0 → Ψ y x ≠ 0 := fun y x hx q => hx ((h.bij y).1 (q.trans (h.zero y).symm))
    refine ⟨fun y x => (D' y (Ψ y x)).comp (D y x), fun y x hx => (e1 y _ (nz y x hx)).comp x (d1 y x hx), ?_⟩
    exact (e2.comp (f := fun z : S × EV 4 => (z.1, Ψ z.1 z.2)) (continuous_fst.prodMk h.ct).continuousOn fun z hz => nz z.1 z.2 hz).clm_comp d2
  low := by
    obtain ⟨n, n0, hn⟩ := h.low; obtain ⟨n', n0', hn'⟩ := k.low
    exact ⟨n' * n, mul_pos n0' n0, fun y x x' => by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (hn y x x') n0'.le).trans (hn' y _ _)⟩

theorem lip_of {E : EV 4 → EV 4} {D : EV 4 → (EV 4 →L[ℝ] EV 4)} (hom : ∀ (t : ℝ) x, 0 ≤ t → E (t • x) = t • E x) (d : ∀ x, x ≠ 0 → HasFDerivAt E (D x) x) (b : ∀ x, ‖x‖ = 1 → ‖D x‖ ≤ 1 / 2) (x x' : EV 4) :
    ‖E x - E x'‖ ≤ 1 / 2 * ‖x - x'‖ := by
  have b' : ∀ x, x ≠ 0 → ‖D x‖ ≤ 1 / 2 := fun x hx => by
    have n0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    set s := ‖x‖⁻¹ with hs
    have s0 : 0 < s := inv_pos.2 n0
    have u1 : ‖s • x‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg s0.le, hs, inv_mul_cancel₀ n0.ne']
    have u0 : s • x ≠ 0 := smul_ne_zero s0.ne' hx
    have h1 : HasFDerivAt (fun z => E (s • z)) ((D (s • x)).comp (s • ContinuousLinearMap.id ℝ (EV 4))) x := (d _ u0).comp x ((hasFDerivAt_id x).const_smul s)
    have h2 := h1.const_smul s⁻¹
    have h3 : (fun z => s⁻¹ • E (s • z)) = E := by funext z; rw [hom s z s0.le, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
    have h4 : HasFDerivAt E (s⁻¹ • (D (s • x)).comp (s • ContinuousLinearMap.id ℝ (EV 4))) x := by rw [← h3]; exact h2
    have h5 := (d x hx).unique h4
    have h6 : D x = D (s • x) := by
      rw [h5]; ext z i
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
    rw [h6]; exact b _ u1
  have seg : ∀ x x', (0 : EV 4) ∉ segment ℝ x' x → ‖E x - E x'‖ ≤ 1 / 2 * ‖x - x'‖ := fun x x' h =>
    (convex_segment x' x).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (d z fun q => h (q ▸ hz)).hasFDerivWithinAt) (fun z hz => b' z fun q => h (q ▸ hz)) (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  have E0 : E 0 = 0 := by simpa using hom 0 0 le_rfl
  have one : ∀ x, ‖E x‖ ≤ 1 / 2 * ‖x‖ := fun x => by
    rcases eq_or_ne x 0 with q | q
    · rw [q, E0]; simp
    · have h : (0 : EV 4) ∉ segment ℝ ((1 / 2 : ℝ) • x) x := by
        rintro ⟨a, b, a0, b0, ab, h⟩
        rw [smul_smul, ← add_smul] at h
        rcases smul_eq_zero.1 h with r | r
        · nlinarith
        · exact q r
      have := seg _ _ h
      rw [hom _ _ (by norm_num)] at this
      have e : ∀ z : EV 4, z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z := fun z => by module
      rw [e, e, norm_smul, norm_smul] at this
      norm_num at this ⊢; linarith
  by_cases h : (0 : EV 4) ∈ segment ℝ x' x
  · have := dist_add_dist_of_mem_segment h
    rw [dist_zero_right, dist_zero_left, dist_eq_norm, norm_sub_rev] at this
    calc _ ≤ ‖E x‖ + ‖E x'‖ := norm_sub_le _ _
      _ ≤ 1 / 2 * ‖x‖ + 1 / 2 * ‖x'‖ := add_le_add (one x) (one x')
      _ = _ := by rw [← this]; ring
  · exact seg _ _ h

/-- NEAR THE IDENTITY -/
theorem iso_near {E : S → EV 4 → EV 4} {D : S → EV 4 → (EV 4 →L[ℝ] EV 4)} (hom : ∀ y (t : ℝ) x, 0 ≤ t → E y (t • x) = t • E y x) (d : ∀ y x, x ≠ 0 → HasFDerivAt (E y) (D y x) x)
    (dc : ContinuousOn (fun z : S × EV 4 => D z.1 z.2) {z | z.2 ≠ 0}) (ec : ContinuousOn (fun z : S × EV 4 => E z.1 z.2) {z | z.2 ≠ 0}) (b : ∀ y x, ‖x‖ = 1 → ‖D y x‖ ≤ 1 / 2) : Iso fun y x => x + E y x := by
  have L := fun y => lip_of (hom y) (d y) (b y)
  have E0 : ∀ y, E y 0 = 0 := fun y => by simpa using hom y 0 0 le_rfl
  have lo : ∀ y x x', 1 / 2 * ‖x - x'‖ ≤ ‖(x + E y x) - (x' + E y x')‖ := fun y x x' => by
    have h1 := L y x x'
    have h2 : ‖x - x'‖ ≤ ‖(x + E y x) - (x' + E y x')‖ + ‖E y x - E y x'‖ := by
      have := norm_sub_le ((x + E y x) - (x' + E y x')) (E y x - E y x')
      rwa [show (x + E y x) - (x' + E y x') - (E y x - E y x') = x - x' by abel] at this
    linarith
  refine ⟨fun y t x ht => by rw [hom y t x ht, smul_add], continuous_snd.add ?_, fun y => ⟨fun x x' h => ?_, fun z => ?_⟩, ⟨fun y x => ContinuousLinearMap.id ℝ _ + D y x, fun y x hx => (hasFDerivAt_id x).add (d y x hx), continuousOn_const.add dc⟩, ⟨1 / 2, by norm_num, lo⟩⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨y, x⟩
    rcases eq_or_ne x 0 with q | q
    · subst q
      show Filter.Tendsto _ _ (𝓝 (E y 0))
      rw [E0]
      have z : Filter.Tendsto (fun z : S × EV 4 => 1 / 2 * ‖z.2‖) (𝓝 (y, 0)) (𝓝 0) := by
        have : Continuous fun z : S × EV 4 => 1 / 2 * ‖z.2‖ := by fun_prop
        simpa using this.tendsto (y, 0)
      refine squeeze_zero_norm (fun z => ?_) z
      have := L z.1 z.2 0; rwa [E0, sub_zero, sub_zero] at this
    · exact ec.continuousAt ((isOpen_ne.preimage continuous_snd).mem_nhds q)
  · have := lo y x x'
    rw [show (x + E y x) - (x' + E y x') = 0 from sub_eq_zero.2 h, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have K : ContractingWith (1 / 2) fun x => z - E y x := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]; simpa using L y x x'⟩
    refine ⟨ContractingWith.fixedPoint _ K, ?_⟩
    have := K.fixedPoint_isFixedPt
    have h : z - E y (ContractingWith.fixedPoint _ K) = ContractingWith.fixedPoint _ K := this
    exact (eq_sub_iff_add_eq.1 h.symm)

end

end PT4.Jq
