/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The identity of the 2-sphere is not null-homotopic.
(a) Logarithm: a continuous f /= 0 on the closed disc is exp L, L continuous: f(z) = f(0) times a finite product of the quotients f(t_(i+1) z)/f(t_i z), which are near 1 by uniform continuity.
(b) `hairy`: let w be a tangent field without a zero. On the upper half sphere u = (z, h), h = sqrt(1 - |z|^2), let f(z) = w' - w_3 z/(1 + h), on the lower one u = (z, -h) let g(z) = w' + w_3 z/(1 + h), where w' = w_1 + i w_2. If f(z) = 0, then 0 = w.u = w_3 (|z|^2/(1 + h) + h) = w_3, so w = 0; the same for g. On |z| = 1 both fields are at the same point, Re(w' conj z) = 0, and g = -z^2 conj f. With f = exp L, g = exp L' we get z^2 = exp(β(z)), β = L' - conj L - π i. Then β(e^(is)) - 2is is 2πi times an integer that is continuous in s, so constant; s = 0 and s = 2π give 4πi = 0.
(c) `sph_not`: divide H by its length: N. For large n the points N(k/n, u), N((k+1)/n, u) are near. Take v ⟂ N(0), v /= 0, and carry it by v -> v - (v.b)/(1 + a.b) (a + b), from a^⊥ to b^⊥; it has no kernel on a^⊥. The result is a tangent field without a zero.

Notes on the statements. No cited theorem.

=== STATEMENTS
* hairy, sph_not : The identity of the 2-sphere is not null-homotopic.
* sq_not : z^2 has no continuous logarithm on the circle that extends to the disc
-/

/-! # Facets joint only if: sphere

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Js

/-! ## Small steps -/
noncomputable def pt (n k : ℕ) : I := Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n)

theorem pt_zero (n : ℕ) : pt n 0 = 0 := by unfold pt; rw [Nat.cast_zero, zero_div]; exact Set.projIcc_left (zero_le_one' ℝ)

theorem pt_one {n : ℕ} (h : 0 < n) : pt n n = 1 := by unfold pt; rw [div_self (by positivity)]; exact Set.projIcc_right (zero_le_one' ℝ)

theorem steps {K E : Type} [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace E] {F : I × K → E} (hF : Continuous F) {ε : ℝ} (e0 : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ∀ k y, dist (F (pt n k, y)) (F (pt n (k + 1), y)) < ε := by
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hF) ε e0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt d0
  refine ⟨n + 1, Nat.succ_pos n, fun k y => hd ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  refine lt_of_le_of_lt ?_ hn
  have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul ((k : ℝ) / (n + 1 : ℕ)) (((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ))
  rw [NNReal.coe_one, one_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.dist_eq, ← sub_div, abs_div]; push_cast
  rw [show (k : ℝ) - (k + 1) = -1 by ring, abs_neg, abs_one, abs_of_pos (by positivity)]

/-! ## The logarithm on the disc -/
abbrev Dsk : Type := {z : ℂ // ‖z‖ ≤ 1}

instance : CompactSpace Dsk := by
  have : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext z; simp
  exact isCompact_iff_compactSpace.1 (this ▸ isCompact_closedBall (0 : ℂ) 1)

theorem dsk_log {f : Dsk → ℂ} (hf : Continuous f) (f0 : ∀ z, f z ≠ 0) : ∃ L : Dsk → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = f z := by
  let F : I × Dsk → ℂ := fun x => f ⟨(x.1.1 : ℂ) * x.2.1, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg x.1.2.1]; exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans x.2.2⟩
  have hF : Continuous F := hf.comp (Continuous.subtype_mk ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)) _)
  have F0 : ∀ x, F x ≠ 0 := fun x => f0 _
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ ‖F x‖ := by
    obtain ⟨x0, -, h⟩ := isCompact_univ.exists_isMinOn (⟨(0, ⟨0, by simp⟩), trivial⟩ : (Set.univ : Set (I × Dsk)).Nonempty) hF.norm.continuousOn
    exact ⟨‖F x0‖, norm_pos_iff.2 (F0 _), fun x => h (Set.mem_univ x)⟩
  obtain ⟨n, n0, hn⟩ := steps hF m0
  let q : ℕ → Dsk → ℂ := fun k z => F (pt n (k + 1), z) / F (pt n k, z)
  have cF : ∀ k, Continuous fun z => F (pt n k, z) := fun k => hF.comp (continuous_const.prodMk continuous_id)
  have qs : ∀ k z, q k z ∈ Complex.slitPlane := fun k z => by
    have h : ‖q k z - 1‖ < 1 := by
      have e : q k z - 1 = (F (pt n (k + 1), z) - F (pt n k, z)) / F (pt n k, z) := by simp only [q]; field_simp [F0 (pt n k, z)]
      rw [e, norm_div, div_lt_one (norm_pos_iff.2 (F0 _)), ← dist_eq_norm, dist_comm]
      exact (hn k z).trans_le (hm _)
    refine .inl ?_
    have := (Complex.abs_re_le_norm (q k z - 1)).trans_lt h
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_lt.1 this).1]
  let L : ℕ → Dsk → ℂ := fun k z => Complex.log (f ⟨0, by simp⟩) + ∑ i ∈ Finset.range k, Complex.log (q i z)
  have Lc : ∀ k, Continuous (L k) := fun k => continuous_const.add (continuous_finsetSum _ fun i _ => ((cF (i + 1)).div (cF i) fun z => F0 _).clog (qs i))
  have key : ∀ k z, Complex.exp (L k z) = F (pt n k, z) := fun k z => by
    induction k with
    | zero =>
      simp only [L, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [Complex.exp_log (f0 _), pt_zero]
      simp only [F]; congr 1; exact Subtype.ext (by simp)
    | succ k ih =>
      have : L (k + 1) z = L k z + Complex.log (q k z) := by simp only [L, Finset.sum_range_succ]; ring
      rw [this, Complex.exp_add, ih, Complex.exp_log (Complex.slitPlane_ne_zero (qs k z))]
      simp only [q]; rw [mul_div_cancel₀ _ (F0 _)]
  refine ⟨L n, Lc n, fun z => ?_⟩
  rw [key, pt_one n0]
  simp only [F]; congr 1; exact Subtype.ext (by simp)

/-- z^2 has no continuous logarithm on the circle that extends to the disc -/
theorem sq_not {β : Dsk → ℂ} (hβ : Continuous β) (h : ∀ z : Dsk, ‖z.1‖ = 1 → Complex.exp (β z) = z.1 ^ 2) : False := by
  let e : ℝ → Dsk := fun s => ⟨Complex.exp (s * Complex.I), (Complex.norm_exp_ofReal_mul_I s).le⟩
  have ec : Continuous e := Continuous.subtype_mk (by fun_prop) _
  have ex : ∀ s, ∃ n : ℤ, β (e s) - 2 * (s * Complex.I) = n * (2 * Real.pi * Complex.I) := fun s => by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [Complex.exp_sub, h (e s) (Complex.norm_exp_ofReal_mul_I s), two_mul, Complex.exp_add, ← sq]
    exact div_self (pow_ne_zero _ (Complex.exp_ne_zero _))
  choose n hn using ex
  have p0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have nc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : (Int.cast ∘ n : ℝ → ℝ) = fun s => ((β (e s) - 2 * (s * Complex.I)) / (2 * Real.pi * Complex.I)).re := funext fun s => by
      rw [hn, mul_div_cancel_right₀ _ p0]; simp
    rw [this]
    exact Complex.continuous_re.comp (((hβ.comp ec).sub (by fun_prop)).div_const _)
  have a := hn 0; have b := hn (2 * Real.pi)
  rw [PreconnectedSpace.constant inferInstance nc (x := 2 * Real.pi) (y := 0), ← a] at b
  have e2 : e (2 * Real.pi) = e 0 := Subtype.ext (by simp only [e]; push_cast; rw [Complex.exp_two_pi_mul_I]; simp)
  rw [e2] at b
  push_cast at b
  refine p0 ?_
  linear_combination -(1 / 2 : ℂ) * b

/-! ## The sphere -/
abbrev Sph : Type := {u : Fin 3 → ℝ // u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1}

instance : CompactSpace Sph := by
  refine isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) fun u hu => ?_)
  have hu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := hu
  intro i _
  have : u i * u i ≤ 1 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  exact ⟨by nlinarith, by nlinarith⟩

noncomputable def hh (z : Dsk) : ℝ := Real.sqrt (1 - ‖z.1‖ ^ 2)

theorem hh_nn (z : Dsk) : 0 ≤ hh z := Real.sqrt_nonneg _

theorem hh_sq (z : Dsk) : hh z * hh z = 1 - (z.1.re * z.1.re + z.1.im * z.1.im) := by
  unfold hh; rw [Real.mul_self_sqrt, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have := z.2; have := norm_nonneg z.1; nlinarith

theorem hh_c : Continuous hh := (continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt

/-- HAIRY BALL: a continuous tangent field on S^2 has a zero -/
theorem hairy {w : Sph → Fin 3 → ℝ} (hw : Continuous w) (tg : ∀ u, w u 0 * u.1 0 + w u 1 * u.1 1 + w u 2 * u.1 2 = 0) (w0 : ∀ u, w u ≠ 0) : False := by
  let Pp : Dsk → Sph := fun z => ⟨![z.1.re, z.1.im, hh z], by show z.1.re * z.1.re + z.1.im * z.1.im + hh z * hh z = 1; rw [hh_sq]; ring⟩
  let Pm : Dsk → Sph := fun z => ⟨![z.1.re, z.1.im, -hh z], by show z.1.re * z.1.re + z.1.im * z.1.im + -hh z * -hh z = 1; rw [neg_mul_neg, hh_sq]; ring⟩
  have re : Continuous fun z : Dsk => z.1.re := Complex.continuous_re.comp continuous_subtype_val
  have im : Continuous fun z : Dsk => z.1.im := Complex.continuous_im.comp continuous_subtype_val
  have cp : Continuous Pp := Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [re, im, hh_c]) _
  have cm : Continuous Pm := Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [re, im, hh_c.neg]) _
  let W : Sph → ℂ := fun u => ⟨w u 0, w u 1⟩
  have cW : Continuous W := by
    have : W = fun u => (w u 0 : ℂ) + (w u 1 : ℂ) * Complex.I := funext fun u => (Complex.mk_eq_add_mul_I _ _)
    rw [this]
    exact (Complex.continuous_ofReal.comp ((continuous_apply 0).comp hw)).add ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hw)).mul continuous_const)
  have c2 : Continuous fun u => (w u 2 : ℂ) := Complex.continuous_ofReal.comp ((continuous_apply 2).comp hw)
  have hp : ∀ z, (0 : ℝ) < 1 + hh z := fun z => by have := hh_nn z; linarith
  let r : Dsk → ℂ := fun z => z.1 * (((1 + hh z)⁻¹ : ℝ) : ℂ)
  have cr : Continuous r := continuous_subtype_val.mul (Complex.continuous_ofReal.comp ((continuous_const.add hh_c).inv₀ fun z => (hp z).ne'))
  let f : Dsk → ℂ := fun z => W (Pp z) - w (Pp z) 2 * r z
  let g : Dsk → ℂ := fun z => W (Pm z) + w (Pm z) 2 * r z
  have cf : Continuous f := (cW.comp cp).sub ((c2.comp cp).mul cr)
  have cg : Continuous g := (cW.comp cm).add ((c2.comp cm).mul cr)
  have rre : ∀ z, (r z).re = z.1.re * (1 + hh z)⁻¹ := fun z => by simp only [r]; rw [Complex.re_mul_ofReal]
  have rim : ∀ z, (r z).im = z.1.im * (1 + hh z)⁻¹ := fun z => by simp only [r]; rw [Complex.im_mul_ofReal]
  have zer : ∀ (u : Sph) (s : ℝ), w u 2 = 0 → W u = (s * w u 2 : ℝ) • (0 : ℂ) → False := fun u s h2 h => w0 u (by
    rw [smul_zero] at h
    have a := congrArg Complex.re h; have b := congrArg Complex.im h
    funext i; fin_cases i; exacts [a, b, h2])
  have f0 : ∀ z, f z ≠ 0 := fun z q => by
    have a := congrArg Complex.re q; have b := congrArg Complex.im q
    simp only [f, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, rre, rim, Complex.zero_re, Complex.zero_im] at a b
    have a : w (Pp z) 0 - w (Pp z) 2 * (z.1.re * (1 + hh z)⁻¹) = 0 := a
    have b : w (Pp z) 1 - w (Pp z) 2 * (z.1.im * (1 + hh z)⁻¹) = 0 := b
    have t : w (Pp z) 0 * z.1.re + w (Pp z) 1 * z.1.im + w (Pp z) 2 * hh z = 0 := tg (Pp z)
    have i := mul_inv_cancel₀ (hp z).ne'
    have w2 : w (Pp z) 2 = 0 := by
      have s := hh_sq z
      linear_combination t - z.1.re * a - z.1.im * b - w (Pp z) 2 * (1 + hh z)⁻¹ * s + (- w (Pp z) 2 + w (Pp z) 2 * hh z) * i
    rw [w2] at a b
    refine w0 (Pp z) (funext fun i => ?_)
    fin_cases i
    · simpa using a
    · simpa using b
    · exact w2
  have g0 : ∀ z, g z ≠ 0 := fun z q => by
    have a := congrArg Complex.re q; have b := congrArg Complex.im q
    simp only [g, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, rre, rim, Complex.zero_re, Complex.zero_im] at a b
    have a : w (Pm z) 0 + w (Pm z) 2 * (z.1.re * (1 + hh z)⁻¹) = 0 := a
    have b : w (Pm z) 1 + w (Pm z) 2 * (z.1.im * (1 + hh z)⁻¹) = 0 := b
    have t : w (Pm z) 0 * z.1.re + w (Pm z) 1 * z.1.im + w (Pm z) 2 * -hh z = 0 := tg (Pm z)
    have i := mul_inv_cancel₀ (hp z).ne'
    have w2 : w (Pm z) 2 = 0 := by
      have s := hh_sq z
      linear_combination -t + z.1.re * a + z.1.im * b - w (Pm z) 2 * (1 + hh z)⁻¹ * s + (- w (Pm z) 2 + w (Pm z) 2 * hh z) * i
    rw [w2] at a b
    refine w0 (Pm z) (funext fun i => ?_)
    fin_cases i
    · simpa using a
    · simpa using b
    · exact w2
  obtain ⟨L, Lc, hL⟩ := dsk_log cf f0
  obtain ⟨L', Lc', hL'⟩ := dsk_log cg g0
  refine sq_not (β := fun z => L' z - (starRingEnd ℂ) (L z) - Real.pi * Complex.I) ((Lc'.sub (Complex.continuous_conj.comp Lc)).sub continuous_const) fun z hz => ?_
  have h0 : hh z = 0 := by unfold hh; rw [hz]; norm_num
  have PP : Pm z = Pp z := Subtype.ext (by simp only [Pm, Pp, h0, neg_zero])
  have rz : r z = z.1 := by simp only [r, h0]; norm_num
  have zz : z.1 * (starRingEnd ℂ) z.1 = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have t : w (Pp z) 0 * z.1.re + w (Pp z) 1 * z.1.im + w (Pp z) 2 * hh z = 0 := tg (Pp z)
  have wz : W (Pp z) * (starRingEnd ℂ) z.1 + (starRingEnd ℂ) (W (Pp z)) * z.1 = 0 := by
    rw [h0, mul_zero, add_zero] at t
    apply Complex.ext
    · simp [W]; linarith
    · simp [W]; ring
  have rel : g z = -(z.1 ^ 2) * (starRingEnd ℂ) (f z) := by
    simp only [g, f, PP, rz, map_sub, map_mul, Complex.conj_ofReal]
    linear_combination z.1 * wz - (W (Pp z) + w (Pp z) 2 * z.1) * zz
  rw [Complex.exp_sub, Complex.exp_sub, hL', Complex.exp_conj, hL, Complex.exp_pi_mul_I, rel]
  have : (starRingEnd ℂ) (f z) ≠ 0 := (map_ne_zero _).2 (f0 z)
  field_simp

/-! ## The homotopy -/
def dt (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem dt_c {X : Type} [TopologicalSpace X] {a b : X → Fin 3 → ℝ} (ha : Continuous a) (hb : Continuous b) : Continuous fun x => dt (a x) (b x) := by
  unfold dt; fun_prop

theorem dt_pos {a : Fin 3 → ℝ} (h : a ≠ 0) : 0 < dt a a := by
  by_contra q; push Not at q
  have : ∀ i, a i = 0 := fun i => by
    have := mul_self_nonneg (a 0); have := mul_self_nonneg (a 1); have := mul_self_nonneg (a 2)
    unfold dt at q
    refine mul_self_eq_zero.1 ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  exact h (funext this)

/-- the carrier from a^⊥ to b^⊥ -/
noncomputable def cy (a b v : Fin 3 → ℝ) : Fin 3 → ℝ := v - (dt v b / (1 + dt a b)) • (a + b)

theorem cy_ok {a b v : Fin 3 → ℝ} (ha : dt a a = 1) (hb : dt b b = 1) (h : 1 + dt a b ≠ 0) (hv : dt v a = 0) (v0 : v ≠ 0) : dt (cy a b v) b = 0 ∧ cy a b v ≠ 0 := by
  have e : dt v b / (1 + dt a b) * (1 + dt a b) = dt v b := div_mul_cancel₀ _ h
  constructor
  · have : dt (cy a b v) b = dt v b - dt v b / (1 + dt a b) * (dt a b + dt b b) := by simp [cy, dt]; ring
    rw [this, hb]; linarith
  · intro q
    have : dt (cy a b v) a = dt v a - dt v b / (1 + dt a b) * (dt a a + dt a b) := by simp [cy, dt]; ring
    rw [q, hv, ha, e] at this
    have z : dt v b = 0 := by have o : dt (0 : Fin 3 → ℝ) a = 0 := by simp [dt]
                              rw [o] at this; linarith
    unfold cy at q; rw [z, zero_div, zero_smul, sub_zero] at q
    exact v0 q

/-- THE IDENTITY OF S^2 IS NOT NULL-HOMOTOPIC in R^3 without 0 -/
theorem sph_not {H : I × Sph → Fin 3 → ℝ} (hH : Continuous H) (H0 : ∀ x, H x ≠ 0) {c : Fin 3 → ℝ} (h0 : ∀ u, H (0, u) = c) (h1 : ∀ u : Sph, H (1, u) = u.1) : False := by
  let N : I × Sph → Fin 3 → ℝ := fun x => (Real.sqrt (dt (H x) (H x)))⁻¹ • H x
  have sp : ∀ x, 0 < Real.sqrt (dt (H x) (H x)) := fun x => Real.sqrt_pos.2 (dt_pos (H0 x))
  have cN : Continuous N := ((dt_c hH hH).sqrt.inv₀ fun x => (sp x).ne').smul hH
  have N1 : ∀ x, dt (N x) (N x) = 1 := fun x => by
    have e : dt (N x) (N x) = (Real.sqrt (dt (H x) (H x)))⁻¹ * (Real.sqrt (dt (H x) (H x)))⁻¹ * dt (H x) (H x) := by simp [N, dt]; ring
    have s := Real.mul_self_sqrt (dt_pos (H0 x)).le
    have i := (sp x).ne'
    rw [e]; nth_rewrite 3 [← s]; field_simp
  obtain ⟨n, n0, hn⟩ := steps cN (ε := 1) one_pos
  have near : ∀ k u, 1 + dt (N (pt n k, u)) (N (pt n (k + 1), u)) ≠ 0 := fun k u q => by
    have a := N1 (pt n k, u); have b := N1 (pt n (k + 1), u)
    have d := hn k u
    set x := N (pt n k, u); set y := N (pt n (k + 1), u)
    have di : ∀ i, |x i - y i| < 1 := fun i => (dist_le_pi_dist x y i).trans_lt d
    have sq : ∀ i, (x i - y i) * (x i - y i) < 1 := fun i => by have := abs_lt.1 (di i); nlinarith [this.1, this.2]
    have := sq 0; have := sq 1; have := sq 2
    unfold dt at a b q
    nlinarith
  obtain ⟨e, e0, ec⟩ : ∃ e : Fin 3 → ℝ, e ≠ 0 ∧ dt e c = 0 := by
    by_cases q : c 0 = 0
    · exact ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0), by simp [dt, q]⟩
    · exact ⟨![-c 1, c 0, 0], fun h => q (congrFun h 1), by simp [dt]; ring⟩
  let v : ℕ → Sph → Fin 3 → ℝ := fun k => Nat.rec (fun _ => e) (fun k w u => cy (N (pt n k, u)) (N (pt n (k + 1), u)) (w u)) k
  have vs : ∀ k u, v (k + 1) u = cy (N (pt n k, u)) (N (pt n (k + 1), u)) (v k u) := fun _ _ => rfl
  have cNk : ∀ k, Continuous fun u => N (pt n k, u) := fun k => cN.comp (continuous_const.prodMk continuous_id)
  have key : ∀ k, Continuous (v k) ∧ ∀ u, dt (v k u) (N (pt n k, u)) = 0 ∧ v k u ≠ 0 := fun k => by
    induction k with
    | zero =>
      refine ⟨continuous_const, fun u => ⟨?_, e0⟩⟩
      show dt e (N (pt n 0, u)) = 0
      have : dt e (N (pt n 0, u)) = (Real.sqrt (dt (H (0, u)) (H (0, u))))⁻¹ * dt e (H (0, u)) := by rw [pt_zero]; simp [N, dt]; ring
      rw [this, h0, ec, mul_zero]
    | succ k ih =>
      refine ⟨?_, fun u => ?_⟩
      · show Continuous fun u => cy (N (pt n k, u)) (N (pt n (k + 1), u)) (v k u)
        exact ih.1.sub (((dt_c ih.1 (cNk _)).div (continuous_const.add (dt_c (cNk _) (cNk _))) fun u => near k u).smul ((cNk _).add (cNk _)))
      · rw [vs]; exact cy_ok (N1 _) (N1 _) (near k u) (ih.2 u).1 (ih.2 u).2
  refine hairy (key n).1 (fun u => ?_) fun u => ((key n).2 u).2
  have a := ((key n).2 u).1
  have : N (pt n n, u) = u.1 := by
    have o : dt u.1 u.1 = 1 := u.2
    rw [pt_one n0]; simp only [N, h1]; rw [o, Real.sqrt_one, inv_one, one_smul]
  rwa [this] at a

end PT4.Js
