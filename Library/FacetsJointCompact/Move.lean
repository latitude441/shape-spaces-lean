/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.MovePath

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Move` IS PROVED.
Write P = P_j(1, y), e = (1,0,0,0), w_v = P^-1 p_v - e. The first coordinate of w_v is 0, because phi_j is 1 on c_j and p_v and 0 on the frame. D(s) = diag(1, s, s, s). So Q D(s) P^-1 takes c + t (p_v - c) to Q (e + s t w_v) (`act`).
(1) `small`: there is s0 > 0 such that for 0 <= s <= s0 the cones of the vectors P_j(q, y)(e + s w_v) meet only in 0. If they meet, then P_i((1-k) e + s u) = P_j(k e + s u') with 0 <= k <= 1 and |u|, |u'| <= B. For s = 0 this is (1-k) P_i e = k P_j e: not possible, because P_i e, P_j e are not 0 and not on one ray. The set of (q, y, k, u, u') is compact.
(2) `grow`: there is 0 < t <= 1 such that phi_i < 1 on c_j + s (p_v - c_j) for 0 <= s <= 1 + t, i ≠ j: compactness at s = 1 + t, and phi_i(c_j) < 1. So on the cone j phi_j >= phi_i, with equality only at 0; two cones meet only in 0.
(3) r1 = min(1, s0/2), s = (1 + t) r. `path_iso` for N_j(q, y) = P_j(q, y) D(s) P^-1, then for N_j(q, y) = P D(s + q (1 + t - s)) P^-1; the composition is G = P D(1 + t) P^-1 (P_j(1, y0) D(s) P^-1)^-1 on the cones of the copies. G takes c_j(y0) to c_j(y) and P_j(1, y0)(e + r w_v) to P (e + w_v) = p_v.

Notes on the statements. `Move`, `Cfg`, `Hom4`, `Iso`, `sm`, `InC` are used with no change. S empty and J empty are allowed. The number t does not depend on r.

=== STATEMENTS
* of_forms : The point of a cone, from the forms
* small : (1) SMALL CONES along the path meet only in 0
* apart : The cones of the bodies with a factor up to 1 + τ meet only in 0
-/

/-! # Facets joint compact: move

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval Topology

/-- the factor s in the directions of the frame -/
def ds (s : ℝ) : M4 := diagonal ![1, s, s, s]

def e1 : EV 4 := Pi.single 0 1

theorem ds_det (s : ℝ) (h : 0 < s) : (ds s).det ≠ 0 := by rw [ds, det_diagonal]; simp [Fin.prod_univ_four, h.ne']

theorem ds_mul (s t : ℝ) (w : EV 4) (h : w 0 = 0) : ds s *ᵥ (e1 + t • w) = e1 + (s * t) • w := by
  funext k; rw [ds, mulVec_diagonal]; fin_cases k <;> simp [e1, h] <;> ring

theorem act {P : M4} (hP : P.det ≠ 0) (Q : M4) (s t : ℝ) (p : EV 4) (h : (P⁻¹ *ᵥ p) 0 = 1) :
    (Q * ds s * P⁻¹) *ᵥ (P *ᵥ e1 + t • (p - P *ᵥ e1)) = Q *ᵥ (e1 + (s * t) • (P⁻¹ *ᵥ p - e1)) := by
  have i : P⁻¹ *ᵥ (P *ᵥ e1) = e1 := by rw [mulVec_mulVec, nonsing_inv_mul _ hP.isUnit, one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul, mulVec_sub, i, ds_mul _ _ _ (by simp [h, e1])]

theorem back {P : M4} (hP : P.det ≠ 0) (p : EV 4) (t : ℝ) : P *ᵥ (e1 + t • (P⁻¹ *ᵥ p - e1)) = P *ᵥ e1 + t • (p - P *ᵥ e1) := by
  rw [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ hP.isUnit, one_mulVec]

theorem all_zero {V : Type} [Fintype V] {b t : V → ℝ} (hb : ∀ v, 0 ≤ b v) (ht : ∀ v, 0 < t v) (h : ∑ v, b v * t v ≤ 0) : ∀ v, b v = 0 := fun v => by
  have h0 : ∀ v ∈ Finset.univ, 0 ≤ b v * t v := fun v _ => mul_nonneg (hb v) (ht v).le
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h (Finset.sum_nonneg h0)) v (Finset.mem_univ v)
  exact (mul_eq_zero.1 this).resolve_right (ht v).ne'

section

variable {S : Type} [TopologicalSpace S] [CompactSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4} {P : J → I × S → M4} {y0 : S}

/-- the vertex in the coordinates of the frame -/
noncomputable def wv (p : S → ∀ j, U j → EV 4) (P : J → I × S → M4) (y : S) (j : J) (v : U j) : EV 4 := (P j (1, y))⁻¹ *ᵥ p y j v - e1

theorem Hom4.pc (N : Hom4 p φ c P y0) (j : J) (y : S) : P j (1, y) *ᵥ e1 = c j y := by
  rw [e1, mulVec_single_one]; funext a; exact N.c1 j y a

theorem Hom4.cont (N : Hom4 p φ c P y0) (j : J) : Continuous (P j) := continuous_matrix (N.ct j)

theorem fst_one (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) (y : S) (j : J) (v : U j) : ((P j (1, y))⁻¹ *ᵥ p y j v) 0 = 1 := by
  set W := (P j (1, y))⁻¹ *ᵥ p y j v with hW
  have h : P j (1, y) *ᵥ W = p y j v := by rw [hW, mulVec_mulVec, mul_nonsing_inv _ (N.dt j _).isUnit, one_mulVec]
  have h1 := C.one y j v
  rw [← h, dotProduct_mulVec, dotProduct, Fin.sum_univ_succ] at h1
  have z : ∀ k : Fin 3, (φ j y ᵥ* P j (1, y)) k.succ = 0 := fun k => N.fr j y k
  have o : (φ j y ᵥ* P j (1, y)) 0 = 1 := by
    have := C.oc y j; rw [← N.pc j y, dotProduct_mulVec, e1, dotProduct_single_one] at this; exact this
  simpa [z, o] using h1

theorem pcv (C : Cfg p m Z φ a c) (j : J) (v : U j) : Continuous fun y => p y j v := continuous_pi fun k => (C.fam j).xr v k

theorem wcv (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) (j : J) (v : U j) : Continuous fun y => wv p P y j v := by
  have h : Continuous fun y : S => P j (1, y) := (N.cont j).comp (by fun_prop)
  exact ((inv_cont h fun y => N.dt j _).matrix_mulVec (pcv C j v)).sub continuous_const

/-- the point of a cone, from the forms -/
theorem of_forms (C : Cfg p m Z φ a c) {M : M4} (hM : M.det ≠ 0) (y : S) (j : J) (x : EV 4) (h : ∀ A, 0 ≤ m y j A ⬝ᵥ (M⁻¹ *ᵥ x)) : ∃ b : U j → ℝ, (∀ v, 0 ≤ b v) ∧ x = ∑ v, b v • (M *ᵥ p y j v) := by
  obtain ⟨b, b0, hb⟩ := ((C.fam j).pol y).comp _ h
  refine ⟨b, b0, ?_⟩
  have : M *ᵥ (M⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ hM.isUnit, one_mulVec]
  rw [← this, hb, mulVec_sum]
  exact Finset.sum_congr rfl fun v _ => mulVec_smul _ _ _

/-- (1) SMALL CONES along the path meet only in 0 -/
theorem small (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) : ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, 0 ≤ s → s ≤ s0 → ∀ (z : I × S) (i j : J), i ≠ j → ∀ (b : U i → ℝ) (b' : U j → ℝ), (∀ v, 0 ≤ b v) → (∀ v, 0 ≤ b' v) →
    ∑ v, b v • (P i z *ᵥ (e1 + s • wv p P z.2 i v)) = ∑ v, b' v • (P j z *ᵥ (e1 + s • wv p P z.2 j v)) → ∑ v, b v • (P i z *ᵥ (e1 + s • wv p P z.2 i v)) = 0 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y j v, ‖wv p P y j v‖ ≤ B := by
    have : Continuous fun y => ∑ j, ∑ v, ‖wv p P y j v‖ := by
      have w := wcv C N; fun_prop
    obtain ⟨B, h⟩ := isCompact_univ.exists_bound_of_continuousOn this.continuousOn
    refine ⟨B, fun y j v => le_trans ?_ ((le_abs_self _).trans (h y trivial))⟩
    exact (Finset.single_le_sum (f := fun v => ‖wv p P y j v‖) (fun v _ => norm_nonneg _) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun j => ∑ v, ‖wv p P y j v‖) (fun j _ => Finset.sum_nonneg fun v _ => norm_nonneg _) (Finset.mem_univ j))
  have ne0 : ∀ j x, P j x *ᵥ e1 ≠ 0 := fun j x h => by
    have := congrArg ((P j x)⁻¹ *ᵥ ·) h
    simp only [mulVec_mulVec, nonsing_inv_mul _ (N.dt j x).isUnit, one_mulVec, mulVec_zero] at this
    have := congrFun this 0; simp [e1] at this
  let K : Set ((I × S) × I × EV 4 × EV 4) := Set.univ ×ˢ Set.univ ×ˢ Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have ev : ∀ i j, i ≠ j → ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ K, P i z.1 *ᵥ ((1 - (z.2.1 : ℝ)) • e1 + s • z.2.2.1) ≠ P j z.1 *ᵥ ((z.2.1 : ℝ) • e1 + s • z.2.2.2) := fun i j ij => by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have c1 : Continuous fun x : ℝ × ((I × S) × I × EV 4 × EV 4) => P i x.2.1 *ᵥ ((1 - (x.2.2.1 : ℝ)) • e1 + x.1 • x.2.2.2.1) :=
      ((N.cont i).comp (by fun_prop)).matrix_mulVec (by fun_prop)
    have c2 : Continuous fun x : ℝ × ((I × S) × I × EV 4 × EV 4) => P j x.2.1 *ᵥ ((x.2.2.1 : ℝ) • e1 + x.1 • x.2.2.2.2) :=
      ((N.cont j).comp (by fun_prop)).matrix_mulVec (by fun_prop)
    refine (isOpen_ne_fun c1 c2).mem_nhds ?_
    show P i z.1 *ᵥ ((1 - (z.2.1 : ℝ)) • e1 + (0 : ℝ) • z.2.2.1) ≠ P j z.1 *ᵥ ((z.2.1 : ℝ) • e1 + (0 : ℝ) • z.2.2.2)
    rw [zero_smul, zero_smul, add_zero, add_zero, mulVec_smul, mulVec_smul]
    intro h
    have k0 := z.2.1.2.1; have k1 := z.2.1.2.2
    rcases k1.eq_or_lt with q | q
    · rw [q, sub_self, zero_smul, one_smul] at h; exact ne0 _ _ h.symm
    rcases k0.eq_or_lt with r | r
    · rw [← r, sub_zero, zero_smul, one_smul] at h; exact ne0 _ _ h
    · have d : 0 < 1 - (z.2.1 : ℝ) := by linarith
      refine N.ray z.1 i j ij ((1 - (z.2.1 : ℝ))⁻¹ * z.2.1) (mul_pos (inv_pos.2 d) r) ?_
      have := congrArg ((1 - (z.2.1 : ℝ))⁻¹ • ·) h
      simp only [smul_smul, inv_mul_cancel₀ d.ne', one_smul] at this
      simp only [e1, mulVec_single_one] at this
      exact this
  have ev' : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j, i ≠ j → ∀ z ∈ K, P i z.1 *ᵥ ((1 - (z.2.1 : ℝ)) • e1 + s • z.2.2.1) ≠ P j z.1 *ᵥ ((z.2.1 : ℝ) • e1 + s • z.2.2.2) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases ij : i = j
      · exact Filter.Eventually.of_forall fun s h => absurd ij h
      · filter_upwards [ev i j ij] with s hs _ using hs
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev'
  refine ⟨ε / 2, half_pos ε0, fun s s0 s1 z i j ij b b' hb hb' h => ?_⟩
  have key := hε (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg s0]; linarith) i j ij
  have ex : ∀ (j : J) (b : U j → ℝ), ∑ v, b v • (P j z *ᵥ (e1 + s • wv p P z.2 j v)) = P j z *ᵥ ((∑ v, b v) • e1 + s • ∑ v, b v • wv p P z.2 j v) := fun j b => by
    rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib, mulVec_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mulVec_smul, smul_add, smul_comm s]
  have nb : ∀ (j : J) (b : U j → ℝ), (∀ v, 0 ≤ b v) → ‖∑ v, b v • wv p P z.2 j v‖ ≤ (∑ v, b v) * B := fun j b hb => by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun v _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hb v)]; exact mul_le_mul_of_nonneg_left (hB _ _ _) (hb v)
  have s1 : 0 ≤ ∑ v, b v := Finset.sum_nonneg fun v _ => hb v
  have s2 : 0 ≤ ∑ v, b' v := Finset.sum_nonneg fun v _ => hb' v
  rcases s1.eq_or_lt with q | q
  · have : ∀ v, b v = 0 := fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hb v).1 q.symm v (Finset.mem_univ v)
    simp [this]
  · exfalso
    have B0 : 0 ≤ B := by
      have := (norm_nonneg _).trans (nb i b hb); exact nonneg_of_mul_nonneg_right this q
    set T := (∑ v, b v) + ∑ v, b' v with hT
    have T0 : 0 < T := by linarith
    have ti : T⁻¹ * T = 1 := inv_mul_cancel₀ T0.ne'
    have small : ∀ (j : J) (b : U j → ℝ), (∀ v, 0 ≤ b v) → (∑ v, b v) ≤ T → T⁻¹ • ∑ v, b v • wv p P z.2 j v ∈ Metric.closedBall (0 : EV 4) B := fun j b hb hl => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 T0).le, inv_mul_le_iff₀ T0]
      exact (nb j b hb).trans (mul_le_mul_of_nonneg_right hl B0)
    have l0 : 0 ≤ T⁻¹ * ∑ v, b' v := mul_nonneg (inv_pos.2 T0).le s2
    have l1 : T⁻¹ * ∑ v, b' v ≤ 1 := by rw [← ti]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 T0).le
    refine key (z, ⟨T⁻¹ * ∑ v, b' v, l0, l1⟩, T⁻¹ • ∑ v, b v • wv p P z.2 i v, T⁻¹ • ∑ v, b' v • wv p P z.2 j v) ⟨trivial, trivial, small i b hb (by linarith), small j b' hb' (by linarith)⟩ ?_
    show P i z *ᵥ ((1 - T⁻¹ * ∑ v, b' v) • e1 + s • T⁻¹ • ∑ v, b v • wv p P z.2 i v) = P j z *ᵥ ((T⁻¹ * ∑ v, b' v) • e1 + s • T⁻¹ • ∑ v, b' v • wv p P z.2 j v)
    have e : 1 - T⁻¹ * ∑ v, b' v = T⁻¹ * ∑ v, b v := by rw [← ti, hT]; ring
    rw [e, mul_smul, mul_smul, smul_comm s, smul_comm s, ← smul_add, ← smul_add, mulVec_smul, mulVec_smul, ← ex, ← ex, h]

theorem lt_ctr (C : Cfg p m Z φ a c) (y : S) (i j : J) (ij : i ≠ j) : φ i y ⬝ᵥ c j y < 1 := by
  obtain ⟨b, b0, hb⟩ := C.inC y j
  have h1 := C.oc y j
  rw [hb, dotProduct_sum] at h1
  simp only [dotProduct_smul, C.one, smul_eq_mul, mul_one] at h1
  by_contra q; push Not at q
  have : ∑ v, b v * (1 - φ i y ⬝ᵥ p y j v) ≤ 0 := by
    have e : ∑ v, b v * (1 - φ i y ⬝ᵥ p y j v) = 1 - φ i y ⬝ᵥ c j y := by
      conv_rhs => rw [hb, dotProduct_sum, ← h1]
      simp only [dotProduct_smul, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [e]; linarith
  have z := all_zero b0 (fun v => by linarith [C.lt y i j ij v]) this
  simp [z] at h1

/-- (2) THE GROWTH -/
theorem grow (C : Cfg p m Z φ a c) : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ s, 0 ≤ s → s ≤ 1 + τ → ∀ y i j, i ≠ j → ∀ v, φ i y ⬝ᵥ (c j y + s • (p y j v - c j y)) < 1 := by
  classical
  have fc : ∀ i, Continuous fun y => φ i y := fun i => continuous_pi (C.fc i)
  have cc : ∀ i, Continuous fun y => c i y := fun i => continuous_pi (C.cc i)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → ∀ v, ∀ y ∈ (Set.univ : Set S), φ i y ⬝ᵥ (c j y + (1 + t) • (p y j v - c j y)) < 1 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases ij : i = j
    · exact Filter.Eventually.of_forall fun s h => absurd ij h
    have : ∀ᶠ t : ℝ in 𝓝 0, ∀ v, ∀ y ∈ (Set.univ : Set S), φ i y ⬝ᵥ (c j y + (1 + t) • (p y j v - c j y)) < 1 := by
      refine Filter.eventually_all.2 fun v => isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have k : Continuous fun x : ℝ × S => φ i x.2 ⬝ᵥ (c j x.2 + (1 + x.1) • (p x.2 j v - c j x.2)) := by
        refine Continuous.dotProduct ((fc i).comp continuous_snd) (((cc j).comp continuous_snd).add ((continuous_const.add continuous_fst).smul (((pcv C j v).comp continuous_snd).sub ((cc j).comp continuous_snd))))
      refine (isOpen_lt k continuous_const).mem_nhds ?_
      show φ i y ⬝ᵥ (c j y + (1 + (0 : ℝ)) • (p y j v - c j y)) < 1
      rw [add_zero, one_smul, add_sub_cancel]; exact C.lt y i j ij v
    filter_upwards [this] with t ht _ using ht
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
  have m0 : 0 < min 1 (ε / 2) := lt_min one_pos (half_pos ε0)
  refine ⟨min 1 (ε / 2), m0, min_le_left _ _, fun s s0 s1 y i j ij v => ?_⟩
  have h1 := hε (y := min 1 (ε / 2)) (by rw [Real.dist_eq, sub_zero, abs_of_pos m0]; linarith [min_le_right 1 (ε / 2)]) i j ij v y trivial
  have h0 := lt_ctr C y i j ij
  set τ := min 1 (ε / 2)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 ⊢
  set A := φ i y ⬝ᵥ c j y
  set D := φ i y ⬝ᵥ (p y j v - c j y)
  by_contra q; push Not at q
  have : 0 < s := by
    rcases s0.eq_or_lt with r | r
    · rw [← r] at q; linarith
    · exact r
  nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_pos.2 h0).le, mul_pos this (sub_pos.2 h1)]

/-- the cones of the bodies with a factor up to 1 + τ meet only in 0 -/
theorem apart (C : Cfg p m Z φ a c) (y : S) (s : ℝ) (hs : ∀ i j, i ≠ j → ∀ v, φ i y ⬝ᵥ (c j y + s • (p y j v - c j y)) < 1) {i j : J} (ij : i ≠ j) (b : U i → ℝ) (b' : U j → ℝ) (hb : ∀ v, 0 ≤ b v) (hb' : ∀ v, 0 ≤ b' v)
    (h : ∑ v, b v • (c i y + s • (p y i v - c i y)) = ∑ v, b' v • (c j y + s • (p y j v - c j y))) : ∑ v, b v • (c i y + s • (p y i v - c i y)) = 0 := by
  have on : ∀ j v, φ j y ⬝ᵥ (c j y + s • (p y j v - c j y)) = 1 := fun j v => by rw [dotProduct_add, dotProduct_smul, dotProduct_sub, C.one, C.oc]; simp
  have ex : ∀ (i j : J) (b : U i → ℝ), ∑ v, b v * (1 - φ j y ⬝ᵥ (c i y + s • (p y i v - c i y))) = φ i y ⬝ᵥ (∑ v, b v • (c i y + s • (p y i v - c i y))) - φ j y ⬝ᵥ (∑ v, b v • (c i y + s • (p y i v - c i y))) := fun i j b => by
    simp only [dotProduct_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [dotProduct_smul, dotProduct_smul, on, smul_eq_mul, smul_eq_mul]; ring
  have h1 := ex i j b
  have h2 := ex j i b'
  rw [← h] at h2
  have p2 : 0 ≤ ∑ v, b' v * (1 - φ i y ⬝ᵥ (c j y + s • (p y j v - c j y))) := Finset.sum_nonneg fun v _ => mul_nonneg (hb' v) (by linarith [hs i j ij v])
  have z := all_zero hb (fun v => by linarith [hs j i ij.symm v]) (show ∑ v, b v * (1 - φ j y ⬝ᵥ (c i y + s • (p y i v - c i y))) ≤ 0 by linarith)
  simp [z]

end

/-- **(M) `Move`** -/
theorem move : Move := by
  intro S _ _ _ J _ U Φ _ _ p m Z φ a c P y0 C N
  obtain ⟨s0, s00, hsm⟩ := small C N
  obtain ⟨τ, τ0, τ1, hgr⟩ := grow C
  refine ⟨min 1 (s0 / 2), lt_min one_pos (half_pos s00), fun r r0 rr => ?_⟩
  have r1 : r ≤ 1 := rr.trans (min_le_left _ _)
  have r2 : r ≤ s0 / 2 := rr.trans (min_le_right _ _)
  set s := (1 + τ) * r with hs
  have sp : 0 < s := by positivity
  have ss : s ≤ s0 := by nlinarith
  have s1 : s ≤ 1 + τ := by nlinarith
  have iu : ∀ j x, IsUnit (P j x).det := fun j x => (N.dt j x).isUnit
  have Pc : ∀ j, Continuous fun z : I × S => P j (1, z.2) := fun j => (N.cont j).comp (by fun_prop)
  have di : ∀ j y, ((P j (1, y))⁻¹).det ≠ 0 := fun j y => (isUnit_nonsing_inv_det _ (iu j _)).ne_zero
  have mc : ∀ j A, Continuous fun y => m y j A := fun j A => continuous_pi fun k => (C.fam j).lr A k
  -- the two paths
  let N1 : J → I × S → M4 := fun j z => P j z * ds s * (P j (1, z.2))⁻¹
  let sg : I → ℝ := fun t => s + t * (1 + τ - s)
  let N2 : J → I × S → M4 := fun j z => P j (1, z.2) * ds (sg z.1) * (P j (1, z.2))⁻¹
  have sgp : ∀ t, 0 < sg t := fun t => add_pos_of_pos_of_nonneg sp (mul_nonneg t.2.1 (by linarith))
  have sgl : ∀ t, sg t ≤ 1 + τ := fun t => by
    have := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 s1); show s + _ ≤ _; linarith
  have d1 : ∀ j z, (N1 j z).det ≠ 0 := fun j z => by
    show (P j z * ds s * (P j (1, z.2))⁻¹).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero (N.dt j z) (ds_det s sp)) (di j _)
  have d2 : ∀ j z, (N2 j z).det ≠ 0 := fun j z => by
    show (P j (1, z.2) * ds (sg z.1) * (P j (1, z.2))⁻¹).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero (N.dt j _) (ds_det _ (sgp _))) (di j _)
  have c1 : ∀ j, Continuous (N1 j) := fun j => ((N.cont j).matrix_mul continuous_const).matrix_mul (inv_cont (Pc j) fun z => N.dt j _)
  have dc : Continuous fun z : I × S => ds (sg z.1) := by
    refine Continuous.matrix_diagonal (continuous_pi fun k => ?_)
    have : Continuous fun z : I × S => sg z.1 := by show Continuous fun z : I × S => s + (z.1 : ℝ) * (1 + τ - s); fun_prop
    fin_cases k
    exacts [continuous_const, this, this, this]
  have c2 : ∀ j, Continuous (N2 j) := fun j => ((Pc j).matrix_mul dc).matrix_mul (inv_cont (Pc j) fun z => N.dt j _)
  -- the action on c + t (p - c)
  have ac : ∀ (Q : M4) (s t : ℝ) y j v, (Q * ds s * (P j (1, y))⁻¹) *ᵥ (c j y + t • (p y j v - c j y)) = Q *ᵥ (e1 + (s * t) • wv p P y j v) := fun Q s t y j v => by
    rw [← N.pc j y]; exact act (N.dt j _) Q s t _ (fst_one C N y j v)
  have ac1 : ∀ (Q : M4) (s : ℝ) y j v, (Q * ds s * (P j (1, y))⁻¹) *ᵥ p y j v = Q *ᵥ (e1 + s • wv p P y j v) := fun Q s y j v => by
    have := ac Q s 1 y j v; rwa [one_smul, add_sub_cancel, mul_one] at this
  have bk : ∀ (t : ℝ) y j v, P j (1, y) *ᵥ (e1 + t • wv p P y j v) = c j y + t • (p y j v - c j y) := fun t y j v => by
    rw [← N.pc j y]; exact back (N.dt j _) _ t
  have ce : ∀ (Q : M4) (s : ℝ) y j, (Q * ds s * (P j (1, y))⁻¹) *ᵥ c j y = Q *ᵥ e1 := fun Q s y j => by
    rw [← N.pc j y, ← mulVec_mulVec, mulVec_mulVec _ (P j (1, y))⁻¹, nonsing_inv_mul _ (iu j _), one_mulVec, ← mulVec_mulVec]
    have := ds_mul s 0 0 rfl; simp only [smul_zero, add_zero] at this; rw [this]
  have smv : ∀ (t : ℝ) y j v, sm p c P y0 t y j v = P j (1, y0) *ᵥ (e1 + t • wv p P y j v) := fun t y j v => by
    have := ac (P j (1, y0)) 1 t y j v
    rw [one_mul] at this; rw [← this]
    have : ds 1 = 1 := by rw [ds, ← diagonal_one]; congr 1; funext k; fin_cases k <;> rfl
    rw [this, Matrix.mul_one]; rfl
  obtain ⟨Ψ1, i1, l1⟩ := path_iso c1 d1 mc fun z i j ij x h h' => by
    obtain ⟨b, b0, hb⟩ := of_forms C (d1 i z) z.2 i x h
    obtain ⟨b', b0', hb'⟩ := of_forms C (d1 j z) z.2 j x h'
    simp only [N1, ac1] at hb hb'
    rw [hb]; exact hsm s sp.le ss z i j ij b b' b0 b0' (hb.symm.trans hb')
  obtain ⟨Ψ2, i2, l2⟩ := path_iso c2 d2 mc fun z i j ij x h h' => by
    obtain ⟨b, b0, hb⟩ := of_forms C (d2 i z) z.2 i x h
    obtain ⟨b', b0', hb'⟩ := of_forms C (d2 j z) z.2 j x h'
    simp only [N2, ac1, bk] at hb hb'
    rw [hb]; exact apart C z.2 (sg z.1) (hgr _ (sgp _).le (sgl _) z.2) ij b b' b0 b0' (hb.symm.trans hb')
  have sg0 : sg 0 = s := by show s + ((0 : I) : ℝ) * _ = s; simp
  have sg1 : sg 1 = 1 + τ := by show s + ((1 : I) : ℝ) * _ = _; simp
  have mid : ∀ j y, N2 j (0, y) = N1 j (1, y) := fun j y => by show P j (1, y) * ds (sg 0) * _ = _; rw [sg0]
  have ini : ∀ j y, N1 j (0, y) = P j (1, y0) * ds s * (P j (1, y))⁻¹ := fun j y => by show P j (0, y) * _ * _ = _; rw [N.st]
  have fin : ∀ j y, N2 j (1, y) = P j (1, y) * ds (1 + τ) * (P j (1, y))⁻¹ := fun j y => by show P j (1, y) * ds (sg 1) * _ = _; rw [sg1]
  have iv : ∀ (M : M4), M.det ≠ 0 → ∀ x, M⁻¹ *ᵥ (M *ᵥ x) = x := fun M h x => by rw [mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]
  have g : ∀ (A B : M4) x, (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := fun A B x => (mulVec_mulVec x A B).symm
  refine ⟨τ, fun y x => Ψ2 y (Ψ1 y x), fun y j => N2 j (1, y) * (N1 j (0, y))⁻¹, τ0, τ1, iso_comp i1 i2, fun y j x hx => ?_, fun y j => ?_, fun y j v => ?_⟩
  · obtain ⟨b, b0, hb⟩ := hx
    have e : x = N1 j (0, y) *ᵥ ∑ v, b v • p y j v := by
      rw [hb, mulVec_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [mulVec_smul, ini, ac1, smv]
    have nn : ∀ A, 0 ≤ m y j A ⬝ᵥ ∑ v, b v • p y j v := fun A => by
      rw [dotProduct_sum]; refine Finset.sum_nonneg fun v _ => ?_
      rw [dotProduct_smul]; exact mul_nonneg (b0 v) (((C.fam j).pol y).nn A v)
    have h1 := l1 y j x fun A => by rw [e, iv _ (d1 j _)]; exact nn A
    rw [g (N1 j (1, y)), e, iv _ (d1 j _), ← e] at h1
    have h2 := l2 y j (Ψ1 y x) fun A => by rw [h1, mid, iv _ (d1 j _)]; exact nn A
    show Ψ2 y (Ψ1 y x) = (N2 j (1, y) * (N1 j (0, y))⁻¹) *ᵥ x
    rw [h2, g (N2 j (1, y)), h1, mid, iv _ (d1 j _), g (N2 j (1, y)), e, iv _ (d1 j _)]
  · show (N2 j (1, y) * (N1 j (0, y))⁻¹) *ᵥ c j y0 = c j y
    have e : c j y0 = N1 j (0, y) *ᵥ c j y := by rw [ini, ce, N.pc]
    rw [g (N2 j (1, y)), e, iv _ (d1 j _), fin, ce, N.pc]
  · show (N2 j (1, y) * (N1 j (0, y))⁻¹) *ᵥ sm p c P y0 r y j v = p y j v
    have q : (1 + τ) * (1 + τ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have e : sm p c P y0 r y j v = N1 j (0, y) *ᵥ (c j y + (1 + τ)⁻¹ • (p y j v - c j y)) := by
      rw [ini, ac, smv]; congr 3; rw [hs]; linear_combination -r * q
    rw [g (N2 j (1, y)), e, iv _ (d1 j _), fin, ac, q, bk, one_smul, add_sub_cancel]

end PT4.Jq
