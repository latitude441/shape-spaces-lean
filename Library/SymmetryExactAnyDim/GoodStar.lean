/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Good

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The limit star at a corner with cuts along all D + 1 edges, and one rational list of tables for which it is good.
WORDS. d = D + 1. `LSs t`: the forms y_m (m = 0..D) and sum_i t^a_(r i) y_(a.succAbove i) - y_(D+1), for each axis a and each row r. `hz D` = y_0 + .. + y_D - 40 y_(D+1). `Trip`: the condition (B) of (2.2) for a list of triples of rows. The edges at a flag have the numbers 0..d-1 (the place where the flag changes), and the group keeps the number. So one list t of d tables serves all corners, and only ONE star must be good. No choice for orbits of edges is needed.
(`star_LSs`) If a cut of the axis a0 is 0 at a point with y_0 + .. = 40 y_(D+1) > 0, the coordinates off a0 have a sum <= 5/4 y_(D+1), so y_a0 is large, so no cut of another axis is 0; then the table lemma for one axis. The user of the host lemma picks the forms p; the numbers c(p) take the part at the axis out of a cut; the frame of the first D + 1 forms brings the star back to the normal form. Good is open and rational tables are dense; the conditions of the tables hold on an open set.

Notes on the statements. The hypothesis is `FamHostR (D + 2)` only; it is the `famHost` for D >= 3. No cited theorem.

=== STATEMENTS
* LSs, Trip : The limit star at a corner with cuts along all D + 1 edges, and one rational list of tables for which it is good. WORDS: d = D + 1. `LSs t`: the forms y_m (m = 0..D) and sum_i t^a_(r i) y_(a.succAbove i) - y_(D+1), for each axis a and each row r. `hz D` = y_0 + .. + y_D - 40 y_(D+1).
-/

/-! # Symmetry exact any dim: good star

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Syd

export PT4.Pa (iv)

end PT4.Syd

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Fp PT4.Fdm

open PT4.Dm.Ct (dns)

open Module Matrix Filter Topology PT4.Ari

open PT4.Dm PT4.Fp

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

variable {D : ℕ} {μ : Type} [Fintype μ] {η δ : ℝ}

theorem qs_split (a : Fin (D + 1)) (g : Fin (D + 1) → ℝ) : ∑ m, g m = g a + ∑ i, g (a.succAbove i) := Fin.sum_univ_succAbove g a

theorem qs_other {a b : Fin (D + 1)} (h : b ≠ a) : ∃ i, b.succAbove i = a := Fin.exists_succAbove_eq h.symm

theorem qs_ne (a : Fin (D + 1)) (i : Fin D) : a.succAbove i ≠ a := Fin.succAbove_ne _ _

theorem qs_inj (a : Fin (D + 1)) : Function.Injective a.succAbove := Fin.succAbove_right_injective

theorem qs_cases (a m : Fin (D + 1)) : m = a ∨ ∃ i, m = a.succAbove i := by
  by_cases h : m = a
  · exact .inl h
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h; exact .inr ⟨i, hi.symm⟩

/-- the forms of the limit star -/
def LSs (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl m => Pi.single m.castSucc 1
  | .inr (a, r) => ∑ i, τ a r i • (Pi.single (a.succAbove i).castSucc 1 : EV (D + 2)) - Pi.single (Fin.last (D + 1)) 1

theorem LSR_inl (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (m : Fin (D + 1)) (y : EV (D + 2)) : LSs τ (.inl m) ⬝ᵥ y = y m.castSucc := by simp [LSs]

theorem LSR_inr (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin (D + 1)) (r : (Fin 3 ⊕ μ)) (y : EV (D + 2)) : LSs τ (.inr (a, r)) ⬝ᵥ y = ∑ i, τ a r i * y (a.succAbove i).castSucc - y (Fin.last (D + 1)) := by
  simp [LSs, sub_dotProduct, sum_dotProduct]

theorem star_LSs (hD : 2 ≤ D) {τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, Fdm.TabR η (τ a)) : Star (hz D) (LSs τ) := by
  have oneS : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r, 4 / 5 * ∑ i, y (a.succAbove i).castSucc ≤ ∑ i, τ a r i * y (a.succAbove i).castSucc := fun y hy a r => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (hy _)
  have one : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r i, 4 / 5 * y (a.succAbove i).castSucc ≤ ∑ i, τ a r i * y (a.succAbove i).castSucc := fun y hy a r i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => y (a.succAbove i).castSucc) (fun i _ => hy _) (Finset.mem_univ i)) (by norm_num)).trans (oneS y hy a r)
  have D2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨?_, ?_, ?_, ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (D / 2), ?_, ?_⟩⟩
  · intro y h0 h1
    have a1 : ∀ m : Fin (D + 1), y m.castSucc = 0 := fun m => by have := h1 (.inl m); rwa [LSR_inl] at this
    rw [hz_dot] at h0
    simp only [a1, Finset.sum_const_zero] at h0
    funext i
    refine Fin.lastCases ?_ (fun m => a1 m) i
    show y (Fin.last (D + 1)) = 0; linarith
  · intro y y0 h0 h1 a c hc he
    have n1 : ∀ m : Fin (D + 1), 0 ≤ y m.castSucc := fun m => by have := h1 (.inl m); rwa [LSR_inl] at this
    have n2 : ∀ a r, y (Fin.last (D + 1)) ≤ ∑ i, τ a r i * y (a.succAbove i).castSucc := fun a r => by have := h1 (.inr (a, r)); rw [LSR_inr] at this; linarith
    rw [hz_dot] at h0
    have p4 : 0 < y (Fin.last (D + 1)) := by
      have s1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => n1 m
      refine lt_of_le_of_ne (by linarith) fun k => y0 ?_
      rw [← k, mul_zero, sub_zero] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => n1 m).1 h0
      funext i
      exact Fin.lastCases k.symm (fun m => this m (Finset.mem_univ m)) i
    have E : ∀ y' : EV (D + 2), a * (∑ m : Fin (D + 1), y' m.castSucc - 40 * y' (Fin.last (D + 1))) + (∑ m : Fin (D + 1), c (.inl m) * y' m.castSucc + ∑ b, ∑ r, c (.inr (b, r)) * (∑ i, τ b r i * y' (b.succAbove i).castSucc - y' (Fin.last (D + 1)))) = 0 := fun y' => by
      have := congrArg (· ⬝ᵥ y') he
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, smul_eq_mul, Fintype.sum_sum_type (α₁ := Fin (D + 1)) (α₂ := Fin (D + 1) × (Fin 3 ⊕ μ)), Fintype.sum_prod_type, LSR_inl, LSR_inr, hz_dot] at this
      exact this
    have e4 := E (Pi.single (Fin.last (D + 1)) 1)
    have ne4 : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [ne4, Pi.single_eq_same, mul_zero, Finset.sum_const_zero, zero_sub, mul_one, zero_add, mul_neg, Finset.sum_neg_distrib] at e4
    have em : ∀ m : Fin (D + 1), a + (c (.inl m) + ∑ b, ∑ r, c (.inr (b, r)) * ∑ i, τ b r i * (if b.succAbove i = m then 1 else 0)) = 0 := fun m => by
      have := E (Pi.single m.castSucc 1)
      have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
      have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by
        rw [Pi.single_apply]; simp
      simp only [k4, km, mul_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_one, ite_true] at this
      simpa only [mul_ite, mul_one, mul_zero] using this
    by_cases k : ∃ a0 r0, c (.inr (a0, r0)) ≠ 0
    · obtain ⟨a0, r0, hr⟩ := k
      have t0 : ∑ i, τ a0 r0 i * y (a0.succAbove i).castSucc = y (Fin.last (D + 1)) := by
        by_contra q'; exact hr (hc _ (by rw [LSR_inr]; exact sub_ne_zero.2 q'))
      have big : 36 * y (Fin.last (D + 1)) ≤ y a0.castSucc := by
        rw [qs_split a0 fun m => y m.castSucc] at h0
        have b0 := oneS y n1 a0 r0
        rw [t0] at b0; linarith
      have c0 : ∀ b, b ≠ a0 → ∀ r, c (.inr (b, r)) = 0 := fun b hb r => hc _ (by
        rw [LSR_inr]
        obtain ⟨i, hi⟩ := qs_other hb
        have := one y n1 b r i
        rw [hi] at this; intro z; linarith)
      have ca : c (.inl a0) = 0 := hc _ (by rw [LSR_inl]; intro z; linarith)
      have sb : ∀ g : Fin (D + 1) → (Fin 3 ⊕ μ) → ℝ, ∑ b, ∑ r, c (.inr (b, r)) * g b r = ∑ r, c (.inr (a0, r)) * g a0 r := fun g =>
        Finset.sum_eq_single a0 (fun b _ hb => Finset.sum_eq_zero fun r _ => by rw [c0 b hb r, zero_mul]) (by simp)
      have a00 : a = 0 := by
        have := em a0
        rw [sb, ca] at this
        simpa [qs_ne a0] using this
      have key := (hτ a0).rel (z := fun i => y (a0.succAbove i).castSucc / y (Fin.last (D + 1))) (d := fun i => c (.inl (a0.succAbove i))) (g := fun r => c (.inr (a0, r))) (fun i => div_nonneg (n1 _) p4.le)
        (fun r => by simp only [mul_div_assoc']; rw [← Finset.sum_div, one_le_div p4]; exact n2 a0 r)
        (fun i hi => hc _ (by rw [LSR_inl]; intro z; exact hi (by simp only [z, zero_div])))
        (fun r hr' => hc _ (by
          rw [LSR_inr]; intro z; apply hr'
          simp only [mul_div_assoc']; rw [← Finset.sum_div, sub_eq_zero.1 z, div_self p4.ne']))
        (fun i => by
          have := em (a0.succAbove i)
          rw [sb, a00, zero_add] at this
          simpa [(qs_inj a0).eq_iff] using this)
      exact absurd (key r0) hr
    · push Not at k
      simp only [k, Finset.sum_const_zero, zero_mul, neg_zero, add_zero] at e4 em
      have a00 : a = 0 := by linarith
      refine ⟨a00, ?_⟩
      rintro (m | ⟨b, r⟩)
      · have := em m; rwa [a00, zero_add] at this
      · exact k b r
  · rintro (m | ⟨a, r⟩)
    · let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) (fun m' : Fin (D + 1) => if m' = m then 0 else 1) ((D : ℝ) / 40)
      have y4 : y (Fin.last (D + 1)) = (D : ℝ) / 40 := Fin.snoc_last (α := fun _ => ℝ) _ _
      have ym : ∀ m' : Fin (D + 1), y m'.castSucc = if m' = m then 0 else 1 := fun m' => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ m'
      have yn : ∀ m' : Fin (D + 1), 0 ≤ y m'.castSucc := fun m' => by rw [ym]; split_ifs <;> norm_num
      have ys : ∑ m' : Fin (D + 1), y m'.castSucc = D := by
        simp only [ym]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
      refine ⟨y, ?_, by rw [LSR_inl, ym]; simp, ?_⟩
      · rw [hz_dot, y4, ys]; ring
      · rintro (m' | ⟨a, r⟩) hne
        · rw [LSR_inl, ym, ite_eq_right fun k => hne (by rw [k])]; exact one_pos
        · rw [LSR_inr, y4]
          have b1 := oneS y yn a r
          rw [qs_split a fun m => y m.castSucc] at ys
          have b2 : y a.castSucc ≤ 1 := by rw [ym]; split_ifs <;> norm_num
          linarith
    · obtain ⟨z, z0, z1, z2⟩ := (hτ a).fac r
      have zs : ∑ i, z i ≤ 5 / 4 := by
        have : 4 / 5 * ∑ i, z i ≤ ∑ i, τ a r i * z i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (z0 i).le
        linarith
      let g : Fin (D + 1) → ℝ := Fin.insertNth (α := fun _ => ℝ) a (40 - ∑ i, z i) z
      have gi : ∀ i, g (a.succAbove i) = z i := fun i => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) a _ z i
      have ga : g a = 40 - ∑ i, z i := Fin.insertNth_apply_same (α := fun _ => ℝ) a _ z
      let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) g 1
      have y4 : y (Fin.last (D + 1)) = 1 := Fin.snoc_last (α := fun _ => ℝ) 1 g
      have ym : ∀ m : Fin (D + 1), y m.castSucc = g m := fun m => Fin.snoc_castSucc (α := fun _ => ℝ) 1 g m
      have gp : ∀ m, 0 < g m := fun m => by
        rcases qs_cases a m with rfl | ⟨i, rfl⟩
        · rw [ga]; linarith
        · rw [gi]; exact z0 i
      refine ⟨y, ?_, ?_, ?_⟩
      · rw [hz_dot, y4]; simp only [ym]; rw [qs_split a, ga]; simp only [gi]; ring
      · rw [LSR_inr, y4]; simp only [ym, gi]; linarith
      · rintro (m | ⟨a', r'⟩) hne
        · rw [LSR_inl, ym]; exact gp m
        · rw [LSR_inr, y4]
          by_cases h : a' = a
          · subst h
            simp only [ym, gi]
            have := z2 r' fun k => hne (by rw [k])
            linarith
          · obtain ⟨i, hi⟩ := qs_other h
            have := one y (fun m => by rw [ym]; exact (gp m).le) a' r' i
            rw [hi, ym, ga] at this; linarith
  · rw [hz_dot, Fin.snoc_last (α := fun _ => ℝ)]
    simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    linarith
  · rintro (m | ⟨a, r⟩)
    · rw [LSR_inl, Fin.snoc_castSucc (α := fun _ => ℝ)]; exact one_pos
    · have b1 := oneS (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) ((D : ℝ) / 2)) (fun m => by rw [Fin.snoc_castSucc (α := fun _ => ℝ)]; exact zero_le_one) a r
      rw [LSR_inr, Fin.snoc_last (α := fun _ => ℝ)]
      simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at b1 ⊢
      linarith

theorem LSR_cont : Continuous (LSs (D := D) (μ := μ)) := by
  refine continuous_pi fun e => ?_
  rcases e with m | ⟨a, r⟩
  · exact continuous_const
  · unfold LSs; fun_prop

/-- the coordinates of the forms -/
theorem LSR_a (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin (D + 1)) (r : (Fin 3 ⊕ μ)) : LSs τ (.inr (a, r)) a.castSucc = 0 := by
  have : (a.castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun k => qs_ne a i (Fin.castSucc_injective _ k).symm, mul_zero]

theorem LSR_q (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin (D + 1)) (r : (Fin 3 ⊕ μ)) (i : Fin D) : LSs τ (.inr (a, r)) (a.succAbove i).castSucc = τ a r i := by
  have : ((a.succAbove i).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero, Finset.sum_eq_single i (fun i' _ h => by rw [ite_eq_right fun k => h (qs_inj a (Fin.castSucc_injective _ k)).symm, mul_zero]) (by simp)]
  simp

theorem LSR_4 (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin (D + 1)) (r : (Fin 3 ⊕ μ)) : LSs τ (.inr (a, r)) (Fin.last (D + 1)) = -1 := by
  have : ∀ m : Fin (D + 1), (Fin.last (D + 1) : Fin (D + 2)) ≠ m.castSucc := fun m => (Fin.castSucc_lt_last _).ne'
  simp only [LSs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (this _), mul_zero]]; simp

/-- the frame of a list of forms -/
noncomputable def Fr (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) ((1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D)) (fun m : Fin (D + 1) => p (.inl m)) i

theorem Fr_c (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) (m : Fin (D + 1)) : Fr p m.castSucc = p (.inl m) := by
  unfold Fr; rw [Fin.lastCases_castSucc]

theorem Fr_4 (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) : Fr p (Fin.last (D + 1)) = (1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D) := by
  unfold Fr; rw [Fin.lastCases_last]

theorem Fr_cont : Continuous (Fr (D := D) (μ := μ)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : (fun p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p (Fin.last (D + 1)) j) = fun p => (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by
      funext p; rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]; simp
    rw [this]; fun_prop
  · have : (fun p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p m.castSucc j) = fun p => p (.inl m) j := by funext p; rw [Fr_c]
    rw [this]; fun_prop

theorem Fr_hz (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) : hz D ᵥ* Fr p = hz D := by
  funext j
  have h4 : Fr p (Fin.last (D + 1)) j = (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by rw [Fr_4]; simp
  show ∑ i, hz D i * Fr p i j = hz D j
  rw [Fin.sum_univ_castSucc, h4, hz_l]
  simp only [hz_c, one_mul, Fr_c]
  ring

theorem Fr_LS (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fr (LSs τ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · rw [Fr_4]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, LSs, Matrix.one_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [hz_l, Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1]; norm_num
    · rw [hz_c, Finset.sum_eq_single m (fun m' _ h => Pi.single_eq_of_ne (fun k => h (Fin.castSucc_injective _ k).symm) 1) (by simp), Pi.single_eq_same, sub_self, mul_zero, ite_eq_right (Fin.castSucc_lt_last m).ne']
  · rw [Fr_c]; simp [LSs, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- the numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis -/
noncomputable def cc (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → ℝ
  | .inl _ => 0
  | .inr (a, r) => -(p (.inr (a, r)) ⬝ᵥ fun i => iv (Fr p) i a.castSucc)

noncomputable def shifted (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) (e : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ)) : EV (D + 2) := p e + cc p e • hz D

/-- the table of a list of forms -/
noncomputable def tts (p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)) (a : Fin (D + 1)) (r : (Fin 3 ⊕ μ)) (i : Fin D) : ℝ :=
  -((shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (a.succAbove i).castSucc / (shifted p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)))

theorem cc_cont {p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) : ContinuousAt cc p := by
  rw [continuousAt_pi]
  rintro (m | ⟨a, r⟩)
  · exact continuousAt_const
  · have c := iv_cont Fr_cont h
    have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
    simp only [cc, dotProduct]
    refine ContinuousAt.neg (s5 fun i => ContinuousAt.mul ?_ (c' i _))
    exact ((continuous_apply i).comp (continuous_apply _)).continuousAt

theorem gv_cont {p : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) (e) (j : Fin (D + 2)) : ContinuousAt (fun p => (shifted p e ᵥ* iv (Fr p)) j) p := by
  have c := iv_cont Fr_cont h
  have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
  show ContinuousAt (fun p => ∑ i, (p e i + cc p e * hz D i) * iv (Fr p) i j) p
  refine s5 fun i => ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)) (c' i _)
  · exact ((continuous_apply i).comp (continuous_apply e)).continuousAt
  · exact (continuousAt_pi.1 (cc_cont h)) e

theorem cc_LS (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) : cc (LSs τ) = 0 := by
  funext e
  rcases e with m | ⟨a, r⟩
  · rfl
  · show -(_ ⬝ᵥ _) = (0 : ℝ)
    rw [Fr_LS, iv_one, neg_eq_zero]
    have : (fun i => (1 : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) i a.castSucc) = Pi.single a.castSucc 1 := by funext i; rw [Matrix.one_apply, Pi.single_apply]
    rw [this, dotProduct_single, mul_one, LSR_a]

theorem gv_LS (τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ) (e) : shifted (LSs τ) e ᵥ* iv (Fr (LSs τ)) = LSs τ e := by
  rw [Fr_LS, iv_one, Matrix.vecMul_one, shifted, cc_LS]; simp

/-- condition (B) for the triples (r0; tr i 0; tr i 1) -/
def Trip {J : Type} (tr : J → (Fin 3 ⊕ μ) × (Fin 3 ⊕ μ)) (α : (Fin 3 ⊕ μ) → Fin D → ℝ) : Prop := ∀ i s, α (.inl 0) s - 2 * α (tr i).1 s + α (tr i).2 s ≠ 0

theorem trip_dense {r1 r2 : Fin 3 ⊕ μ} (h1 : r1 ≠ .inl 0) (h2 : r2 ≠ .inl 0) (s : Fin D) : Dense {α : (Fin 3 ⊕ μ) → Fin D → ℝ | α (.inl 0) s - 2 * α r1 s + α r2 s ≠ 0} := by
  classical
  have := dns (n := Unit) (fun (α : (Fin 3 ⊕ μ) → Fin D → ℝ) (_ _ : Unit) => α (.inl 0) s - 2 * α r1 s + α r2 s) (fun r s' => if r = .inl 0 ∧ s' = s then 1 else 0) fun α t => by
    ext i j
    show _ = (α (.inl 0) s - 2 * α r1 s + α r2 s) + t * (1 : Matrix Unit Unit ℝ) i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    simp [h1, h2]; ring
  have e : ∀ α : (Fin 3 ⊕ μ) → Fin D → ℝ, Matrix.det (fun (_ _ : Unit) => α (.inl 0) s - 2 * α r1 s + α r2 s) = α (.inl 0) s - 2 * α r1 s + α r2 s := fun α => Matrix.det_unique _
  simpa only [e] using this

end PT4.Syd
