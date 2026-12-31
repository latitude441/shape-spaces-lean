/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Table
public import Library.FacetEveryDimension.LimitStar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`LSR q t`: the forms y_m (m = 0..D) and sum_i t^a_(r i) y_(q a i) - y_(D+1), for each axis a and each row r in Fin 3 + mu.

The limit star at a corner in every dimension with any number of cuts along an edge.
The number of the rows is used only through `TabR.four` and `TabR.gp`.

Notes on the statements. Uniform in D >= 2 and in the rows. No cited theorem.

=== STATEMENTS
* star_LSR : For D >= 2 and tables with `TabR`, one for each axis, the limit star at a corner with any number of cuts along an edge is a star in R^(D+2) (`star_LSR`).
* rel : Tight forms of one edge are independent
-/

/-! # Facet family dim: star

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm

open PT4.Dm.Ct (hz hz_c hz_l hz_dot QP QP.bij QP.split QP.cases QP.other)

variable {D : ℕ} {μ : Type} [Fintype μ] {η : ℝ}

/-- tight forms of one edge are independent -/
theorem TabR.rel {α : Fin 3 ⊕ μ → Fin D → ℝ} (h : TabR η α) {z : Fin D → ℝ} (z0 : ∀ i, 0 ≤ z i) (hz : ∀ r, 1 ≤ ∑ i, α r i * z i) {d : Fin D → ℝ} {g : Fin 3 ⊕ μ → ℝ}
    (hd : ∀ i, z i ≠ 0 → d i = 0) (hg : ∀ r, ∑ i, α r i * z i ≠ 1 → g r = 0) (h2 : ∀ i, d i + ∑ r, g r * α r i = 0) : ∀ r, g r = 0 := by
  classical
  have F := h.four z (fun _ => 1) z0 (fun _ => by simpa using h.d0.le) hz (Finset.univ.filter fun i => z i = 0) (Finset.univ.filter fun r => ∑ i, α r i * z i = 1) (fun s hs => (Finset.mem_filter.1 hs).2) fun r hr => (Finset.mem_filter.1 hr).2
  refine h.gp (Finset.univ.filter fun i => z i = 0)ᶜ (Finset.univ.filter fun r => ∑ i, α r i * z i = 1) g ?_ (fun r hr => hg r fun k => hr (by simp [k])) fun s hs => ?_
  · rw [Finset.card_compl, Fintype.card_fin]; omega
  · have := h2 s
    rwa [hd s fun k => by simp [k] at hs, zero_add] at this

/-- the forms of the limit star -/
def LSR (q : Fin D → Fin D → Fin (D + 1)) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl m => Pi.single m.castSucc 1
  | .inr (a, r) => ∑ i, τ a r i • (Pi.single (q a i).castSucc 1 : EV (D + 2)) - Pi.single (Fin.last (D + 1)) 1

theorem LSR_inl (q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (m : Fin (D + 1)) (y : EV (D + 2)) : LSR q τ (.inl m) ⬝ᵥ y = y m.castSucc := by simp [LSR]

theorem LSR_inr (q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : Fin D) (r : (Fin 3 ⊕ μ)) (y : EV (D + 2)) : LSR q τ (.inr (a, r)) ⬝ᵥ y = ∑ i, τ a r i * y (q a i).castSucc - y (Fin.last (D + 1)) := by
  simp [LSR, sub_dotProduct, sum_dotProduct]

variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)

include Q

theorem star_LSR (hD : 2 ≤ D) {τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, TabR η (τ a)) : Star (hz D) (LSR q τ) := by
  have oneS : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r, 4 / 5 * ∑ i, y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (hy _)
  have one : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r i, 4 / 5 * y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => y (q a i).castSucc) (fun i _ => hy _) (Finset.mem_univ i)) (by norm_num)).trans (oneS y hy a r)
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
    have n2 : ∀ a r, y (Fin.last (D + 1)) ≤ ∑ i, τ a r i * y (q a i).castSucc := fun a r => by have := h1 (.inr (a, r)); rw [LSR_inr] at this; linarith
    rw [hz_dot] at h0
    have p4 : 0 < y (Fin.last (D + 1)) := by
      have s1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => n1 m
      refine lt_of_le_of_ne (by linarith) fun k => y0 ?_
      rw [← k, mul_zero, sub_zero] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => n1 m).1 h0
      funext i
      exact Fin.lastCases k.symm (fun m => this m (Finset.mem_univ m)) i
    have E : ∀ y' : EV (D + 2), a * (∑ m : Fin (D + 1), y' m.castSucc - 40 * y' (Fin.last (D + 1))) + (∑ m : Fin (D + 1), c (.inl m) * y' m.castSucc + ∑ b, ∑ r, c (.inr (b, r)) * (∑ i, τ b r i * y' (q b i).castSucc - y' (Fin.last (D + 1)))) = 0 := fun y' => by
      have := congrArg (· ⬝ᵥ y') he
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, smul_eq_mul, Fintype.sum_sum_type (α₁ := Fin (D + 1)) (α₂ := Fin D × (Fin 3 ⊕ μ)), Fintype.sum_prod_type, LSR_inl, LSR_inr, hz_dot] at this
      exact this
    have e4 := E (Pi.single (Fin.last (D + 1)) 1)
    have ne4 : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [ne4, Pi.single_eq_same, mul_zero, Finset.sum_const_zero, zero_sub, mul_one, zero_add, mul_neg, Finset.sum_neg_distrib] at e4
    have em : ∀ m : Fin (D + 1), a + (c (.inl m) + ∑ b, ∑ r, c (.inr (b, r)) * ∑ i, τ b r i * (if q b i = m then 1 else 0)) = 0 := fun m => by
      have := E (Pi.single m.castSucc 1)
      have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
      have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by
        rw [Pi.single_apply]; simp
      simp only [k4, km, mul_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_one, ite_true] at this
      simpa only [mul_ite, mul_one, mul_zero] using this
    by_cases k : ∃ a0 r0, c (.inr (a0, r0)) ≠ 0
    · obtain ⟨a0, r0, hr⟩ := k
      have t0 : ∑ i, τ a0 r0 i * y (q a0 i).castSucc = y (Fin.last (D + 1)) := by
        by_contra q'; exact hr (hc _ (by rw [LSR_inr]; exact sub_ne_zero.2 q'))
      have big : 36 * y (Fin.last (D + 1)) ≤ y a0.castSucc.castSucc := by
        rw [Q.split a0 fun m => y m.castSucc] at h0
        have b0 := oneS y n1 a0 r0
        rw [t0] at b0; linarith
      have c0 : ∀ b, b ≠ a0 → ∀ r, c (.inr (b, r)) = 0 := fun b hb r => hc _ (by
        rw [LSR_inr]
        obtain ⟨i, hi⟩ := Q.other hb
        have := one y n1 b r i
        rw [hi] at this; intro z; linarith)
      have ca : c (.inl a0.castSucc) = 0 := hc _ (by rw [LSR_inl]; intro z; linarith)
      have sb : ∀ g : Fin D → (Fin 3 ⊕ μ) → ℝ, ∑ b, ∑ r, c (.inr (b, r)) * g b r = ∑ r, c (.inr (a0, r)) * g a0 r := fun g =>
        Finset.sum_eq_single a0 (fun b _ hb => Finset.sum_eq_zero fun r _ => by rw [c0 b hb r, zero_mul]) (by simp)
      have a00 : a = 0 := by
        have := em a0.castSucc
        rw [sb, ca] at this
        simpa [Q.ne a0] using this
      have key := (hτ a0).rel (z := fun i => y (q a0 i).castSucc / y (Fin.last (D + 1))) (d := fun i => c (.inl (q a0 i))) (g := fun r => c (.inr (a0, r))) (fun i => div_nonneg (n1 _) p4.le)
        (fun r => by simp only [mul_div_assoc']; rw [← Finset.sum_div, one_le_div p4]; exact n2 a0 r)
        (fun i hi => hc _ (by rw [LSR_inl]; intro z; exact hi (by simp only [z, zero_div])))
        (fun r hr' => hc _ (by
          rw [LSR_inr]; intro z; apply hr'
          simp only [mul_div_assoc']; rw [← Finset.sum_div, sub_eq_zero.1 z, div_self p4.ne']))
        (fun i => by
          have := em (q a0 i)
          rw [sb, a00, zero_add] at this
          simpa [(Q.inj a0).eq_iff] using this)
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
          rw [Q.split a fun m => y m.castSucc] at ys
          have b2 : y a.castSucc.castSucc ≤ 1 := by rw [ym]; split_ifs <;> norm_num
          linarith
    · obtain ⟨z, z0, z1, z2⟩ := (hτ a).fac r
      have zs : ∑ i, z i ≤ 5 / 4 := by
        have : 4 / 5 * ∑ i, z i ≤ ∑ i, τ a r i * z i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (z0 i).le
        linarith
      let g : Fin (D + 1) → ℝ := fun m => Option.elim ((Equiv.ofBijective _ (Q.bij a)).symm m) (40 - ∑ i, z i) z
      have gi : ∀ i, g (q a i) = z i := fun i => by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (q a i) = some i := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      have ga : g a.castSucc = 40 - ∑ i, z i := by
        have : (Equiv.ofBijective _ (Q.bij a)).symm a.castSucc = none := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) g 1
      have y4 : y (Fin.last (D + 1)) = 1 := Fin.snoc_last (α := fun _ => ℝ) 1 g
      have ym : ∀ m : Fin (D + 1), y m.castSucc = g m := fun m => Fin.snoc_castSucc (α := fun _ => ℝ) 1 g m
      have gp : ∀ m, 0 < g m := fun m => by
        rcases Q.cases a m with rfl | ⟨i, rfl⟩
        · rw [ga]; linarith
        · rw [gi]; exact z0 i
      refine ⟨y, ?_, ?_, ?_⟩
      · rw [hz_dot, y4]; simp only [ym]; rw [Q.split a, ga]; simp only [gi]; ring
      · rw [LSR_inr, y4]; simp only [ym, gi]; linarith
      · rintro (m | ⟨a', r'⟩) hne
        · rw [LSR_inl, ym]; exact gp m
        · rw [LSR_inr, y4]
          by_cases h : a' = a
          · subst h
            simp only [ym, gi]
            have := z2 r' fun k => hne (by rw [k])
            linarith
          · obtain ⟨i, hi⟩ := Q.other h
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

end PT4.Fdm
