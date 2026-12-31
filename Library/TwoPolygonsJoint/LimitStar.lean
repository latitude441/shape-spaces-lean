/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
J is the finite set of the edge numbers of the corner, ax : J -> {0..D} is injective (the axis of the edge a is t_(ax a)), q a lists the other D axes. The forms are t_m (m = 0..D) and sum_i a^r_i t_(q a i) - 1.

The limit star at a corner with any number of edges to other corners.
At a point of h0 = 0, a cut of the edge a that is tight makes the coordinate at the axis of a at least 36 (all entries are >= 4/5); so no form t_(ax a) and no cut of another edge b is tight, because the axis of a is one of the other axes for b. So all tight cuts belong to one edge, and `TabR.rel` (general position) gives the independence. Each form is tight alone at a point: for t_m take the other coordinates 1 and scale; for a cut take the point of `TabR.fac` and put the axis of a so that h0 = 0.

Notes on the statements. J can have 0 to D + 1 members. No cited theorem.

=== STATEMENTS
* star_LSJ : The limit star at a corner with any number of edges to other corners. J is the finite set of the edge numbers of the corner, ax : J -> {0..D} is injective (the axis of the edge a is t_(ax a)), q a lists the other D axes. The forms are t_m (m = 0..D) and sum_i a^r_i t_(q a i) - 1.
-/

/-! # Two polygons joint: limit star

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm

open PT4.Fdm (TabR TabR.rel)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot)

variable {D : ℕ} {J : Type} [Fintype J] {μ : Type} [Fintype μ] {η : ℝ}

section names

variable {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)} (Q : QPJ ax q)

include Q

theorem QPJ.bij (a : J) : Function.Bijective (fun o : Option (Fin D) => o.elim (ax a) (q a)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (_ | i) (_ | j) e
  · rfl
  · exact absurd e.symm (Q.ne a j)
  · exact absurd e (Q.ne a i)
  · exact congrArg some (Q.inj a e)

theorem QPJ.split (a : J) (g : Fin (D + 1) → ℝ) : ∑ m, g m = g (ax a) + ∑ i, g (q a i) := by
  rw [← (Equiv.ofBijective _ (Q.bij a)).sum_comp, Fintype.sum_option]; rfl

theorem QPJ.cases (a : J) (m : Fin (D + 1)) : m = ax a ∨ ∃ i, q a i = m := by
  obtain ⟨(_ | i), h⟩ := (Q.bij a).2 m
  exacts [.inl h.symm, .inr ⟨i, h⟩]

theorem QPJ.other {a a' : J} (h : a' ≠ a) : ∃ i, q a' i = ax a := by
  rcases Q.cases a' (ax a) with k | k
  · exact absurd (Q.axi k).symm h
  · exact k

end names

theorem LSJ_inl (q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (m : Fin (D + 1)) (y : EV (D + 2)) : LSJ q τ (.inl m) ⬝ᵥ y = y m.castSucc := by simp [LSJ]

theorem LSJ_inr (q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : J) (r : (Fin 3 ⊕ μ)) (y : EV (D + 2)) : LSJ q τ (.inr (a, r)) ⬝ᵥ y = ∑ i, τ a r i * y (q a i).castSucc - y (Fin.last (D + 1)) := by
  simp [LSJ, sub_dotProduct, sum_dotProduct]

variable {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)} (Q : QPJ ax q)

include Q

theorem star_LSJ (hD : 2 ≤ D) {τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, TabR η (τ a)) : Star (hz D) (LSJ q τ) := by
  have oneS : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r, 4 / 5 * ∑ i, y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (hy _)
  have one : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r i, 4 / 5 * y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => y (q a i).castSucc) (fun i _ => hy _) (Finset.mem_univ i)) (by norm_num)).trans (oneS y hy a r)
  have D2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨?_, ?_, ?_, ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (D / 2), ?_, ?_⟩⟩
  · intro y h0 h1
    have a1 : ∀ m : Fin (D + 1), y m.castSucc = 0 := fun m => by have := h1 (.inl m); rwa [LSJ_inl] at this
    rw [hz_dot] at h0
    simp only [a1, Finset.sum_const_zero] at h0
    funext i
    refine Fin.lastCases ?_ (fun m => a1 m) i
    show y (Fin.last (D + 1)) = 0; linarith
  · intro y y0 h0 h1 a c hc he
    have n1 : ∀ m : Fin (D + 1), 0 ≤ y m.castSucc := fun m => by have := h1 (.inl m); rwa [LSJ_inl] at this
    have n2 : ∀ a r, y (Fin.last (D + 1)) ≤ ∑ i, τ a r i * y (q a i).castSucc := fun a r => by have := h1 (.inr (a, r)); rw [LSJ_inr] at this; linarith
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
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, smul_eq_mul, Fintype.sum_sum_type (α₁ := Fin (D + 1)) (α₂ := J × (Fin 3 ⊕ μ)), Fintype.sum_prod_type, LSJ_inl, LSJ_inr, hz_dot] at this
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
        by_contra q'; exact hr (hc _ (by rw [LSJ_inr]; exact sub_ne_zero.2 q'))
      have big : 36 * y (Fin.last (D + 1)) ≤ y (ax a0).castSucc := by
        rw [Q.split a0 fun m => y m.castSucc] at h0
        have b0 := oneS y n1 a0 r0
        rw [t0] at b0; linarith
      have c0 : ∀ b, b ≠ a0 → ∀ r, c (.inr (b, r)) = 0 := fun b hb r => hc _ (by
        rw [LSJ_inr]
        obtain ⟨i, hi⟩ := Q.other hb
        have := one y n1 b r i
        rw [hi] at this; intro z; linarith)
      have ca : c (.inl (ax a0)) = 0 := hc _ (by rw [LSJ_inl]; intro z; linarith)
      have sb : ∀ g : J → (Fin 3 ⊕ μ) → ℝ, ∑ b, ∑ r, c (.inr (b, r)) * g b r = ∑ r, c (.inr (a0, r)) * g a0 r := fun g =>
        Finset.sum_eq_single a0 (fun b _ hb => Finset.sum_eq_zero fun r _ => by rw [c0 b hb r, zero_mul]) (by simp)
      have a00 : a = 0 := by
        have := em (ax a0)
        rw [sb, ca] at this
        simpa [Q.ne a0] using this
      have key := (hτ a0).rel (z := fun i => y (q a0 i).castSucc / y (Fin.last (D + 1))) (d := fun i => c (.inl (q a0 i))) (g := fun r => c (.inr (a0, r))) (fun i => div_nonneg (n1 _) p4.le)
        (fun r => by simp only [mul_div_assoc']; rw [← Finset.sum_div, one_le_div p4]; exact n2 a0 r)
        (fun i hi => hc _ (by rw [LSJ_inl]; intro z; exact hi (by simp only [z, zero_div])))
        (fun r hr' => hc _ (by
          rw [LSJ_inr]; intro z; apply hr'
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
      refine ⟨y, ?_, by rw [LSJ_inl, ym]; simp, ?_⟩
      · rw [hz_dot, y4, ys]; ring
      · rintro (m' | ⟨a, r⟩) hne
        · rw [LSJ_inl, ym, ite_eq_right fun k => hne (by rw [k])]; exact one_pos
        · rw [LSJ_inr, y4]
          have b1 := oneS y yn a r
          rw [Q.split a fun m => y m.castSucc] at ys
          have b2 : y (ax a).castSucc ≤ 1 := by rw [ym]; split_ifs <;> norm_num
          linarith
    · obtain ⟨z, z0, z1, z2⟩ := (hτ a).fac r
      have zs : ∑ i, z i ≤ 5 / 4 := by
        have : 4 / 5 * ∑ i, z i ≤ ∑ i, τ a r i * z i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (z0 i).le
        linarith
      let g : Fin (D + 1) → ℝ := fun m => Option.elim ((Equiv.ofBijective _ (Q.bij a)).symm m) (40 - ∑ i, z i) z
      have gi : ∀ i, g (q a i) = z i := fun i => by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (q a i) = some i := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      have ga : g (ax a)  = 40 - ∑ i, z i := by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (ax a) = none := by rw [Equiv.symm_apply_eq]; rfl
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
      · rw [LSJ_inr, y4]; simp only [ym, gi]; linarith
      · rintro (m | ⟨a', r'⟩) hne
        · rw [LSJ_inl, ym]; exact gp m
        · rw [LSJ_inr, y4]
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
    · rw [LSJ_inl, Fin.snoc_castSucc (α := fun _ => ℝ)]; exact one_pos
    · have b1 := oneS (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) ((D : ℝ) / 2)) (fun m => by rw [Fin.snoc_castSucc (α := fun _ => ℝ)]; exact zero_le_one) a r
      rw [LSJ_inr, Fin.snoc_last (α := fun _ => ℝ)]
      simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at b1 ⊢
      linarith

end PT4.Jc
