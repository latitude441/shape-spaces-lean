/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Near

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
PINS FOR EACH 3-POLYTOPE. `pins`: for each 3-polytope F there are pins (`Pn`) with algebraic numbers for which F is good (`Good`).

(1) A vertex f of F is not in the hull of the others, so there is a linear functional c with c.(F o - F f) > 0 for all o /= f; move c a little to a rational vector with c_0 /= 0 and scale it to (s, 2 s t, r) with s = 1 or -1 (`dirs`). (2) For a small number l > 0 put for i = 0..3: u = s + l (t + l n_f + l^2 i), z = l (r, or r + l^2 for i = 3), and g o = (l^2 F o 0, l F o 1, l F o 2). Then (g o - g f).(u, u^2-1, z) = l^2 P(l) with P(0) = c.(F o - F f) > 0. All conditions hold for all small l > 0; the u are different because t + l n_f + l^2 i are different for small l. (3) Order the pins by u.

Notes on the statements. For all 3-polytopes, of any face lattice. No cited theorem, no table.

=== STATEMENTS
* dirs, pins : For each 3-polytope F with vertex names O there are pins with algebraic numbers for which F is good (`pins`).
-/

/-! # Facet generic: pins

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith Filter Topology

namespace PT4.Fb

theorem rat_ev {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), p x) : ∃ r : ℚ, (0 : ℝ) < r ∧ p r := by
  obtain ⟨e, e0, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show (0 : ℝ) < e from e0)
  exact ⟨r, r1, he ⟨r1, r2⟩⟩

/-- a rational direction at each vertex -/
theorem dirs {O : Type} [Finite O] {F : O → Fin 3 → ℝ} (hF : PU6.IsPolytope F) (f : O) :
    ∃ (s : ℝ) (t r : ℚ), (s = 1 ∨ s = -1) ∧ ∀ o, o ≠ f → 0 < (F o 0 - F f 0) * s + (F o 1 - F f 1) * (2 * s * t) + (F o 2 - F f 2) * r := by
  classical
  -- a real functional
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ o, o ≠ f → 0 < (F o 0 - F f 0) * c 0 + (F o 1 - F f 1) * c 1 + (F o 2 - F f 2) * c 2 := by
    have nm : F f ∉ convexHull ℝ (F '' {f}ᶜ) := fun k => hF.2 _ _ k rfl
    obtain ⟨φ, w, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) ((Set.toFinite (F '' {f}ᶜ)).isCompact_convexHull ℝ).isClosed nm
    refine ⟨fun k => φ (Pi.single k 1), fun o ho => ?_⟩
    have ex : ∀ x : Fin 3 → ℝ, φ x = x 0 * φ (Pi.single 0 1) + x 1 * φ (Pi.single 1 1) + x 2 * φ (Pi.single 2 1) := fun x => by
      have e : x = x 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) + x 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) + x 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [e]
      simp only [map_add, map_smul, smul_eq_mul]
    have := h1.trans (h2 (F o) (subset_convexHull ℝ _ ⟨o, ho, rfl⟩))
    rw [ex, ex (F o)] at this
    linarith
  -- a rational one with first coordinate not 0
  have ev : ∀ᶠ d in 𝓝 c, ∀ o, o ≠ f → 0 < (F o 0 - F f 0) * d 0 + (F o 1 - F f 1) * d 1 + (F o 2 - F f 2) * d 2 := eventually_all.2 fun o => by
    by_cases k : o = f
    · exact Eventually.of_forall fun d h => absurd k h
    · have cn : Continuous fun d : Fin 3 → ℝ => (F o 0 - F f 0) * d 0 + (F o 1 - F f 1) * d 1 + (F o 2 - F f 2) * d 2 := by fun_prop
      exact ((cn.tendsto c).eventually (lt_mem_nhds (hc o k))).mono fun d h _ => h
  obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨q0, a1, a2, a3⟩ : ∃ q0 : ℚ, c 0 < q0 ∧ (q0 : ℝ) < c 0 + e ∧ (q0 : ℝ) ≠ 0 := by
    rcases le_or_gt 0 (c 0) with k | k
    · obtain ⟨q, b1, b2⟩ := exists_rat_btwn (show c 0 < c 0 + e by linarith)
      exact ⟨q, b1, b2, by linarith⟩
    · obtain ⟨q, b1, b2⟩ := exists_rat_btwn (show c 0 < min 0 (c 0 + e) from lt_min k (by linarith))
      exact ⟨q, b1, b2.trans_le (min_le_right _ _), (b2.trans_le (min_le_left _ _)).ne⟩
  obtain ⟨q1, b1, b2⟩ := exists_rat_btwn (show c 1 < c 1 + e by linarith)
  obtain ⟨q2, d1, d2⟩ := exists_rat_btwn (show c 2 < c 2 + e by linarith)
  have H := he (y := ![(q0 : ℝ), q1, q2]) ((dist_pi_lt_iff e0).2 fun i => by
    rw [Real.dist_eq, abs_lt]; fin_cases i <;> simp <;> constructor <;> linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at H
  have ap : 0 < |(q0 : ℝ)| := abs_pos.2 a3
  refine ⟨if 0 < (q0 : ℝ) then 1 else -1, q1 / (2 * q0), q2 / |q0|, by split_ifs <;> simp, fun o ho => ?_⟩
  have h := div_pos (H o ho) ap
  push_cast
  split_ifs with k
  · rw [abs_of_pos k] at h ⊢
    convert h using 1; field_simp
  · have k : (q0 : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 k) a3
    rw [abs_of_neg k] at h ⊢
    convert h using 1; field_simp; ring

section

variable {O : Type} (n : O → ℕ) (s : O → ℝ) (t r : O → ℚ)

noncomputable def tp (l : ℝ) (p : O × Fin 4) : ℝ := t p.1 + l * n p.1 + l ^ 2 * (p.2 : ℕ)

noncomputable def ux (l : ℝ) (p : O × Fin 4) : ℝ := s p.1 + l * tp n t l p

noncomputable def zx (l : ℝ) (p : O × Fin 4) : ℝ := l * (r p.1 + if p.2 = 3 then l ^ 2 else 0)

theorem tp_cont (p : O × Fin 4) : Continuous fun l => tp n t l p := by unfold tp; fun_prop

theorem zx_cont (p : O × Fin 4) : Continuous fun l => zx r l p := by unfold zx; split_ifs <;> fun_prop

theorem tp_ne (hn : Function.Injective n) (p p' : O × Fin 4) (h : p ≠ p') : ∀ᶠ l in 𝓝[>] (0 : ℝ), tp n t l p ≠ tp n t l p' := by
  by_cases h1 : t p.1 = t p'.1
  · have pos : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l := self_mem_nhdsWithin
    by_cases h2 : p.1 = p'.1
    · have h3 : ((p.2 : ℕ) : ℝ) ≠ ((p'.2 : ℕ) : ℝ) := fun k => h (Prod.ext h2 (Fin.ext (by exact_mod_cast k)))
      refine pos.mono fun l l0 k => h3 ?_
      unfold tp at k
      rw [h2] at k
      have : l ^ 2 * ((p.2 : ℕ) : ℝ) = l ^ 2 * ((p'.2 : ℕ) : ℝ) := by linarith
      exact mul_left_cancel₀ (by positivity) this
    · have h3 : ((n p.1 : ℝ) - n p'.1) ≠ 0 := sub_ne_zero.2 fun k => h2 (hn (by exact_mod_cast k))
      have cn : Continuous fun l : ℝ => ((n p.1 : ℝ) - n p'.1) + l * (((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ)) := by fun_prop
      have ev : ∀ᶠ l in 𝓝[>] (0 : ℝ), ((n p.1 : ℝ) - n p'.1) + l * (((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ)) ≠ 0 :=
        nhdsWithin_le_nhds ((cn.tendsto 0).eventually (isOpen_ne.mem_nhds (by simpa using h3)))
      refine (pos.and ev).mono fun l ⟨l0, hl⟩ k => hl ?_
      unfold tp at k
      rw [h1] at k
      have : l * (((n p.1 : ℝ) - n p'.1) + l * (((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ))) = 0 := by linear_combination k
      exact (mul_eq_zero.1 this).resolve_left l0.ne'
  · have h1' : (t p.1 : ℝ) - t p'.1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h1)
    have cn := (tp_cont n t p).sub (tp_cont n t p')
    refine nhdsWithin_le_nhds (((cn.tendsto 0).eventually (isOpen_ne.mem_nhds ?_)).mono fun l hl => sub_ne_zero.1 hl)
    simpa [tp] using h1'

end

/-- PINS FOR EACH 3-POLYTOPE -/
theorem pins {O : Type} [Fintype O] {F : O → Fin 3 → ℝ} (hF : PU6.IsPolytope F) :
    ∃ (m : ℕ) (l K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O), Pn l K γ u z q ∧ Good l u z q F ∧ IsAlgebraic ℚ l ∧ IsAlgebraic ℚ K ∧ (∀ j, IsAlgebraic ℚ (u j)) ∧ ∀ j, IsAlgebraic ℚ (z j) := by
  classical
  choose s t r hs hd using dirs hF
  let n : O → ℕ := fun o => Fintype.equivFin O o
  have hn : Function.Injective n := fun a b h => (Fintype.equivFin O).injective (Fin.ext h)
  have s2 : ∀ f, s f ^ 2 = 1 := fun f => by rcases hs f with h | h <;> rw [h] <;> norm_num
  -- the polynomial P
  let P : O → O × Fin 4 → ℝ → ℝ := fun o p l => (F o 0 - F p.1 0) * ux n s t l p + (F o 1 - F p.1 1) * (2 * s p.1 * tp n t l p + l * tp n t l p ^ 2) + (F o 2 - F p.1 2) * (r p.1 + if p.2 = 3 then l ^ 2 else 0)
  have tc := fun p => tp_cont n t p
  have E1 : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ p, |l * tp n t l p| < 1 / 20 := eventually_all.2 fun p =>
    ((continuous_id.mul (tc p)).abs.tendsto 0).eventually (gt_mem_nhds (by simp))
  have E2 : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ p, |zx r l p| < 1 / 20 := eventually_all.2 fun p =>
    ((zx_cont r p).abs.tendsto 0).eventually (gt_mem_nhds (by simp [zx]))
  have E3 : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ o i, |gg l F o i| < 1 / 100 := eventually_all.2 fun o => eventually_all.2 fun i => by
    have cn : Continuous fun l : ℝ => gg l F o i := by fin_cases i <;> simp only [gg] <;> dsimp <;> fun_prop
    exact (cn.abs.tendsto 0).eventually (gt_mem_nhds (by fin_cases i <;> simp [gg]))
  have E4 : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ o p, o ≠ p.1 → 0 < P o p l := eventually_all.2 fun o => eventually_all.2 fun p => by
    by_cases k : o = p.1
    · exact Eventually.of_forall fun l h => absurd k h
    · have cn : Continuous (P o p) := by
        have := tc p
        show Continuous fun l => (F o 0 - F p.1 0) * (s p.1 + l * tp n t l p) + (F o 1 - F p.1 1) * (2 * s p.1 * tp n t l p + l * tp n t l p ^ 2) + (F o 2 - F p.1 2) * (r p.1 + if p.2 = 3 then l ^ 2 else 0)
        split_ifs <;> fun_prop
      refine ((cn.tendsto 0).eventually (lt_mem_nhds ?_)).mono fun l h _ => h
      have := hd p.1 o k
      simpa [P, ux, tp] using this
  have E5 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ p p', p ≠ p' → tp n t l p ≠ tp n t l p' := eventually_all.2 fun p => eventually_all.2 fun p' => by
    by_cases k : p = p'
    · exact Eventually.of_forall fun l h => absurd k h
    · exact (tp_ne n t hn p p' k).mono fun l h _ => h
  obtain ⟨l, l0, ⟨h1, h2, h3, h4⟩, h5⟩ := rat_ev (((E1.and (E2.and (E3.and E4))).filter_mono nhdsWithin_le_nhds).and E5)
  -- all pins
  let u0 : (O × Fin 4) ⊕ Bool → ℝ := Sum.elim (ux n s t l) fun b => if b then 9 / 10 else -(9 / 10)
  let z0 : (O × Fin 4) ⊕ Bool → ℝ := Sum.elim (zx r l) fun _ => 0
  have big : ∀ p, 19 / 20 < |ux n s t l p| ∧ (0 < s p.1 ↔ 0 < ux n s t l p) := fun p => by
    have a := abs_lt.1 (h1 p)
    unfold ux
    rcases hs p.1 with h | h <;> rw [h]
    · have : 0 < 1 + (l : ℝ) * tp n t l p := by linarith [a.1]
      rw [abs_of_pos this]; exact ⟨by linarith [a.1], by simp [this]⟩
    · have : -1 + (l : ℝ) * tp n t l p < 0 := by linarith [a.2]
      rw [abs_of_neg this]; exact ⟨by linarith [a.2], ⟨fun k => by norm_num at k, fun k => absurd k (not_lt.2 this.le)⟩⟩
  have ui : Function.Injective u0 := by
    rintro (p | b) (p' | b') h
    · by_contra k
      have k : p ≠ p' := fun q => k (by rw [q])
      have h : ux n s t l p = ux n s t l p' := h
      have ss : s p.1 = s p'.1 := by
        have a := (big p).2; have b := (big p').2
        rw [h, ← b] at a
        rcases hs p.1 with x | x <;> rcases hs p'.1 with y | y <;> rw [x, y] at a ⊢ <;> norm_num at a
      unfold ux at h
      rw [ss] at h
      exact h5 p p' k (mul_left_cancel₀ l0.ne' (add_left_cancel h))
    · exfalso
      have h : ux n s t l p = if b' then 9 / 10 else -(9 / 10) := h
      have := (big p).1
      rw [h] at this
      cases b' <;> simp [abs_of_pos] at this <;> norm_num at this
    · exfalso
      have h : (if b then 9 / 10 else -(9 / 10)) = ux n s t l p' := h
      have := (big p').1
      rw [← h] at this
      cases b <;> simp [abs_of_pos] at this <;> norm_num at this
    · have h : (if b then (9 / 10 : ℝ) else -(9 / 10)) = if b' then 9 / 10 else -(9 / 10) := h
      cases b <;> cases b' <;> first | rfl | (exfalso; norm_num at h)
  let _ : LinearOrder ((O × Fin 4) ⊕ Bool) := LinearOrder.lift' u0 ui
  let e : Fin (Fintype.card ((O × Fin 4) ⊕ Bool)) ≃o ((O × Fin 4) ⊕ Bool) := Fintype.orderIsoFinOfCardEq _ rfl
  have em : ∀ i j, i < j → u0 (e i) < u0 (e j) := fun i j h => e.strictMono h
  -- the gap
  have G : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 ∧ ∀ i j, i < j → g < u0 (e j) - u0 (e i) := nhdsWithin_le_nhds ((gt_mem_nhds one_pos).and (eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases k : i < j
    · exact (gt_mem_nhds (sub_pos.2 (em i j k))).mono fun g h _ => h
    · exact Eventually.of_forall fun g h => absurd h k))
  obtain ⟨γ, γ0, γ1, γ2⟩ := rat_ev G
  have aq : ∀ x : ℚ, IsAlgebraic ℚ (x : ℝ) := fun x => isAlgebraic_algebraMap x
  have an : ∀ x : ℕ, IsAlgebraic ℚ (x : ℝ) := fun x => by have := aq x; rwa [Rat.cast_natCast] at this
  have as : ∀ f, IsAlgebraic ℚ (s f) := fun f => by
    rcases hs f with h | h <;> rw [h]
    · have := aq 1; rwa [Rat.cast_one] at this
    · have := aq (-1); push_cast at this; exact this
  have au : ∀ p, IsAlgebraic ℚ (ux n s t l p) := fun p => (as _).add ((aq _).mul (((aq _).add ((aq _).mul (an _))).add (((aq _).pow 2).mul (an _))))
  have az : ∀ p, IsAlgebraic ℚ (zx r l p) := fun p => by
    unfold zx; split_ifs
    · exact (aq _).mul ((aq _).add ((aq _).pow 2))
    · rw [add_zero]; exact (aq _).mul (aq _)
  let q : Fin (Fintype.card ((O × Fin 4) ⊕ Bool)) → Option O := fun j => (e j).elim (fun p => some p.1) fun _ => none
  have qp : ∀ p, q (e.symm (.inl p)) = some p.1 := fun p => by simp only [q, OrderIso.apply_symm_apply, Sum.elim_inl]
  have up : ∀ x, u0 (e (e.symm x)) = u0 x := fun x => by rw [OrderIso.apply_symm_apply]
  have zp : ∀ x, z0 (e (e.symm x)) = z0 x := fun x => by rw [OrderIso.apply_symm_apply]
  have qs : ∀ j f, q j = some f → ∃ p : O × Fin 4, e j = .inl p ∧ p.1 = f := fun j f h => by
    simp only [q] at h
    rcases hj : e j with p | b <;> rw [hj] at h
    · exact ⟨p, rfl, Option.some.inj h⟩
    · simp at h
  have g2 : (0 : ℝ) < (γ : ℝ) ^ 2 := by positivity
  refine ⟨_, l, 400 / (γ : ℝ) ^ 2, γ, fun j => u0 (e j), fun j => z0 (e j), q, ⟨l0.ne', γ0, γ1.le, by rw [div_mul_cancel₀ _ g2.ne'], fun i j h => by linarith [γ2 i j h], fun j => ?_, fun j f h => ?_, fun j h => ?_, fun o => ?_, ?_, ?_⟩, ⟨h3, fun j f h o ho => ?_⟩, aq l, ?_, fun j => ?_, fun j => ?_⟩
  · rcases e j with p | b
    · exact (h2 p).le
    · show |(0 : ℝ)| ≤ _; norm_num
  · obtain ⟨p, hp, -⟩ := qs j f h
    show |u0 (e j) ^ 2 - 1| ≤ _
    rw [hp]
    show |ux n s t l p ^ 2 - 1| ≤ _
    have a := abs_lt.1 (h1 p)
    unfold ux
    have : (s p.1 + (l : ℝ) * tp n t l p) ^ 2 - 1 = 2 * s p.1 * (l * tp n t l p) + (l * tp n t l p) ^ 2 := by linear_combination s2 p.1
    rw [this]
    generalize (l : ℝ) * tp n t l p = y at a
    rcases hs p.1 with h | h <;> rw [h, abs_le] <;> constructor <;> nlinarith [a.1, a.2]
  · simp only [q] at h
    rcases hj : e j with p | b <;> rw [hj] at h
    · simp at h
    · show u0 (.inr b) ^ 2 = _ ∧ z0 (.inr b) = 0
      refine ⟨?_, rfl⟩
      show (if b then (9 / 10 : ℝ) else -(9 / 10)) ^ 2 = _
      cases b <;> norm_num
  · refine ⟨fun i => e.symm (.inl (o, i)), fun i => qp _, ?_⟩
    simp only [up, zp]
    have nu : ∀ i i' : Fin 4, i ≠ i' → u0 (.inl (o, i)) ≠ u0 (.inl (o, i')) := fun i i' h k => h (congrArg Prod.snd (Sum.inl_injective (ui k)))
    refine ⟨nu _ _ (by decide), nu _ _ (by decide), nu _ _ (by decide), by simp [z0, zx], by simp [z0, zx], ?_⟩
    show zx r l (o, 3) ≠ zx r l (o, 0)
    simp only [zx, ite_true]
    rw [ite_eq_right (by decide)]
    intro k
    have := mul_left_cancel₀ l0.ne' k
    have : (l : ℝ) ^ 2 = 0 := by linarith
    exact pow_ne_zero 2 l0.ne' this
  · refine ⟨e.symm (.inr false), ?_⟩
    simp only [up, u0, Sum.elim_inr]; norm_num
  · refine ⟨e.symm (.inr true), ?_⟩
    simp only [up, u0, Sum.elim_inr]; norm_num
  · obtain ⟨p, hp, rfl⟩ := qs j f h
    show 0 < gm _ (u0 (e j)) (z0 (e j)) - gm _ (u0 (e j)) (z0 (e j))
    rw [hp]
    have := mul_pos (pow_pos l0 2) (h4 o p ho)
    have eq : gm (gg l F o) (u0 (.inl p)) (z0 (.inl p)) - gm (gg l F p.1) (u0 (.inl p)) (z0 (.inl p)) = (l : ℝ) ^ 2 * P o p l := by
      show gm (gg l F o) (ux n s t l p) (zx r l p) - gm (gg l F p.1) (ux n s t l p) (zx r l p) = _
      have := s2 p.1
      simp only [gm, gg, P, ux, zx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination ((l : ℝ) * (F o 1 - F p.1 1)) * this
    rw [eq]; exact this
  · have := aq (400 / γ ^ 2)
    push_cast at this; exact this
  · show IsAlgebraic ℚ (u0 (e j))
    rcases e j with p | b
    · exact au p
    · show IsAlgebraic ℚ (if b then (9 / 10 : ℝ) else -(9 / 10))
      cases b
      · have := aq (-(9 / 10)); push_cast at this; simpa using this
      · have := aq (9 / 10); push_cast at this; simpa using this
  · show IsAlgebraic ℚ (z0 (e j))
    rcases e j with p | b
    · exact az p
    · have := aq 0; rwa [Rat.cast_zero] at this

end PT4.Fb
