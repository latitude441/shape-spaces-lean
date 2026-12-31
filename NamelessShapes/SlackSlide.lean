/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorCompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The slack matrix after an exchange of two rows

=== HAND PROOF
`x_i` are vectors that span a space of dimension `n`, `y_k` forms, `S(i,k) = y_k(x_i) ≥ 0`. Let `σ` be an involution of the columns such that `σ` and the exchange of two rows `a`, `b` keep the zeros of `S`, and let each column have a zero in the row `a` or in the row `b` (`Swap`).
Let `c_k = S(a,k) + S(b,k)`. For `c_k ≠ 0` let `r_k = c_k/c_(σ k)`. For `t ≥ 0` move `x_a` and `x_b` towards each other: `X_a = α x_a + β x_b`, `X_b = β x_a + α x_b` with `α = (2+t)/(2+2t)`, `β = t/(2+2t)`, and let `Y_k = (1 + t/2) y_k - (t/2) r_k y_(σ k)`, and `Y_k = y_k` if `c_k = 0`. A calculation with the zeros in the rows `a`, `b` gives `Y_k(X_i) = S(i,k) + t D(i,k)`, where
`D(i,k) = (S(i,k) - r_k S(i,σ k))/2` for `i ≠ a, b` and `c_k ≠ 0`, and `D(i,k) = 0` otherwise. So this matrix has rank at most `n`, and `D` is zero where `S` is zero.
Case 1: `D ≥ 0`. Since `D(i,σ k) r_k = - D(i,k)`, `D = 0`. Take a column `k` with `S(a,k) = 0 ≠ S(b,k)`. Then `y_k` and `r_k y_(σ k)` agree at all `x_i`, `i ≠ a, b`, and their difference is negative at `x_a` and positive at `x_b`: this is `Sep`.
Case 2: some entry of `D` is negative. Let `T` be the first `t` at which an entry `(i_0,k_0)` that is not zero in `S` becomes zero. For `t < T` the matrix has the zeros of `S`. If a second row `i_1 ≠ a, b` is not zero in the column `k_0` for `t = T`, then the cycle ratio of the rows `i_0`, `i_1` and the columns `k_0`, `σ k_0` tends to zero for `t → T`: this is `Esc`. If there is no such row, then `S(i,k_0) = ρ S(i,σ k_0)` for all `i ≠ a, b` with one `ρ > 0`, and `Sep` follows as in case 1.
`Sep.map`: a form `N` with `N(x_a) < 0 < N(x_b)` that is zero at the other `x_i` gives the linear map that fixes the kernel of `N` and exchanges the rays of `x_a` and `x_b`.

=== FIDELITY
Internal lemmas on matrices and vectors, not printed in the paper. `Swap S a b σ`: `σ` and the exchange of `a` and `b` keep the zero pattern of `S`, and each column has a zero in one of the two rows. `Sep x a b`: a form is zero at each `x_i` with `i ≠ a, b`, negative at `x_a`, positive at `x_b`.
`Swap.slide` says: either there is an escaping family `Esc` (the notion of the library for Theorem E: a curve of matrices with the rank and the zeros of `S` on `[0,T)` along which a cycle ratio tends to `0`), or `Sep`.

Fidelity. The lemmas of this file are steps of the proof of `theorem_E_sharp` and no printed statements.
-/


/-! # The slide of two vertices, or of two facets -/

open Module Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.GConv (Fac)
open PT4.M4

namespace NamelessShapes.Reflections

section core

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

/-- The exchange of the rows `a`, `b` and the exchange `σ` of the columns keep the zeros of the matrix `S`, and each column has a zero in the row `a` or in the row `b`. -/
structure Swap (S : ι → κ → ℝ) (a b : ι) (σ : κ → κ) : Prop where
  ne : a ≠ b
  inv : ∀ k, σ (σ k) = k
  fix : ∀ k, S a k = 0 → S b k = 0 → σ k = k
  other : ∀ k i, i ≠ a → i ≠ b → (S i (σ k) = 0 ↔ S i k = 0)
  swap : ∀ k, S a (σ k) = 0 ↔ S b k = 0
  cov : ∀ k, S a k = 0 ∨ S b k = 0

variable {x : ι → E} {y : κ → Dual ℝ E} {a b : ι} {σ : κ → κ}

omit [Fintype ι] [Fintype κ] in
theorem Swap.swap' {S : ι → κ → ℝ} (H : Swap S a b σ) (k : κ) : S b (σ k) = 0 ↔ S a k = 0 := by
  have := H.swap (σ k); rw [H.inv] at this; exact this.symm

/-- a form that is zero at all vertices other than `a`, `b` and has opposite signs at `a` and `b` -/
def Sep (x : ι → E) (a b : ι) : Prop := ∃ N : Dual ℝ E, (∀ i, i ≠ a → i ≠ b → N (x i) = 0) ∧ N (x a) < 0 ∧ 0 < N (x b)

theorem Swap.sep (C : Cfg x y) (H : Swap (sl x y) a b σ) (k : κ) (hc : ¬ (y k (x a) = 0 ∧ y k (x b) = 0)) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ i, i ≠ a → i ≠ b → y k (x i) = ρ * y (σ k) (x i)) : Sep x a b := by
  have pos : ∀ i l, y l (x i) ≠ 0 → 0 < y l (x i) := fun i l q => lt_of_le_of_ne (C.nn i l) q.symm
  have s1 : y (σ k) (x a) = 0 ↔ y k (x b) = 0 := H.swap k
  have s2 : y (σ k) (x b) = 0 ↔ y k (x a) = 0 := H.swap' k
  rcases H.cov k with q | q
  · have q : y k (x a) = 0 := q
    have q' : y k (x b) ≠ 0 := fun e => hc ⟨q, e⟩
    refine ⟨y k - ρ • y (σ k), fun i h1 h2 => ?_, ?_, ?_⟩
    · show y k (x i) - ρ * y (σ k) (x i) = 0; rw [h i h1 h2, sub_self]
    · show y k (x a) - ρ * y (σ k) (x a) < 0
      have := mul_pos hρ (pos a (σ k) fun e => q' (s1.1 e)); rw [q]; linarith
    · show 0 < y k (x b) - ρ * y (σ k) (x b)
      rw [s2.2 q, mul_zero, sub_zero]; exact pos _ _ q'
  · have q : y k (x b) = 0 := q
    have q' : y k (x a) ≠ 0 := fun e => hc ⟨e, q⟩
    refine ⟨ρ • y (σ k) - y k, fun i h1 h2 => ?_, ?_, ?_⟩
    · show ρ * y (σ k) (x i) - y k (x i) = 0; rw [h i h1 h2, sub_self]
    · show ρ * y (σ k) (x a) - y k (x a) < 0
      rw [s1.2 q, mul_zero, zero_sub]; linarith [pos _ _ q']
    · show 0 < ρ * y (σ k) (x b) - y k (x b)
      have := mul_pos hρ (pos b (σ k) fun e => q' (s2.1 e)); rw [q]; linarith

/-- **The slide.** Move the vectors of `a` and `b` towards each other. Either this is an escaping family, or all other vertices lie in a hyperplane that separates `a` from `b`. -/
theorem Swap.slide [FiniteDimensional ℝ E] (C : Cfg x y) {n : ℕ} (hd : finrank ℝ E = n) (H : Swap (sl x y) a b σ) : Esc n (sl x y) ∨ Sep x a b := by
  classical
  let S : ι → κ → ℝ := sl x y
  have S0 : ∀ i k, 0 ≤ S i k := fun i k => C.nn i k
  let c : κ → ℝ := fun k => S a k + S b k
  have c0 : ∀ k, c k = 0 ↔ S a k = 0 ∧ S b k = 0 := fun k => ⟨fun h => ⟨by have := S0 a k; have := S0 b k; have h : S a k + S b k = 0 := h; linarith, by have := S0 a k; have := S0 b k; have h : S a k + S b k = 0 := h; linarith⟩,
    fun h => by show S a k + S b k = 0; rw [h.1, h.2, add_zero]⟩
  have cn : ∀ k, 0 ≤ c k := fun k => add_nonneg (S0 _ _) (S0 _ _)
  have cs : ∀ k, c k ≠ 0 → c (σ k) ≠ 0 := fun k h e => h ((c0 k).2 ⟨(H.swap' k).1 ((c0 _).1 e).2, (H.swap k).1 ((c0 _).1 e).1⟩)
  let r : κ → ℝ := fun k => c k / c (σ k)
  have rp : ∀ k, c k ≠ 0 → 0 < r k := fun k h => div_pos (lt_of_le_of_ne (cn k) h.symm) (lt_of_le_of_ne (cn _) (cs k h).symm)
  have rr : ∀ k, c k ≠ 0 → r (σ k) * r k = 1 := fun k h => by
    show c (σ k) / c (σ (σ k)) * (c k / c (σ k)) = 1
    rw [H.inv]; have := cs k h; field_simp
  let D : ι → κ → ℝ := fun i k => if i = a ∨ i = b ∨ c k = 0 then 0 else (S i k - r k * S i (σ k)) / 2
  have Dv : ∀ i k, i ≠ a → i ≠ b → c k ≠ 0 → D i k = (S i k - r k * S i (σ k)) / 2 := fun i k h1 h2 h3 => ite_eq_right (by tauto)
  have D0 : ∀ i k, (i = a ∨ i = b ∨ c k = 0) → D i k = 0 := fun i k h => ite_eq_left h
  have Dz : ∀ i k, S i k = 0 → D i k = 0 := fun i k h => by
    by_cases q : i = a ∨ i = b ∨ c k = 0
    · exact D0 i k q
    · push Not at q
      have h2 : S i (σ k) = 0 := (H.other k i q.1 q.2.1).2 h
      rw [Dv i k q.1 q.2.1 q.2.2, h, h2]; ring
  -- some column is zero at a and not at b
  obtain ⟨k₁, k1a, k1b⟩ : ∃ k, S a k = 0 ∧ S b k ≠ 0 := by
    by_contra q; push Not at q; exact H.ne (C.irrd a b q)
  have c1 : c k₁ ≠ 0 := fun h => k1b ((c0 _).1 h).2
  by_cases hneg : ∃ i k, D i k < 0
  swap
  · push Not at hneg
    right
    refine H.sep C k₁ (fun h => k1b h.2) (r k₁) (rp _ c1) fun i h1 h2 => ?_
    have e1 := hneg i k₁
    have e2 := hneg i (σ k₁)
    rw [Dv i _ h1 h2 c1] at e1
    rw [Dv i _ h1 h2 (cs _ c1), H.inv] at e2
    have e3 := mul_nonneg (rp _ c1).le e2
    have e4 : r k₁ * ((S i (σ k₁) - r (σ k₁) * S i k₁) / 2) = (r k₁ * S i (σ k₁) - (r (σ k₁) * r k₁) * S i k₁) / 2 := by ring
    rw [e4, rr _ c1] at e3
    show S i k₁ = r k₁ * S i (σ k₁)
    linarith
  · obtain ⟨i', k', hik'⟩ := hneg
    let P := (Finset.univ : Finset (ι × κ)).filter fun q => D q.1 q.2 < 0
    have hP : P.Nonempty := ⟨(i', k'), by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hik'⟩
    obtain ⟨⟨i0, k0⟩, hq, hmin⟩ := P.exists_min_image (fun q => S q.1 q.2 / -D q.1 q.2) hP
    have D1 : D i0 k0 < 0 := (Finset.mem_filter.1 hq).2
    have S1 : S i0 k0 ≠ 0 := fun h => by rw [Dz _ _ h] at D1; exact lt_irrefl _ D1
    have S2 : 0 < S i0 k0 := lt_of_le_of_ne (S0 _ _) S1.symm
    have q0 : ¬ (i0 = a ∨ i0 = b ∨ c k0 = 0) := fun h => by rw [D0 _ _ h] at D1; exact lt_irrefl _ D1
    push Not at q0
    obtain ⟨i0a, i0b, ck0⟩ := q0
    set T := S i0 k0 / -D i0 k0 with hT
    have T0 : 0 < T := div_pos S2 (by linarith)
    have T1 : ∀ i k, D i k < 0 → T * -D i k ≤ S i k := fun i k h => by
      have := hmin (i, k) (by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
      exact (le_div_iff₀ (by linarith)).1 this
    have zT : S i0 k0 + T * D i0 k0 = 0 := by
      have : T * -D i0 k0 = S i0 k0 := div_mul_cancel₀ _ (by linarith)
      linarith
    by_cases hv : ∃ i, i ≠ a ∧ i ≠ b ∧ S i k0 ≠ 0 ∧ S i k0 + T * D i k0 ≠ 0
    · left
      obtain ⟨i1, i1a, i1b, i1S, i1M⟩ := hv
      have Ds : 0 < D i0 (σ k0) := by
        have e : D i0 (σ k0) * r k0 = -D i0 k0 := by
          rw [Dv _ _ i0a i0b ck0, Dv _ _ i0a i0b (cs _ ck0), H.inv]
          have := rr _ ck0
          linear_combination (-(S i0 k0) / 2) * this
        have : 0 < D i0 (σ k0) * r k0 := by rw [e]; linarith
        exact pos_of_mul_pos_left this (rp _ ck0).le
      refine ⟨T, fun t i k => S i k + t * D i k, T0, fun i k => by fun_prop, fun i k => by show S i k + 0 * D i k = S i k; ring, fun t t0 tT => ⟨?_, fun i k => ⟨fun h => ?_, fun h => ?_⟩⟩,
        2, ![i0, i1], ![k0, σ k0], Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
      · -- the rank
        have τ0 : (1 + t) ≠ 0 := by positivity
        let α : ℝ := (2 + t) / (2 * (1 + t))
        let β : ℝ := t / (2 * (1 + t))
        let X : ι → E := fun i => if i = a then α • x a + β • x b else if i = b then β • x a + α • x b else x i
        let Y : κ → Dual ℝ E := fun k => if c k = 0 then y k else ((2 + t) / 2) • y k - (t / 2 * r k) • y (σ k)
        have h := Rk.of_dual hd X Y
        have e : (fun i k => Y k (X i)) = fun i k => S i k + t * D i k := by
          funext i k
          have Sd : ∀ i k, y k (x i) = S i k := fun _ _ => rfl
          by_cases hc : c k = 0
          · have hY : Y k = y k := ite_eq_left hc
            rw [hY, D0 i k (Or.inr (Or.inr hc)), mul_zero, add_zero]
            obtain ⟨u1, u2⟩ := (c0 k).1 hc
            by_cases ia : i = a
            · subst ia
              have hX : X i = α • x i + β • x b := ite_eq_left rfl
              rw [hX, map_add, map_smul, map_smul, Sd, Sd, u1, u2]; simp
            · by_cases ib : i = b
              · subst ib
                have hX : X i = β • x a + α • x i := (ite_eq_right ia).trans (ite_eq_left rfl)
                rw [hX, map_add, map_smul, map_smul, Sd, Sd, u1, u2]; simp
              · have hX : X i = x i := (ite_eq_right ia).trans (ite_eq_right ib)
                rw [hX]; exact Sd i k
          · have hY : ∀ z, Y k z = (2 + t) / 2 * y k z - t / 2 * r k * y (σ k) z := fun z => by
              have : Y k = ((2 + t) / 2) • y k - (t / 2 * r k) • y (σ k) := ite_eq_right hc
              rw [this]; rfl
            have rc : r k * c (σ k) = c k := div_mul_cancel₀ _ (cs k hc)
            by_cases ia : i = a
            · subst ia
              have hX : X i = α • x i + β • x b := ite_eq_left rfl
              rw [D0 i k (Or.inl rfl), hX, map_add, map_smul, map_smul, hY, hY, Sd, Sd, Sd, Sd]
              rcases H.cov k with q | q
              · have q : S i k = 0 := q
                have q2 : S b (σ k) = 0 := (H.swap' k).2 q
                have e1 : c k = S b k := by show S i k + S b k = _; rw [q, zero_add]
                have e2 : c (σ k) = S i (σ k) := by show S i (σ k) + S b (σ k) = _; rw [q2, add_zero]
                rw [e1, e2] at rc
                rw [q, q2, ← rc]; simp only [α, β, smul_eq_mul]; field_simp; ring
              · have q : S b k = 0 := q
                have q2 : S i (σ k) = 0 := (H.swap k).2 q
                have e1 : c k = S i k := by show S i k + S b k = _; rw [q, add_zero]
                have e2 : c (σ k) = S b (σ k) := by show S i (σ k) + S b (σ k) = _; rw [q2, zero_add]
                rw [e1, e2] at rc
                rw [q, q2, ← rc]; simp only [α, β, smul_eq_mul]; field_simp; ring
            · by_cases ib : i = b
              · subst ib
                have hX : X i = β • x a + α • x i := (ite_eq_right ia).trans (ite_eq_left rfl)
                rw [D0 i k (Or.inr (Or.inl rfl)), hX, map_add, map_smul, map_smul, hY, hY, Sd, Sd, Sd, Sd]
                rcases H.cov k with q | q
                · have q : S a k = 0 := q
                  have q2 : S i (σ k) = 0 := (H.swap' k).2 q
                  have e1 : c k = S i k := by show S a k + S i k = _; rw [q, zero_add]
                  have e2 : c (σ k) = S a (σ k) := by show S a (σ k) + S i (σ k) = _; rw [q2, add_zero]
                  rw [e1, e2] at rc
                  rw [q, q2, ← rc]; simp only [α, β, smul_eq_mul]; field_simp; ring
                · have q : S i k = 0 := q
                  have q2 : S a (σ k) = 0 := (H.swap k).2 q
                  have e1 : c k = S a k := by show S a k + S i k = _; rw [q, add_zero]
                  have e2 : c (σ k) = S i (σ k) := by show S a (σ k) + S i (σ k) = _; rw [q2, zero_add]
                  rw [e1, e2] at rc
                  rw [q, q2, ← rc]; simp only [α, β, smul_eq_mul]; field_simp; ring
              · have hX : X i = x i := (ite_eq_right ia).trans (ite_eq_right ib)
                rw [hX, hY, Dv i k ia ib hc, Sd, Sd]; ring
        rw [e] at h
        exact h
      · show S i k + t * D i k = 0
        have h : S i k = 0 := h
        rw [h, Dz i k h]; ring
      · show 0 < S i k + t * D i k
        have h : 0 < S i k := lt_of_le_of_ne (S0 i k) (Ne.symm h)
        by_cases q : D i k < 0
        · have := T1 i k q
          have : t * -D i k < T * -D i k := mul_lt_mul_of_pos_right tT (by linarith)
          linarith
        · have := mul_nonneg t0 (not_lt.1 q); linarith
      · intro j; fin_cases j
        · exact S1
        · exact fun e => i1S ((H.other k0 i1 i1a i1b).1 e)
      · intro j; fin_cases j
        · exact fun e => S1 ((H.other k0 i0 i0a i0b).1 e)
        · exact i1S
      · rw [Fin.prod_univ_two]
        show (S i0 k0 + T * D i0 k0) * _ = 0
        rw [zT, zero_mul]
      · rw [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
        show (S i0 (σ k0) + T * D i0 (σ k0)) * (S i1 k0 + T * D i1 k0) ≠ 0
        exact mul_ne_zero (add_pos_of_nonneg_of_pos (S0 _ _) (mul_pos T0 Ds)).ne' i1M
    · right
      push Not at hv
      refine H.sep C k0 (fun h => ck0 ((c0 _).2 h)) (T / 2 * r k0 / (1 + T / 2)) (div_pos (mul_pos (by linarith) (rp _ ck0)) (by linarith)) fun i h1 h2 => ?_
      have e : S i k0 + T * D i k0 = 0 := by
        by_cases q : S i k0 = 0
        · rw [q, Dz _ _ q]; ring
        · exact hv i h1 h2 q
      rw [Dv i k0 h1 h2 ck0] at e
      show S i k0 = _ * S i (σ k0)
      have : (1 + T / 2) ≠ 0 := by positivity
      field_simp
      linear_combination 2 * e

omit [Fintype ι] in
/-- a linear involution that exchanges the rays of `a` and `b` and fixes the other vertices -/
theorem Sep.map {x : ι → E} (H : Sep x a b) : ∃ (R : E ≃ₗ[ℝ] E) (p q : ℝ), 0 < p ∧ 0 < q ∧ (∀ i, i ≠ a → i ≠ b → R (x i) = x i) ∧ R (x a) = p • x b ∧ R (x b) = q • x a := by
  obtain ⟨N, h0, ha, hb⟩ := H
  have ha' := ha.ne; have hb' := hb.ne'
  have two : N ((N (x b))⁻¹ • x b + (N (x a))⁻¹ • x a) = 2 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hb', inv_mul_cancel₀ ha']; norm_num
  have hp : 0 < -N (x a) * (N (x b))⁻¹ := mul_pos (by linarith) (inv_pos.2 hb)
  have hq : 0 < N (x b) * (-(N (x a)))⁻¹ := mul_pos hb (inv_pos.2 (by linarith))
  refine ⟨Module.reflection two, _, _, hp, hq, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [Module.reflection_apply, h0 i h1 h2, zero_smul, sub_zero]
  · rw [Module.reflection_apply, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha', one_smul]; module
  · rw [Module.reflection_apply, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, inv_neg]; module

end core

end NamelessShapes.Reflections
