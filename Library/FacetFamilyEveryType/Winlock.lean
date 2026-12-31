/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Wincaps
public import Library.FacetEveryType.Wincaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The rational window is a window.
`exp_winR`: the rows, the rational columns, the caps and the pins are a window (`PT4.Fb.Win`) for the vectors W_g = (x^2-1) + (z^2-18) + g0 x + g1 (x^2-1) + g2 z + g3, if each W is >= 0 at the pins with constant zeros, each W is 0 at four pins in general position, and condition (6) (`lat`) holds.
`four_eqR`: a form that is 0 at the cells s = 0 (row -7), s = -3, er (row -6), s = 4 (row -5) is a multiple of Y+: with e2 = k Al K^2, e1 = f1 K - 2 u e2 the two equations of the row -6 give f1 = k Be, then the other two give the rest. The pin is known from the two sides at its column (their other ends are different) and its two caps.

Notes on the statements. For all K, gap in the ranges of `Ex`. No cited theorem, no table.

=== STATEMENTS
* four_eqR, lock, exp_winR : The rows, the rational columns, the caps and the pins are a window in the sense of `PT4.Fb.Win` for the vectors W_g = (x^2-1) + (z^2-18) + g0 x + g1 (x^2-1) + g2 z + g3, if each W is non-negative at the pins with constant zeros and is 0 at four pins in general position, and the windows of all states have one lattice (`exp_winR`).
* cen : The centre of a cap is near its pin
* W_val4 : W is > 0 at each valid cell
* valid : a cell of the own columns is valid if the two own caps are >= 0
* pin : The pin is known from the two sides at its column and its two caps
-/

/-! # Facet family every type: winlock

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_pt sv_reg sv_cl T_A T_B T_C)

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Fb (Rg bx sdv Win)

open PT4.Pb (Wc4 Wv4 Wv4_eq Wc4_T Wc4_F W_pos4 kw_four4)

theorem qv_0 (a : ℝ) : qv a 0 = 0 := by unfold qv; ring

theorem ofs_2 (K a b : ℝ) : ofs K a b 2 = 0 := by show (0 : ℝ) / K = 0; exact zero_div K

section one

variable {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ}

theorem Dp_P (hK : K ≠ 0) (j : Fin m) (x : ℝ) (q : ℝ × ℝ) : T (pt x) q (Dc K u a b (j, true)).vec = qv (a j) (K * (x - u j)) + (q.2 + (7 - a j) * q.1 - 7 * a j) := by
  rw [Dp_T hK]; simp only [qv, pt]; ring

theorem Dm_P (hK : K ≠ 0) (j : Fin m) (x : ℝ) (q : ℝ × ℝ) : T (pt x) q (Dc K u a b (j, false)).vec = qv (b j) (21 / 20 * (K * (x - u j))) + (q.2 - (7 - b j) * q.1 - 7 * b j) := by
  rw [Dm_T hK]; simp only [qv, pt]; ring

theorem Ex.laT (E : Ex K γ u a b) (j : Fin m) : (Dc K u a b (j, true)).la ≤ 97 / 100 * K ^ 2 := by
  have := (AlBe (E.ra j)).2.1; have := sq_nonneg K
  show K ^ 2 * Al (a j) ≤ _; nlinarith

theorem Ex.laF (E : Ex K γ u a b) (j : Fin m) : 98 / 100 * K ^ 2 < (Dc K u a b (j, false)).la := by
  have := (AlBe (E.rb j)).1; have : 0 < K ^ 2 := by have := E.K0; positivity
  show _ < (21 / 20 * K) ^ 2 * Al (b j); nlinarith

theorem Ex.laD (E : Ex K γ u a b) (k : Fin m × Bool) : 100 < (Dc K u a b k).la := by
  have K2 : 900 ≤ K ^ 2 := by nlinarith [E.K0]
  obtain ⟨j, _ | _⟩ := k
  · have := E.laF j; linarith
  · have := (AlBe (E.ra j)).1
    show 100 < K ^ 2 * Al (a j); nlinarith

/-- the centre of a cap is near its pin -/
theorem Ex.cen (E : Ex K γ u a b) (k : Fin m × Bool) : |(Dc K u a b k).c - u k.1| ≤ γ / 4 := by
  have K0 := E.K0; have K1 := E.K1
  have key : ∀ (K' a : ℝ), K ≤ K' → Rg a → |Be a / (2 * K' * Al a)| ≤ γ / 4 := fun K' a hk ha => by
    obtain ⟨h1, h2, h3, h4⟩ := AlBe ha
    have p : 0 < 2 * K' * Al a := by
      have := Al0 a
      have : 0 < K' := by linarith
      positivity
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    have b1 : |Be a| ≤ 1 / 84 := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : K * γ ≤ K' * γ := mul_le_mul_of_nonneg_right hk E.γ0.le
    have k2 : 30 * (79 / 84) ≤ K' * γ * Al a := mul_le_mul (by linarith) h1 (by norm_num) (by linarith)
    have : γ / 4 * (2 * K' * Al a) = K' * γ * Al a / 2 := by ring
    rw [this]; linarith
  obtain ⟨j, _ | _⟩ := k
  · show |u j - Be (b j) / (2 * (21 / 20 * K) * Al (b j)) - u j| ≤ _
    rw [sub_sub_cancel_left, abs_neg]; exact key _ _ (by linarith) (E.rb j)
  · show |u j - Be (a j) / (2 * K * Al (a j)) - u j| ≤ _
    rw [sub_sub_cancel_left, abs_neg]; exact key _ _ le_rfl (E.ra j)

theorem cl_le (E : Ex K γ u a b) {t : ℕ} (ht : t < 7 * m + 2) : |cl K u a b t| ≤ 5 := by
  rcases cl_cases (K := K) (u := u) (a := a) (b := b) ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨j, i, rfl⟩
  · rw [e]; norm_num
  · rw [e]; norm_num
  · have h0 : 7 * (j : ℕ) + i + 1 - 1 < 7 * m := by have := j.2; have := i.2; omega
    have := E.rng ⟨_, h0⟩
    have e : cl K u a b (7 * j + i + 1) = cx K u a b ⟨_, h0⟩ := by unfold cl Fb.bx; rw [ite_eq_right (by omega), dite_eq_left h0]
    rw [e]; linarith

/-- W is > 0 at each valid cell -/
theorem W_val4 (E : Ex K γ u a b) {g : Fin 4 → ℝ} (hg : ∀ i, |g i| ≤ 1 / 100) {t r : ℕ} (ht : t < 7 * m + 2) (hr : r < 17) (h : ∀ k, 0 ≤ (Dc K u a b k).F (cl K u a b t) (-8 + (r : ℝ))) : 0 < (Wc4 g).F (cl K u a b t) (-8 + (r : ℝ)) := by
  have r1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have r2 : (r : ℝ) ≤ 16 := by exact_mod_cast (by omega : r ≤ 16)
  refine W_pos4 hg (cl_le E ht) (by rw [abs_le]; constructor <;> linarith) ?_
  rcases cl_cases (K := K) (u := u) (a := a) (b := b) ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨j, i, rfl⟩
  · left; rw [e]; norm_num
  · left; rw [e]; norm_num
  · right
    rw [cl_in] at h
    by_cases k : 4 ≤ r ∧ r ≤ 12
    · exfalso
      have h1 := h (j, true); have h2 := h (j, false)
      rw [(E.own j i r).1] at h1; rw [(E.own j i r).2] at h2
      rcases cover (E.ra j) (E.rb j) i k.1 k.2 with q | q <;> linarith
    · rcases (by omega : r ≤ 3 ∨ 13 ≤ r) with q | q
      · have : (r : ℝ) ≤ 3 := by exact_mod_cast q
        nlinarith
      · have : (13 : ℝ) ≤ r := by exact_mod_cast q
        nlinarith

/-- a cell of the own columns is valid if the two own caps are >= 0 -/
theorem Ex.valid (E : Ex K γ u a b) (j : Fin m) (i : Fin 7) (r : ℕ) (h1 : 0 ≤ vp (a j) (b j) i r) (h2 : 0 ≤ vm (a j) (b j) i r) (k : Fin m × Bool) : 0 ≤ (Dc K u a b k).F (cl K u a b (7 * j + i + 1)) (-8 + (r : ℝ)) := by
  rw [cl_in]
  obtain ⟨j', s⟩ := k
  by_cases h : j = j'
  · subst h
    cases s
    · rw [(E.own j i r).2]; exact h2
    · rw [(E.own j i r).1]; exact h1
  · exact (E.pos_far (j', s) (E.away h i)).le

/-- the four equations of a cap -/
theorem four_eqR {K a u : ℝ} (hK : K ≠ 0) (ha : Rg a) {e0 e1 e2 e3 e4 : ℝ} (q1 : e0 + u * e1 + u ^ 2 * e2 + -7 * e3 + 49 * e4 = 0) (q2 : e0 + (u + -3 / K) * e1 + (u + -3 / K) ^ 2 * e2 + -6 * e3 + 36 * e4 = 0)
    (q3 : e0 + (u + er a / K) * e1 + (u + er a / K) ^ 2 * e2 + -6 * e3 + 36 * e4 = 0) (q4 : e0 + (u + 4 / K) * e1 + (u + 4 / K) ^ 2 * e2 + -5 * e3 + 25 * e4 = 0) :
    ∃ k, e0 = k * (Al a * K ^ 2 * u ^ 2 - Be a * K * u - 7 * a) ∧ e1 = k * (-(2 * Al a * K ^ 2 * u) + Be a * K) ∧ e2 = k * (Al a * K ^ 2) ∧ e3 = k * (7 - a) ∧ e4 = k := by
  have A0 := (Al0 a).ne'
  obtain ⟨k, hk⟩ : ∃ k, e2 = k * (Al a * K ^ 2) := ⟨e2 / (Al a * K ^ 2), by field_simp⟩
  obtain ⟨f1, hf⟩ : ∃ f1, e1 = f1 * K - 2 * u * e2 := ⟨(e1 + 2 * u * e2) / K, by field_simp; ring⟩
  have ev : ∀ s, e0 + (u + s / K) * e1 + (u + s / K) ^ 2 * e2 = e0 + u * e1 + u ^ 2 * e2 + f1 * s + k * Al a * s ^ 2 := fun s => by
    rw [hf, hk]; field_simp; ring
  rw [ev] at q2 q3 q4
  obtain ⟨r1, -⟩ := er_bd ha
  have c0 : (er a + 3) * (f1 - k * Al a * (3 - er a)) = 0 := by linear_combination q3 - q2
  have c1 : f1 = k * Be a := by
    have h := (mul_eq_zero.1 c0).resolve_left (by linarith)
    have : Al a * (3 - er a) = Be a := by unfold er; field_simp; ring
    linear_combination h + k * this
  have v1 := qv_m ha; have v2 := qv_4 ha
  unfold qv at v1 v2
  rw [c1] at q2 q4
  have c2 : k * (6 + a) + e3 - 13 * e4 = 0 := by linear_combination q2 - q1 - k * v1
  have c3 : k * (2 * (5 + a)) + 2 * e3 - 24 * e4 = 0 := by linear_combination q4 - q1 - k * v2
  have c4 : e4 = k := by linarith
  have c5 : e3 = k * (7 - a) := by rw [c4] at c2; linarith
  have c6 : e1 = k * (-(2 * Al a * K ^ 2 * u) + Be a * K) := by rw [hf, c1, hk]; ring
  refine ⟨k, ?_, c6, hk, c5, c4⟩
  rw [c4, c5, c6, hk] at q1
  linear_combination q1

theorem Ex.lock (E : Ex K γ u a b) (k : Fin m × Bool) (e : E5) (h : ∀ t r : ℕ, t < 7 * m + 2 → r < 17 → (Dc K u a b k).F (cl K u a b t) (-8 + (r : ℝ)) = 0 → (∀ k', 0 ≤ (Dc K u a b k').F (cl K u a b t) (-8 + (r : ℝ))) → T (pt (cl K u a b t)) (pt (-8 + (r : ℝ))) e = 0) :
    ∃ l : ℝ, e = l • (Dc K u a b k).vec := by
  have K0 := E.K0; have Kn := E.Kn
  obtain ⟨j, s⟩ := k
  obtain ⟨c0, c1, c2, ⟨c3, c3'⟩, c4, c5, c6⟩ := cp_facts (E.ra j) (E.rb j)
  obtain ⟨d0, d1, d2, d3, ⟨d4, d4'⟩, d5, d6⟩ := cm_facts (E.ra j) (E.rb j)
  obtain ⟨a1, a2⟩ := E.ra j
  obtain ⟨b1, b2⟩ := E.rb j
  have j2 := j.2
  cases s
  · have get : ∀ (i : Fin 7) (r : ℕ), r < 17 → vm (a j) (b j) i r = 0 → 0 ≤ vp (a j) (b j) i r → e 0 + (u j + ofs K (a j) (b j) i) * e 1 + (u j + ofs K (a j) (b j) i) ^ 2 * e 2 + (-8 + (r : ℝ)) * e 3 + (-8 + (r : ℝ)) ^ 2 * e 4 = 0 := by
      intro i r hr h0 h1
      have := h (7 * j + i + 1) r (by have := i.2; omega) hr (by rw [cl_in, (E.own j i r).2]; exact h0) (E.valid j i r h1 h0.ge)
      rw [cl_in] at this; exact this
    have q1 := get 2 15 (by norm_num) (by unfold vm; rw [d2]; push_cast; ring) (by unfold vp; rw [c2]; push_cast; linarith)
    have q2 := get 1 14 (by norm_num) (by unfold vm; rw [d1]; push_cast; ring) (by unfold vp; rw [c1]; push_cast; linarith)
    have q3 := get 3 14 (by norm_num) (by unfold vm; rw [d3]; push_cast; ring) (by unfold vp; push_cast; linarith)
    have q4 := get 5 13 (by norm_num) (by unfold vm; rw [d5]; push_cast; ring) (by unfold vp; rw [c5]; push_cast; linarith)
    have o1 : ofs K (a j) (b j) 1 = -3 / (21 / 20 * K) := by show -(20 / 7) / K = _; field_simp; norm_num
    have o3 : ofs K (a j) (b j) 3 = er (b j) / (21 / 20 * K) := by show 20 / 21 * er (b j) / K = _; field_simp
    have o5 : ofs K (a j) (b j) 5 = 4 / (21 / 20 * K) := by show 80 / 21 / K = _; field_simp; norm_num
    rw [ofs_2] at q1; rw [o1] at q2; rw [o3] at q3; rw [o5] at q4
    push_cast at q1 q2 q3 q4
    obtain ⟨k, r0, r1, r2, r3, r4⟩ := four_eqR (K := 21 / 20 * K) (a := b j) (u := u j) (e0 := e 0) (e1 := e 1) (e2 := e 2) (e3 := -e 3) (e4 := e 4) (by positivity) ⟨b1, b2⟩ (by linear_combination q1) (by linear_combination q2) (by linear_combination q3) (by linear_combination q4)
    refine ⟨k, ?_⟩
    rw [Dm_v Kn]
    ext i
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact r0
    · exact r1
    · exact r2
    · linear_combination -r3
    · rw [r4]; ring
  · have get : ∀ (i : Fin 7) (r : ℕ), r < 17 → vp (a j) (b j) i r = 0 → 0 ≤ vm (a j) (b j) i r → e 0 + (u j + ofs K (a j) (b j) i) * e 1 + (u j + ofs K (a j) (b j) i) ^ 2 * e 2 + (-8 + (r : ℝ)) * e 3 + (-8 + (r : ℝ)) ^ 2 * e 4 = 0 := by
      intro i r hr h0 h1
      have := h (7 * j + i + 1) r (by have := i.2; omega) hr (by rw [cl_in, (E.own j i r).1]; exact h0) (E.valid j i r h0.ge h1)
      rw [cl_in] at this; exact this
    have q1 := get 2 1 (by norm_num) (by unfold vp; rw [c2]; push_cast; ring) (by unfold vm; rw [d2]; push_cast; linarith)
    have q2 := get 0 2 (by norm_num) (by unfold vp; rw [c0]; push_cast; ring) (by unfold vm; rw [d0]; push_cast; linarith)
    have q3 := get 4 2 (by norm_num) (by unfold vp; rw [c4]; push_cast; ring) (by unfold vm; push_cast; linarith)
    have q4 := get 6 3 (by norm_num) (by unfold vp; rw [c6]; push_cast; ring) (by unfold vm; rw [d6]; push_cast; linarith)
    have o0 : ofs K (a j) (b j) 0 = -3 / K := rfl
    have o4 : ofs K (a j) (b j) 4 = er (a j) / K := rfl
    have o6 : ofs K (a j) (b j) 6 = 4 / K := rfl
    rw [ofs_2] at q1; rw [o0] at q2; rw [o4] at q3; rw [o6] at q4
    push_cast at q1 q2 q3 q4
    obtain ⟨k, r0, r1, r2, r3, r4⟩ := four_eqR (K := K) (a := a j) (u := u j) (e0 := e 0) (e1 := e 1) (e2 := e 2) (e3 := e 3) (e4 := e 4) Kn ⟨a1, a2⟩ (by linear_combination q1) (by linear_combination q2) (by linear_combination q3) (by linear_combination q4)
    refine ⟨k, ?_⟩
    rw [Dp_v Kn]
    ext i
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · rw [r4]; ring

/-- the pin is known from the two sides at its column and its two caps -/
theorem Ex.pin (E : Ex K γ u a b) (j : Fin m) {z Z : ℝ} (ha : Z + (7 - a j) * z - 7 * a j = 0) (hb : Z - (7 - b j) * z - 7 * b j = 0) (L : Dual ℝ E5)
    (h1 : ∀ t, t + 1 < 7 * m + 2 → (t = 7 * j + 2 ∨ t = 7 * j + 3) → L (sdv (7 * m + 2) (cl K u a b) t) = 0) (h2 : ∀ k : Fin m × Bool, k.1 = j → L (Dc K u a b k).vec = 0) : ∃ l : ℝ, L = l • TL (pt (u j)) (z, Z) := by
  obtain ⟨a1, a2⟩ := E.ra j
  obtain ⟨b1, b2⟩ := E.rb j
  have j2 := j.2
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = cl K u a b (7 * j + 2) := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x3, x3 = cl K u a b (7 * j + 3 + 1) := ⟨_, rfl⟩
  have f2 : cl K u a b (7 * j + 3) = u j := by have := cl_in (K := K) (u := u) (a := a) (b := b) j 2; rw [ofs_2, add_zero] at this; exact this
  have f2' : cl K u a b (7 * j + 2 + 1) = u j := f2
  have lt : x1 < x3 := by rw [hx1, hx3]; exact E.inc _ _ (by omega) (by omega)
  have sd : ∀ t, t + 1 < 7 * m + 2 → sdv (7 * m + 2) (cl K u a b) t = ![cl K u a b t * cl K u a b (t + 1), -(cl K u a b t + cl K u a b (t + 1)), 1, 0, 0] := fun t ht => by
    unfold sdv; simp only [side, ht, ite_true]; rfl
  have q1 := h1 (7 * j + 2) (by omega) (Or.inl rfl)
  have q2 := h1 (7 * j + 3) (by omega) (Or.inr rfl)
  have q3 := h2 (j, true) rfl
  have q4 := h2 (j, false) rfl
  rw [sd _ (by omega), dual5] at q1 q2
  rw [Dp_v E.Kn, dual5] at q3
  rw [Dm_v E.Kn, dual5] at q4
  rw [← hx1, f2'] at q1; rw [f2, ← hx3] at q2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q1 q2 q3 q4
  set l0 := L (Pi.single 0 1)
  set l1 := L (Pi.single 1 1)
  set l2 := L (Pi.single 2 1)
  set l3 := L (Pi.single 3 1)
  set l4 := L (Pi.single 4 1)
  have e1 : l1 = l0 * u j := by
    have : (x3 - x1) * (l1 - l0 * u j) = 0 := by linear_combination q1 - q2
    rcases mul_eq_zero.1 this with q | q <;> linarith
  have e2 : l2 = l0 * u j ^ 2 := by rw [e1] at q2; linear_combination q2
  have e3 : l4 + (7 - a j) * l3 - 7 * a j * l0 = 0 := by rw [e1, e2] at q3; linear_combination q3
  have e4 : l4 - (7 - b j) * l3 - 7 * b j * l0 = 0 := by rw [e1, e2] at q4; linear_combination q4
  have e5 : l3 = l0 * z := by
    have : (14 - a j - b j) * (l3 - l0 * z) = 0 := by linear_combination e3 - e4 - l0 * ha + l0 * hb
    rcases mul_eq_zero.1 this with q | q <;> linarith
  have e6 : l4 = l0 * Z := by rw [e5] at e3; linear_combination e3 - l0 * ha
  refine ⟨l0, LinearMap.ext fun v => ?_⟩
  rw [dual5, LinearMap.smul_apply, TL_apply]
  show v 0 * l0 + v 1 * l1 + v 2 * l2 + v 3 * l3 + v 4 * l4 = l0 * T _ _ v
  rw [e1, e2, e5, e6]
  simp only [T, pt]; ring

end one

theorem exp_winR {S O : Type} {m : ℕ} (m0 : 0 < m) {K γ : ℝ} {u z : Fin m → ℝ} {Z a b : S → Fin m → ℝ} {g : S → O → Fin 4 → ℝ} (E : ∀ s, Ex K γ u (a s) (b s)) (hz : ∀ j, |z j| ≤ 1 / 10) (hZ : ∀ s j, 17 ≤ Z s j ∧ Z s j ≤ 19)
    (ha : ∀ s j, Z s j + (7 - a s j) * z j - 7 * a s j = 0) (hb : ∀ s j, Z s j - (7 - b s j) * z j - 7 * b s j = 0) (hg : ∀ s o i, |g s o i| ≤ 1 / 100) (gi : ∀ s, Function.Injective (g s))
    {zO : Fin m → O → Prop} (hw : ∀ s j o, 0 ≤ T (pt (u j)) (z j, Z s j) (Wc4 (g s o)).vec ∧ (T (pt (u j)) (z j, Z s j) (Wc4 (g s o)).vec = 0 ↔ zO j o))
    (four : ∀ o, ∃ j : Fin 4 → Fin m, (∀ i, zO (j i) o) ∧ u (j 0) ≠ u (j 1) ∧ u (j 0) ≠ u (j 2) ∧ u (j 1) ≠ u (j 2) ∧ z (j 1) = z (j 0) ∧ z (j 2) = z (j 0) ∧ z (j 3) ≠ z (j 0))
    (lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ v, 0 ≤ φ (gvec (7 * m + 2) 17 (cl K u (a s) (b s)) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a s) (b s)) fun o => Wc4 (g s o)) v)) →
      ∃ φ' : Dual ℝ E5, (∀ v, 0 ≤ φ' (gvec (7 * m + 2) 17 (cl K u (a s') (b s')) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a s') (b s')) fun o => Wc4 (g s' o)) v)) ∧
        ∀ v, φ' (gvec (7 * m + 2) 17 (cl K u (a s') (b s')) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a s') (b s')) fun o => Wc4 (g s' o)) v) = 0 ↔ φ (gvec (7 * m + 2) 17 (cl K u (a s) (b s)) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a s) (b s)) fun o => Wc4 (g s o)) v) = 0) :
    Win (7 * m + 2) 17 (fun s => cl K u (a s) (b s)) (fun r => -8 + (r : ℝ)) (fun s => Dc K u (a s) (b s)) (fun s o => Wc4 (g s o)) (fun _ j => pt (u j)) (fun s j => (z j, Z s j)) (fun j k => k.1 = j) zO (fun j t => t = 7 * j + 2 ∨ t = 7 * j + 3) := by
  have g1 : ∀ s o, 0 < 1 + g s o 1 := fun s o => by have := abs_le.1 (hg s o 1); linarith [this.1]
  have last : ∀ s, cl K u (a s) (b s) (7 * m + 1) = 5 := fun s => by unfold cl Fb.bx; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  have at_u : ∀ s (j : Fin m), cl K u (a s) (b s) (7 * j + 3) = u j := fun s j => by
    have := cl_in (K := K) (u := u) (a := a s) (b := b s) j 2; rw [ofs_2, add_zero] at this; exact this
  have rr : ∀ {r : ℕ}, r < 17 → |(-8 + (r : ℝ))| ≤ 8 := fun {r} hr => by
    have r2 : (r : ℝ) ≤ 16 := by exact_mod_cast (by omega : r ≤ 16)
    have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    rw [abs_le]; constructor <;> linarith
  have e16 : (-8 + ((17 - 1 : ℕ) : ℝ)) = 8 := by norm_num
  have e0 : (-8 + ((0 : ℕ) : ℝ)) = -8 := by norm_num
  have vmu : ∀ s (k : Fin m × Bool), (Dc K u (a s) (b s) k).mu = 1 := fun s k => by obtain ⟨j, _ | _⟩ := k <;> rfl
  have vl : ∀ (w w' : Ell) (l : ℝ), w'.vec = l • w.vec → w'.la = l * w.la ∧ w'.mu = l * w.mu ∧ w'.la * w'.c = l * (w.la * w.c) ∧ w'.mu * w'.d = l * (w.mu * w.d) := fun w w' l h => by
    have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
    simp only [Ell.vec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    exact ⟨h2, h4, by linarith, by linarith⟩
  refine
    { hn := by omega
      hm := by omega
      hf := fun s => (E s).inc
      hg := fun i j ij _ => by have : (i : ℝ) < j := by exact_mod_cast ij
                               show -8 + (i : ℝ) < -8 + (j : ℝ); linarith
      posD := fun s k => ⟨by have := (E s).laD k; linarith, by rw [vmu]; exact one_pos⟩
      posW := fun s o => ⟨g1 s o, one_pos⟩
      bA := fun s k r hr => ?_
      bB := fun s k t ht => ?_
      hole := fun s k => ?_
      far := fun s k x v h => ?_
      same := fun s s' k t r ht hr => (E s).same (E s') k ht hr
      wnn := fun s o t r ht hr h => (W_val4 (E s) (hg s o) ht hr h).le
      wz := fun s s' o t r ht hr h q => absurd q (W_val4 (E s) (hg s o) ht hr h).ne'
      prop := fun s k k' l h => ?_
      lockD := fun s k e h => (E s).lock k e h
      pA := fun s j => ?_
      pB := fun s j r hr => ?_
      pz := fun s j t ht => ?_
      dj := fun s j k => ?_
      wj := hw
      ky := fun s j L h1 h2 => (E s).pin j (ha s j) (hb s j) L h1 h2
      kw := fun s o e _ h2 => ?_
      inj := fun s o o' l h => ?_
      new := fun s o k l h => ?_
      lat := lat }
  · show 0 < Ell.F _ (-5) _ ∧ 0 < Ell.F _ (cl K u (a s) (b s) (7 * m + 1)) _
    rw [last]
    rcases k with k | o
    · exact ⟨(E s).pos_far k ((E s).bord _ (by norm_num)), (E s).pos_far k ((E s).bord _ (by norm_num))⟩
    · exact ⟨W_pos4 (hg s o) (by norm_num) (rr hr) (Or.inl (by norm_num)), W_pos4 (hg s o) (by norm_num) (rr hr) (Or.inl (by norm_num))⟩
  · beta_reduce
    rw [e16, e0]
    rcases k with k | o
    · exact ⟨(E s).top k (by norm_num), (E s).top k (by norm_num)⟩
    · exact ⟨W_pos4 (hg s o) (cl_le (E s) ht) (by norm_num) (Or.inr (by norm_num)), W_pos4 (hg s o) (cl_le (E s) ht) (by norm_num) (Or.inr (by norm_num))⟩
  · have ex : ∀ j : Fin m, 7 * (j : ℕ) + 3 < 7 * m + 2 := fun j => by have := j.2; omega
    rcases k with ⟨j, _ | _⟩ | o
    · refine ⟨7 * j + 3, 8, ex j, by norm_num, ?_⟩
      show (Dc K u (a s) (b s) (j, false)).F (cl K u (a s) (b s) (7 * j + 3)) (-8 + ((8 : ℕ) : ℝ)) < 0
      rw [at_u, Dm_F (E s).Kn, sub_self, mul_zero, mul_zero, qv_0]; have := ((E s).rb j).1; push_cast; nlinarith
    · refine ⟨7 * j + 3, 8, ex j, by norm_num, ?_⟩
      show (Dc K u (a s) (b s) (j, true)).F (cl K u (a s) (b s) (7 * j + 3)) (-8 + ((8 : ℕ) : ℝ)) < 0
      rw [at_u, Dp_F (E s).Kn, sub_self, mul_zero, qv_0]; have := ((E s).ra j).1; push_cast; nlinarith
    · refine ⟨7 * (⟨0, m0⟩ : Fin m) + 3, 8, ex _, by norm_num, ?_⟩
      show (Wc4 (g s o)).F (cl K u (a s) (b s) (7 * (⟨0, m0⟩ : Fin m) + 3)) (-8 + ((8 : ℕ) : ℝ)) < 0
      rw [at_u, Wc4_F (g1 s o).ne']
      have hu := (E s).ub ⟨0, m0⟩
      have h1 := abs_le.1 hu
      have h2 : |g s o 0 * u ⟨0, m0⟩| ≤ 1 / 100 * (3 / 2) := by rw [abs_mul]; exact mul_le_mul (hg s o 0) hu (abs_nonneg _) (by norm_num)
      have h2 := abs_le.1 h2
      have h3 := abs_le.1 (hg s o 1)
      have h5 := abs_le.1 (hg s o 3)
      have h4 : u ⟨0, m0⟩ ^ 2 ≤ 9 / 4 := by nlinarith [h1.1, h1.2]
      push_cast
      nlinarith [h2.2, h3.1, h3.2, h5.2, sq_nonneg (u ⟨0, m0⟩)]
  · beta_reduce at h
    rw [e16] at h
    have h : cl K u (a s) (b s) (7 * m + 1) ≤ x ∨ 8 ≤ v := h
    rw [last] at h
    rcases h with h | h
    · exact (E s).pos_far k ((E s).bord _ (Or.inr h))
    · exact (E s).top k (Or.inr h)
  · obtain ⟨h1, h2, h3, -⟩ := vl _ _ _ h
    rw [vmu, vmu, mul_one] at h2
    rw [← h2, one_mul] at h1
    rw [← h2, one_mul] at h3
    have L := fun k => (E s).laD k
    have cc : (Dc K u (a s) (b s) k').c = (Dc K u (a s) (b s) k).c := by
      rw [h1] at h3
      exact mul_left_cancel₀ (by have := L k; linarith) h3
    have c1 := abs_le.1 ((E s).cen k); have c2 := abs_le.1 ((E s).cen k')
    rw [cc] at c2
    have g0 := (E s).γ0
    have ui : k.1 = k'.1 := by
      rcases lt_trichotomy k.1 k'.1 with q | q | q
      · have := (E s).gap _ _ q; linarith [c1.1, c1.2, c2.1, c2.2]
      · exact q
      · have := (E s).gap _ _ q; linarith [c1.1, c1.2, c2.1, c2.2]
    have l1 := (E s).laT; have l2 := (E s).laF
    have K2 := sq_nonneg K
    obtain ⟨j, _ | _⟩ := k <;> obtain ⟨j', _ | _⟩ := k'
    · exact Prod.ext ui rfl
    · have := l1 j'; have := l2 j; linarith
    · have := l1 j; have := l2 j'; linarith
    · exact Prod.ext ui rfl
  · have q := j.2
    have := fun i (hi : i < 7 * m + 2) => sv_pt (E s).inc (by omega) hi (show 7 * (j : ℕ) + 3 < 7 * m + 2 by omega)
    rw [at_u] at this
    refine ⟨fun t ht => (this t ht).1, lt_of_le_of_ne (this _ (by omega)).1 fun k => ?_⟩
    have := (this _ (by omega)).2.1 k.symm
    omega
  · have z1 := abs_le.1 (hz j)
    obtain ⟨Z1, Z2⟩ := hZ s j
    by_cases k : r + 1 < 17
    · rw [sv_reg k]
      have r2 : (r : ℝ) ≤ 15 := by exact_mod_cast (by omega : r ≤ 15)
      have r0 := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      push_cast
      have : (r : ℝ) ≤ 7 ∨ 8 ≤ (r : ℝ) := by
        rcases (by omega : r ≤ 7 ∨ 8 ≤ r) with q | q
        · left; exact_mod_cast q
        · right; exact_mod_cast q
      have h1 : 0 ≤ (-8 + (r : ℝ)) * (-8 + ((r : ℝ) + 1)) := by rcases this with q | q <;> nlinarith
      have h2 : |(-8 + (r : ℝ) + (-8 + ((r : ℝ) + 1))) * z j| ≤ 15 * (1 / 10) := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) (hz j) (abs_nonneg _) (by norm_num)
      have h2 := abs_le.1 h2
      linarith [h2.2]
    · have : r = 16 := by omega
      subst this
      rw [sv_cl k]; push_cast; linarith
  · have q := j.2
    have := (sv_pt (E s).inc (by omega) (show t < 7 * m + 2 by omega) (show 7 * (j : ℕ) + 3 < 7 * m + 2 by omega)).2
    rw [at_u] at this
    rw [this]
    omega
  · have z1 := abs_le.1 (hz j)
    obtain ⟨Z1, Z2⟩ := hZ s j
    have hfar : ∀ j' : Fin m, j' ≠ j → 900 ≤ (K * (u j - u j')) ^ 2 := fun j' ne => by
      have g0 := (E s).γ0; have K1 := (E s).K1; have K0 := (E s).K0
      have : γ ^ 2 ≤ (u j - u j') ^ 2 := by
        rcases lt_or_gt_of_ne ne with q | q <;> · have := (E s).gap _ _ q; nlinarith
      have k : K ^ 2 * γ ^ 2 ≤ K ^ 2 * (u j - u j') ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg K)
      rw [mul_pow]; nlinarith
    obtain ⟨j', _ | _⟩ := k
    · rw [Dm_P (E s).Kn]
      by_cases k : j' = j
      · subst k
        have : qv (b s j') (21 / 20 * (K * (u j' - u j'))) + ((z j', Z s j').2 - (7 - b s j') * (z j', Z s j').1 - 7 * b s j') = 0 := by
          rw [sub_self, mul_zero, mul_zero, qv_0]; linear_combination hb s j'
        rw [this]; exact ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
      · have h1 := hfar j' k
        have h2 := qv_low ((E s).rb j') (21 / 20 * (K * (u j - u j')))
        rw [mul_pow] at h2
        obtain ⟨b1, b2⟩ := (E s).rb j'
        have h3 := mul_nonneg (by linarith : 0 ≤ 7 - b s j') (by linarith [z1.2] : 0 ≤ 1 / 10 - z j)
        have : 0 < qv (b s j') (21 / 20 * (K * (u j - u j'))) + ((z j, Z s j).2 - (7 - b s j') * (z j, Z s j).1 - 7 * b s j') := by
          simp only; linarith
        exact ⟨this.le, fun q => absurd q this.ne', fun q => absurd q k⟩
    · rw [Dp_P (E s).Kn]
      by_cases k : j' = j
      · subst k
        have : qv (a s j') (K * (u j' - u j')) + ((z j', Z s j').2 + (7 - a s j') * (z j', Z s j').1 - 7 * a s j') = 0 := by
          rw [sub_self, mul_zero, qv_0]; linear_combination ha s j'
        rw [this]; exact ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
      · have h1 := hfar j' k
        have h2 := qv_low ((E s).ra j') (K * (u j - u j'))
        obtain ⟨b1, b2⟩ := (E s).ra j'
        have h3 := mul_nonneg (by linarith : 0 ≤ 7 - a s j') (by linarith [z1.1] : 0 ≤ 1 / 10 + z j)
        have : 0 < qv (a s j') (K * (u j - u j')) + ((z j, Z s j).2 + (7 - a s j') * (z j, Z s j).1 - 7 * a s j') := by
          simp only; linarith
        exact ⟨this.le, fun q => absurd q this.ne', fun q => absurd q k⟩
  · obtain ⟨j, j1, j2, j3, j4, j5, j6, j7⟩ := four o
    exact kw_four4 (g1 s o).ne' e (x := fun i => u (j i)) (z := fun i => z (j i)) (Z := fun i => Z s (j i)) (fun i => (hw s (j i) o).2.2 (j1 i)) (fun i => h2 (j i) (j1 i)) j2 j3 j4 j5 j6 j7
  · obtain ⟨h1, h2, h3, h4⟩ := vl _ _ _ h
    have h2 : (1 : ℝ) = l * 1 := h2
    rw [mul_one] at h2
    subst h2
    rw [one_mul] at h1 h3 h4
    have p1 := (g1 s o).ne'; have p2 := (g1 s o').ne'
    simp only [Wc4] at h1 h3 h4
    have q1 : g s o' 1 = g s o 1 := by linarith
    have q0 : g s o' 0 = g s o 0 := by field_simp at h3; linarith
    have q2 : g s o' 2 = g s o 2 := by linarith
    have q3 : g s o' 3 = g s o 3 := by
      have h5 := congrFun h 0
      rw [one_smul, Wv4_eq p1, Wv4_eq p2] at h5
      simp only [Wv4, Matrix.cons_val_zero] at h5
      linarith
    apply gi s
    funext i; fin_cases i <;> assumption
  · obtain ⟨h1, h2, -, -⟩ := vl _ _ _ h
    rw [vmu, mul_one] at h2
    have h2 : (1 : ℝ) = l := h2
    subst h2
    rw [one_mul] at h1
    have := (E s).laD k
    have g2 := abs_le.1 (hg s o 1)
    have h1 : 1 + g s o 1 = _ := h1
    linarith [g2.2]

end PT4.Fm
