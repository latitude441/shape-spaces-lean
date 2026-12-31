/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Thin
public import Library.FacetEveryType.Half

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
TOOLS FOR THE RATIONAL WINDOW: the form of q0 = (0,1;0,18) is > 0 on sides, rows and caps (`exp_q0`, `tau_core`); other names of the vectors W (`Pn4.re`, `x4_re`).
A side: as there. A cap: 21/20 K u gives s with qv >= -1/100 (`qv_low`), and the rest 18 - 7 a or 18 - 7 b is > -1; so the sum with K^2 >= 900 times 9/10 is > 0.

Notes on the statements. No cited theorem.

=== STATEMENTS
* exp_q0, tau_core : The linear form of the point (0,1;0,18) is positive on all sides, rows and caps of the rational window (`exp_q0`, `tau_core`).
-/

/-! # Facet family every type: half

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C)

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

open PT4.Pb

theorem capm_pos {K b : ℝ} (K0 : 30 ≤ K) (R : Rg b) (u : ℝ) : 0 < Al b * ((21 / 20 * K) ^ 2 * (1 - 2 * u * 0 + u ^ 2)) + Be b * (21 / 20 * K * (0 - u)) + (18 - (7 - b) * 0 - 7 * b) := by
  have q := qv_low R (21 / 20 * K * (0 - u))
  have A := Al0 b
  obtain ⟨b1, b2⟩ := R
  unfold qv at q
  have : 0 < Al b * (21 / 20 * K) ^ 2 := by positivity
  have h2 : 1 / 2 ≤ Al b := by unfold Al; exact le_max_right _ _
  have : 400 ≤ Al b * (21 / 20 * K) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (21 / 20 * K * (0 - u))]

theorem capp_pos {K a : ℝ} (K0 : 30 ≤ K) (R : Rg a) (u : ℝ) : 0 < Al a * (K ^ 2 * (1 - 2 * u * 0 + u ^ 2)) + Be a * (K * (0 - u)) + (18 + (7 - a) * 0 - 7 * a) := by
  have q := qv_low R (K * (0 - u))
  have A := Al0 a
  obtain ⟨b1, b2⟩ := R
  unfold qv at q
  have h2 : 1 / 2 ≤ Al a := by unfold Al; exact le_max_right _ _
  have : 400 ≤ Al a * K ^ 2 := by nlinarith
  nlinarith [sq_nonneg (K * (0 - u))]

theorem exp_q0 {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ} (E : Ex K γ u a b) (j1 j2 : Fin m) (u1 : -1 < u j1 ∧ u j1 < 0) (u2 : 0 < u j2 ∧ u j2 < 1) :
    (∀ t < 7 * m + 2, 0 < sv (7 * m + 2) (cl K u a b) t (0, 1)) ∧ (∀ r < 17, 0 < sv 17 (fun r : ℕ => -8 + (r : ℝ)) r (0, 18)) ∧ ∀ k, 0 < T (0, 1) (0, 18) (Dc K u a b k).vec := by
  have K0 := E.K0
  have at_u : ∀ (j : Fin m), cl K u a b (7 * j + 3) = u j := fun j => by
    have := cl_in (K := K) (u := u) (a := a) (b := b) j 2; rw [ofs_2, add_zero] at this; exact this
  refine ⟨fun t ht => ?_, fun r hr => ?_, fun k => ?_⟩
  · by_cases k : t + 1 < 7 * m + 2
    · rw [sv_reg k]
      have le : ∀ {i j : ℕ}, i ≤ j → j < 7 * m + 2 → cl K u a b i ≤ cl K u a b j := fun {i j} ij hj => by
        rcases ij.lt_or_eq with q | q
        · exact (E.inc _ _ q hj).le
        · rw [q]
      have lt := E.inc t (t + 1) (by omega) k
      have w1 := j1.2; have w2 := j2.2
      show 0 < 1 - _ * 0 + _
      by_contra neg
      have neg : cl K u a b t * cl K u a b (t + 1) ≤ -1 := by linarith
      have x0 : cl K u a b t < 0 := by by_contra q; nlinarith [mul_nonneg (not_lt.1 q) (by linarith [not_lt.1 q] : 0 ≤ cl K u a b (t + 1))]
      have x1 : 0 < cl K u a b (t + 1) := by by_contra q; nlinarith [mul_nonneg (by linarith : 0 ≤ -cl K u a b t) (by linarith [not_lt.1 q] : 0 ≤ -cl K u a b (t + 1))]
      have y1 : u j1 ≤ cl K u a b t := by
        rw [← at_u j1]
        by_contra q
        have : t < 7 * j1 + 3 := by by_contra k'; exact q (le (not_lt.1 k') ht)
        have := le (show t + 1 ≤ 7 * j1 + 3 by omega) (by omega)
        rw [at_u] at this; linarith [u1.2]
      have y2 : cl K u a b (t + 1) ≤ u j2 := by
        rw [← at_u j2]
        by_contra q
        have : 7 * (j2 : ℕ) + 3 < t + 1 := by by_contra k'; exact q (le (not_lt.1 k') (by omega))
        have := le (show 7 * (j2 : ℕ) + 3 ≤ t by omega) ht
        rw [at_u] at this; linarith [u2.1]
      nlinarith [u1.1, u2.2]
    · have : t = 7 * m + 1 := by omega
      subst this
      rw [sv_cl k]
      have e1 : cl K u a b (7 * m + 1) = 5 := by unfold cl Fb.bx; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
      have e2 : cl K u a b 0 = -5 := rfl
      rw [e1, e2]; norm_num
  · by_cases k : r + 1 < 17
    · rw [sv_reg k]
      push_cast
      have : (r : ℝ) ≤ 7 ∨ 8 ≤ (r : ℝ) := by
        rcases (by omega : r ≤ 7 ∨ 8 ≤ r) with q | q
        · left; exact_mod_cast q
        · right; exact_mod_cast q
      have h1 : 0 ≤ (-8 + (r : ℝ)) * (-8 + ((r : ℝ) + 1)) := by rcases this with q | q <;> nlinarith
      linarith
    · have : r = 16 := by omega
      subst this
      rw [sv_cl k]; push_cast; norm_num
  · obtain ⟨j, _ | _⟩ := k
    · rw [Dm_T E.Kn]; exact capm_pos K0 (E.rb j) _
    · rw [Dp_T E.Kn]; exact capp_pos K0 (E.ra j) _

theorem tau_core {O : Type} {m : ℕ} [NeZero (7 * m + 2)] {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g : O → Fin 4 → ℝ} (P : Pn4 K γ u z q) (h : Good4 u z q g) (v : Nm m O) (hv : ¬ IsW v) : 0 < tauv ⬝ᵥ x4 K u z q g v := by
  obtain ⟨j1, a1, a2⟩ := P.lo
  obtain ⟨j2, b1, b2⟩ := P.hi
  obtain ⟨h1, h2, h3⟩ := exp_q0 (P.ex h) j1 j2 ⟨a1, a2⟩ ⟨b1, b2⟩
  have e : ∀ y, tauv ⬝ᵥ y = T (0, 1) (0, 18) y := fun y => by rw [dot5]; simp [tauv, T]
  rw [e]
  rcases v with t | r | k | o
  · rw [x4_eq h, T_A]; exact h1 _ (ZMod.val_lt t)
  · rw [x4_eq h, T_B]; exact h2 _ (ZMod.val_lt r)
  · rw [x4_eq h, T_C]; exact h3 k
  · exact absurd trivial hv

section

variable {O O' : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} (τ : O' ≃ O) (g : O → Fin 4 → ℝ)

theorem Pn4.re (P : Pn4 K γ u z q) : Pn4 K γ u z (req q τ) where
  γ0 := P.γ0
  γ1 := P.γ1
  K1 := P.K1
  gap := P.gap
  z1 := P.z1
  so j f h := P.so j _ ((req_iff τ j f).1 h)
  no j h := P.no j (by unfold req at h; rcases hq : q j with _ | f; exacts [rfl, by rw [hq] at h; simp at h])
  four o := by
    obtain ⟨j, a, b⟩ := P.four (τ o)
    exact ⟨j, fun i => (req_iff τ _ o).2 (a i), b⟩
  lo := P.lo
  hi := P.hi
  sep i j h1 h2 := P.sep i j (fun h => h1 (by unfold req; rw [h]; rfl)) fun h => h2 (by unfold req; rw [h]; rfl)

theorem x4_re (v : Nm m O') : x4 K u z (req q τ) (fun o => g (τ o)) v = x4 K u z q g (nre τ v) := by
  have a : a4 u z (req q τ) (fun o => g (τ o)) = a4 u z q g := by unfold a4; rw [Z4_re]
  have b : b4 u z (req q τ) (fun o => g (τ o)) = b4 u z q g := by unfold b4; rw [Z4_re]
  rcases v with t | r | k | o
  · simp only [x4, nre, gvec, a, b]
  · rfl
  · simp only [x4, nre, gvec, a, b, Sum.elim_inl]
  · rfl

end

end PT4.Fm
