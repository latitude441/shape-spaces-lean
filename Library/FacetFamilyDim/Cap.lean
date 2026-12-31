/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.WinDefs
public import Library.FacetEveryDimension.Cap
public import Library.FacetEveryDimension.Local

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE CAPS AND COLUMNS OF THE REGULAR WINDOW: values, signs, rim cells, for every dimension.
The number k = `kp` lies in (2R - 2g - 2, 2R - 2g) (`kp_bd`), so 24 g^2 <= al <= 26 g^2, 0 < be <= 5 g^2, and be/al is in (0, 1/5). By the choice of k the cap is 0 at its pin (`ycap_pin`). On the region X >= x^2, Z >= z^2 the cap is >= 12 g^2 t^2 + g^2 (ka/m)^2 (X - x^2) + (n - k/2)^2 + (Z - z^2) - 11100 g^4 (`ycap_low`). So it is > 0 if |x - u| >= 1/2 or X - x^2 >= 1, because ka is much larger than g^4; and where it is <= 0 all coordinates are bounded (`ycap_place`). At the six rim cells the cap is 0 (`tq_of`: one identity for each k). There another cap i' of the same pin has |t| >= 20 g/n, so the part in t is >= 4800 g^4/n^2 - g^2; its part in z is >= -2k (row n = 0, 1, 2) or >= 0 (row 2R - n, if one of the two is turned over). So it is > 0 (`ycap_cell`).

Notes on the statements. For all r. No cited theorem, no table.

=== STATEMENTS
* ycap_pin, ycap_cell : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Values, signs and rim cells of the regular caps: a cap is 0 at its pin (`ycap_pin`) and at six cells of its moving columns, where every other cap of the same pin is > 0 (`ycap_cell`); lower bounds far from the pin.
* sz : The numbers of `Par` for the cap i
* tq_low : The part in t is not very negative
* ycap_place : Where a cap is <= 0 the point is near its pin and under the box
* tq_of : At each of the six places the conic is 0 in its row
* ycap_c : a cap is a continuous function of the height
* mcol_bd' : a moving column lies in (u, u + 1/2)
* zq_low : The part of a cap in z at a rim row of a cap of the same pin
* t_far : At a rim cell of one cap the place t of another cap is far from 0
-/

/-! # Facet family dim: cap

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm.W

export PT4.Red (T)

end PT4.Fdm.W

open Module Matrix

open PT4.Red (T)

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp slp_sum lnk)

/-! ## 1. Numbers -/
/-- the size of the numbers, for one cap: n = r + 3, C = i + 1, En >= Δ + W + B + 1 -/
structure Sz (n En ρ ka C : ℝ) : Prop where
  n3 : 3 ≤ n
  E2 : 2 ≤ En
  h1 : 2000 * n ^ 2 * En ≤ ρ
  h2 : 2000000 * n ^ 4 * ρ ^ 4 ≤ ka
  C1 : 1 ≤ C
  C2 : C ≤ n

section

variable {n En ρ ka C : ℝ}

theorem Sz.rn (S : Sz n En ρ ka C) : 4000 * n ^ 2 ≤ ρ := by
  have := S.h1; have := S.E2; have : 0 ≤ n ^ 2 := by positivity
  nlinarith

theorem Sz.rE (S : Sz n En ρ ka C) : 18000 * En ≤ ρ := by
  have := S.h1; have := S.E2; have : 9 ≤ n ^ 2 := by nlinarith [S.n3]
  nlinarith

theorem Sz.r1 (S : Sz n En ρ ka C) : 36000 ≤ ρ := by have := S.rE; have := S.E2; linarith

theorem Sz.r4 (S : Sz n En ρ ka C) : ρ ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ ρ ^ 4 ∧ 36000 ≤ ρ ^ 4 := by
  have r1 := S.r1
  have a : ρ ≤ ρ ^ 2 := by nlinarith
  have b : ρ ^ 2 ≤ ρ ^ 4 := by have : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
                               nlinarith
  exact ⟨a, b, by linarith⟩

theorem Sz.ka1 (S : Sz n En ρ ka C) : 1 ≤ 11100 * ρ ^ 4 ∧ 100 * (11100 * ρ ^ 4) ≤ ka ∧ 100 * (ρ * C) ≤ ka ∧ 1000 * En ≤ ka ∧ 1000 * ρ ≤ ka ∧ 400 * (ρ * n) ≤ ka := by
  have r1 := S.r1; have h2 := S.h2; have rE := S.rE; have rn := S.rn; have C2 := S.C2; have n3 := S.n3; have C1 := S.C1
  obtain ⟨a, b, c⟩ := S.r4
  have n4 : 1 ≤ n ^ 4 := one_le_pow₀ (by linarith)
  have p4 : 0 ≤ ρ ^ 4 := by positivity
  have k0 : 2000000 * ρ ^ 4 ≤ ka := by nlinarith [mul_le_mul_of_nonneg_right n4 p4]
  have nr : n ≤ ρ := by nlinarith
  have e1 : ρ * C ≤ ρ ^ 2 := by nlinarith
  have e2 : ρ * n ≤ ρ ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end

section

variable {r nb : ℕ} {J : Type} {d : Pd r J}

theorem kp_eq {g : ℝ} (g0 : 0 < g) (D : ℝ) (j : J) (i : Fin (r + 2)) : kp d g D j i * (105 * g ^ 2 + g) = 2 * ((105 * g ^ 2) ^ 2 + D - (∑ l, slp r i l * d.s j l) / 25 - 84 * g ^ 2 + 5 * g) := by
  unfold kp Rr; exact div_mul_cancel₀ _ (by positivity)

theorem kp_bd' {En g ka D : ℝ} {j : J} (i : Fin (r + 2)) (S : Sz ((r : ℝ) + 3) En g ka ((i : ℝ) + 1)) (h0 : 0 < D) (De : D + 1 ≤ En) (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) :
    2 * (105 * g ^ 2) - 2 * g - 2 < kp d g D j i ∧ kp d g D j i < 2 * (105 * g ^ 2) - 2 * g := by
  have r1 := S.r1; have rE := S.rE
  obtain ⟨s0, s1⟩ := ss_le h i
  have e := kp_eq (d := d) (show 0 < g by linarith) D j i
  have q0 : 0 < 105 * g ^ 2 + g := by positivity
  obtain ⟨a, -, -⟩ := S.r4
  constructor
  · refine lt_of_mul_lt_mul_right ?_ q0.le
    rw [e]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ q0.le
    rw [e]; nlinarith

theorem al_bd {g κ : ℝ} (r1 : 36000 ≤ g) (h1 : 2 * (105 * g ^ 2) - 2 * g - 2 < κ) (h2 : κ < 2 * (105 * g ^ 2) - 2 * g) :
    24 * g ^ 2 ≤ al κ ∧ al κ ≤ 26 * g ^ 2 ∧ 0 < be κ ∧ be κ ≤ 5 * g ^ 2 ∧ 0 < rr κ ∧ rr κ < 1 / 5 ∧ 1 < κ := by
  have a : 36000 * g ≤ g ^ 2 := by nlinarith
  have k1 : 1000 < κ := by linarith
  have em : max (5 * κ - 8) 1 = 5 * κ - 8 := max_eq_left (by linarith)
  unfold al be rr
  rw [em]
  refine ⟨by rw [le_div_iff₀ (by norm_num)]; linarith, by rw [div_le_iff₀ (by norm_num)]; linarith, by apply div_pos <;> linarith, by rw [div_le_iff₀ (by norm_num)]; linarith, by apply div_pos <;> linarith, ?_, by linarith⟩
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-! ## 3. Values of the caps -/
/-- the part of a cap in t -/
noncomputable def tq (κ t : ℝ) : ℝ := al κ * t ^ 2 + be κ * t

theorem ycap_ev {ka : ℝ} (g D : ℝ) (j : J) (i : Fin (r + 2)) (p q : ℝ × ℝ) (τ : Fin r → ℝ) :
    pnt p q τ (ycap d ka g D j i) = tq (kp d g D j i) (ka / ((i : ℝ) + 1) * (p.1 - d.u j) - 21 * g) + al (kp d g D j i) * (ka / ((i : ℝ) + 1)) ^ 2 * (p.2 - p.1 ^ 2)
      + ((sgn i * (q.1 - d.v j) + Rr g) ^ 2 - kp d g D j i * (sgn i * (q.1 - d.v j) + Rr g)) + (q.2 - q.1 ^ 2) - (∑ l, slp r i l * τ l) / 25 := by
  have e1 : ∑ l, τ l * (-(slp r i l) / 25) = -(∑ l, slp r i l * τ l) / 25 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
  have s2 : sgn i ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num
  rw [pnt_apply]
  show T p q _ + ∑ l, τ l * (-(slp r i l) / 25) = _
  rw [e1]
  simp only [T, ycap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, tq]
  linear_combination (-(q.1 - d.v j) ^ 2) * s2

/-- at its own pin the cap is 0 -/
theorem ycap_pin {ka g : ℝ} (g0 : 0 < g) (Z : ℝ) (j : J) (i : Fin (r + 2)) : d.pin j Z (ycap d ka g (Z - (d.v j : ℝ) ^ 2) j i) = 0 := by
  unfold Pd.pin; rw [ycap_ev]
  have e := kp_eq (d := d) g0 (Z - (d.v j : ℝ) ^ 2) j i
  simp only [tq, al, be, Rr, sub_self, mul_zero, zero_sub, zero_add]
  linear_combination (-1 / 2) * e

/-- the numbers of `Par` for the cap i -/
theorem Par.sz {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) (i : Fin (r + 2)) : Sz ((r : ℝ) + 3) ((Δ : ℝ) + W + B + 1) A.ρ A.ka ((i : ℝ) + 1) where
  n3 := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  E2 := by
    have : (1 : ℝ) ≤ W := by exact_mod_cast H.W1
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith
  h1 := by have := H.hρ; exact_mod_cast this
  h2 := by have := H.hka; exact_mod_cast this
  C1 := by have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
  C2 := by
    have : (i : ℕ) ≤ r + 1 := by omega
    have : ((i : ℕ) : ℝ) ≤ r + 1 := by exact_mod_cast this
    linarith

theorem Par.De {A : Dat r J nb} {W Δ B : ℕ} (_ : Par d A W Δ B) {D : ℝ} (hD : D < Δ) : D + 1 ≤ (Δ : ℝ) + W + B + 1 := by
  have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  linarith

theorem Par.g0 {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) : (0 : ℝ) < A.ρ := by have := (H.sz ⟨0, by omega⟩).r1; linarith

theorem kp_bd {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) :
    2 * (105 * (A.ρ : ℝ) ^ 2) - 2 * A.ρ - 2 < kp d A.ρ D j i ∧ kp d A.ρ D j i < 2 * (105 * (A.ρ : ℝ) ^ 2) - 2 * A.ρ := kp_bd' i (H.sz i) h0 (H.De hD) h

/-- the part in t is not very negative -/
theorem tq_low {g κ t : ℝ} (a : 24 * g ^ 2 ≤ al κ) (b0 : 0 < be κ) (b1 : be κ ≤ 5 * g ^ 2) : 12 * g ^ 2 * t ^ 2 - g ^ 2 ≤ tq κ t := by
  unfold tq
  have p : 0 ≤ g ^ 2 := sq_nonneg _
  have a1 : 24 * g ^ 2 * t ^ 2 ≤ al κ * t ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have b2 : -(5 * g ^ 2 * |t|) ≤ be κ * t := by
    have : be κ * -|t| ≤ be κ * t := mul_le_mul_of_nonneg_left (neg_abs_le t) b0.le
    have : be κ * |t| ≤ 5 * g ^ 2 * |t| := mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
    linarith
  have c : 0 ≤ g ^ 2 * (12 * t ^ 2 - 5 * |t| + 1) := mul_nonneg p (by rw [← sq_abs t]; nlinarith [sq_nonneg (|t| - 5 / 24)])
  nlinarith

theorem ycap_low {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) {p q : ℝ × ℝ} {τ : Fin r → ℝ}
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (hp : p.1 ^ 2 ≤ p.2) :
    12 * (A.ρ : ℝ) ^ 2 * (A.ka / ((i : ℝ) + 1) * (p.1 - d.u j) - 21 * A.ρ) ^ 2 + (A.ka / ((i : ℝ) + 1)) ^ 2 * (p.2 - p.1 ^ 2) + (q.1 - d.v j + sgn i * (Rr A.ρ - kp d A.ρ D j i / 2)) ^ 2 + (q.2 - q.1 ^ 2) - 11100 * (A.ρ : ℝ) ^ 4 ≤
      pnt p q τ (ycap d A.ka A.ρ D j i) := by
  have S := H.sz i
  have r1 := S.r1
  obtain ⟨r2, r3, r4⟩ := S.r4
  obtain ⟨k1, k2⟩ := kp_bd H h0 hD h i
  obtain ⟨a1, a2, b1, b2, -, -, kk⟩ := al_bd r1 k1 k2
  have s := PT4.Dm.W.slp01 i hτ
  have s2 : sgn i ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num
  have low := tq_low (t := A.ka / ((i : ℝ) + 1) * (p.1 - d.u j) - 21 * A.ρ) a1 b1 b2
  have k3 : (kp d A.ρ D j i / 2) ^ 2 ≤ (105 * (A.ρ : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e : (105 * (A.ρ : ℝ) ^ 2) ^ 2 = 11025 * (A.ρ : ℝ) ^ 4 := by ring
  rw [e] at k3
  have x1 : 1 * ((A.ka / ((i : ℝ) + 1)) ^ 2 * (p.2 - p.1 ^ 2)) ≤ al (kp d A.ρ D j i) * ((A.ka / ((i : ℝ) + 1)) ^ 2 * (p.2 - p.1 ^ 2)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (sq_nonneg _) (by linarith))
  rw [ycap_ev]
  have z1 : (q.1 - d.v j + sgn i * (Rr A.ρ - kp d A.ρ D j i / 2)) ^ 2 = (sgn i * (q.1 - d.v j) + Rr A.ρ) ^ 2 - kp d A.ρ D j i * (sgn i * (q.1 - d.v j) + Rr A.ρ) + (kp d A.ρ D j i / 2) ^ 2 := by
    linear_combination ((Rr A.ρ - kp d A.ρ D j i / 2) ^ 2 - (q.1 - d.v j) ^ 2) * s2
  rw [z1, mul_assoc (al _)]
  linarith

theorem ycap_far {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) {p q : ℝ × ℝ} {τ : Fin r → ℝ}
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (k : 1 / 2 ≤ |p.1 - d.u j| ∨ p.1 ^ 2 + 1 ≤ p.2) : 0 < pnt p q τ (ycap d A.ka A.ρ D j i) := by
  refine lt_of_lt_of_le ?_ (ycap_low H h0 hD h i hτ hp)
  have S := H.sz i
  have r1 := S.r1; have n3 := S.n3; have c1 := S.C1; have c2 := S.C2; have h2 := S.h2
  obtain ⟨r2, r3, r4⟩ := S.r4
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := S.ka1
  have c0 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  set n : ℝ := (r : ℝ) + 3
  set K : ℝ := A.ka / ((i : ℝ) + 1) with hK
  -- K is large
  have K1 : 2000000 * (A.ρ : ℝ) ^ 4 ≤ K := by
    rw [hK, le_div_iff₀ c0]
    refine le_trans ?_ h2
    have n4 : (i : ℝ) + 1 ≤ n ^ 4 := by have : n ≤ n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
                                        linarith
    nlinarith [mul_le_mul_of_nonneg_right n4 (show 0 ≤ (A.ρ : ℝ) ^ 4 by positivity)]
  have K0 : 1 ≤ K := by linarith
  have ks : K ≤ K ^ 2 := by nlinarith
  have s1 := sq_nonneg (q.1 - d.v j + sgn i * (Rr A.ρ - kp d A.ρ D j i / 2))
  have s2 : 0 ≤ 12 * (A.ρ : ℝ) ^ 2 * (K * (p.1 - d.u j) - 21 * A.ρ) ^ 2 := by positivity
  have s3 : 0 ≤ K ^ 2 * (p.2 - p.1 ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  rcases k with k | k
  · have : (K / 4) ^ 2 ≤ (K * (p.1 - d.u j) - 21 * A.ρ) ^ 2 := by
      rcases abs_cases (p.1 - d.u j) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at k
      · have : K * (1 / 2) ≤ K * (p.1 - d.u j) := mul_le_mul_of_nonneg_left k (by linarith)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      · have : K * (1 / 2) ≤ K * -(p.1 - d.u j) := mul_le_mul_of_nonneg_left k (by linarith)
        rw [← neg_sq (K * (p.1 - d.u j) - 21 * A.ρ)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have g2 : 1 ≤ 12 * (A.ρ : ℝ) ^ 2 := by linarith
    have := mul_le_mul g2 this (by positivity) (by positivity)
    nlinarith
  · have : K ^ 2 * 1 ≤ K ^ 2 * (p.2 - p.1 ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith

/-- where a cap is <= 0 the point is near its pin and under the box -/
theorem ycap_place {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) {p q : ℝ × ℝ} {τ : Fin r → ℝ}
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (k : pnt p q τ (ycap d A.ka A.ρ D j i) ≤ 0) : p.2 < (A.hh : ℝ) ^ 2 ∧ q.2 < (A.hh : ℝ) ^ 2 := by
  have k0 : |p.1 - d.u j| < 1 / 2 := by by_contra c; exact absurd (ycap_far H h0 hD h i hτ hp hq (Or.inl (not_lt.1 c))) (not_lt.2 k)
  have k0' : p.2 < p.1 ^ 2 + 1 := by by_contra c; exact absurd (ycap_far H h0 hD h i hτ hp hq (Or.inr (not_lt.1 c))) (not_lt.2 k)
  have low := (ycap_low H h0 hD h i hτ hp (q := q)).trans k
  have S := H.sz i
  have r1 := S.r1
  obtain ⟨r2, r3, r4⟩ := S.r4
  obtain ⟨k1, k2, -, k4, -⟩ := S.ka1
  obtain ⟨b1, b2⟩ := kp_bd H h0 hD h i
  have hh1 : 10 * (A.ka : ℝ) ≤ A.hh := by exact_mod_cast H.hh1
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast H.bu j
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast H.bv j
  have B1 : (B : ℝ) ≤ A.ka := by linarith
  have s2 : 0 ≤ 12 * (A.ρ : ℝ) ^ 2 * (A.ka / ((i : ℝ) + 1) * (p.1 - d.u j) - 21 * A.ρ) ^ 2 := by positivity
  have s3 : 0 ≤ (A.ka / ((i : ℝ) + 1)) ^ 2 * (p.2 - p.1 ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have s1 := sq_nonneg (q.1 - d.v j + sgn i * (Rr A.ρ - kp d A.ρ D j i / 2))
  have sg2 : sgn i ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num
  have t2 : (-(sgn i * (Rr A.ρ - kp d A.ρ D j i / 2))) ^ 2 ≤ 11100 * (A.ρ : ℝ) ^ 4 := by
    rw [neg_sq, mul_pow, sg2, one_mul]
    unfold Rr
    have : (105 * (A.ρ : ℝ) ^ 2 - kp d A.ρ D j i / 2) ^ 2 ≤ (2 * A.ρ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  exact place_num (x := p.1) (z := q.1) (u := d.u j) (v := d.v j) k1 k2 hh1 (bu.trans B1) (bv.trans B1) k0 k0' t2 (by rw [sub_neg_eq_add]; linarith) (by linarith)

/-! ## 4. The columns -/
/-- the row n of the rim cell k -/
def ek (k : Fin 6) : ℕ := if (k : ℕ) = 1 ∨ (k : ℕ) = 3 then 1 else if (k : ℕ) = 2 ∨ (k : ℕ) = 4 then 2 else 0

theorem ek_le (k : Fin 6) : ek k ≤ 2 := by unfold ek; split_ifs <;> omega

/-- at each of the six places the conic is 0 in its row -/
theorem tq_of {κ : ℝ} (hκ : 10 < κ) (k : Fin 6) : tq κ (of6 κ k) + ((ek k : ℝ) ^ 2 - κ * ek k) - (dk k : ℝ) / 25 = 0 := by
  have h : 5 * κ - 8 ≠ 0 := by linarith
  have em : rr κ = (κ - 10) / (5 * κ - 8) := by unfold rr; rw [max_eq_left (by linarith)]
  fin_cases k <;> simp [tq, of6, ek, dk, al, be, em] <;> field_simp <;> ring

theorem of6_bd {κ : ℝ} (h1 : 0 < rr κ) (h2 : rr κ < 1 / 5) (k : Fin 6) : -5 < of6 κ k ∧ of6 κ k < 5 := by
  unfold of6; split_ifs <;> constructor <;> linarith

theorem mcol_eq (ka g D : ℝ) (j : J) (i : Fin (r + 2)) (k : Fin 6) : mcol d ka g D j i k = d.u j + ((i : ℝ) + 1) * (21 * g + of6 (kp d g D j i) k) / ka := rfl

theorem of6_bd' {En g ka D : ℝ} {j : J} (i : Fin (r + 2)) (S : Sz ((r : ℝ) + 3) En g ka ((i : ℝ) + 1)) (h0 : 0 < D) (De : D + 1 ≤ En) (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (k : Fin 6) :
    -5 < of6 (kp d g D j i) k ∧ of6 (kp d g D j i) k < 5 := by
  obtain ⟨k1, k2⟩ := kp_bd' i S h0 De h
  obtain ⟨-, -, -, -, a, b, -⟩ := al_bd S.r1 k1 k2
  exact of6_bd a b k

theorem mcol_c (ka g : ℝ) (j : J) (i : Fin (r + 2)) (k : Fin 6) : Continuous fun D : ℝ => mcol d ka g D j i k := by
  have c1 : Continuous fun D : ℝ => kp d g D j i := by unfold kp; exact Continuous.div_const (by fun_prop) _
  have c2 : Continuous fun D : ℝ => rr (kp d g D j i) := (c1.sub continuous_const).div (((continuous_const.mul c1).sub continuous_const).max continuous_const) fun D => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  have c3 : Continuous fun D : ℝ => of6 (kp d g D j i) k := by unfold of6; split_ifs <;> fun_prop
  unfold mcol; fun_prop

/-- a cap is a continuous function of the height -/
theorem ycap_c (ka g : ℝ) (j : J) (i : Fin (r + 2)) : Continuous fun D : ℝ => ycap d ka g D j i := by
  have c1 : Continuous fun D : ℝ => kp d g D j i := by unfold kp; exact Continuous.div_const (by fun_prop) _
  have c2 : Continuous fun D : ℝ => al (kp d g D j i) := by unfold al; fun_prop
  have c3 : Continuous fun D : ℝ => be (kp d g D j i) := by unfold be; fun_prop
  unfold ycap
  refine (continuous_pi fun m => ?_).prodMk continuous_const
  fin_cases m
  · show Continuous fun D : ℝ => al (kp d g D j i) * _ - be (kp d g D j i) * _ + _ - sgn i * (2 * Rr g - kp d g D j i) * _ + _ - kp d g D j i * _
    fun_prop
  · show Continuous fun D : ℝ => al (kp d g D j i) * _ + be (kp d g D j i) * _
    fun_prop
  · show Continuous fun D : ℝ => al (kp d g D j i) * _
    fun_prop
  · show Continuous fun D : ℝ => -2 * (d.v j : ℝ) + sgn i * (2 * Rr g - kp d g D j i)
    fun_prop
  · exact continuous_const

/-- a moving column lies in (u, u + 1/2) -/
theorem mcol_bd' {En ρ ka D : ℝ} {j : J} (i : Fin (r + 2)) (S : Sz ((r : ℝ) + 3) En ρ ka ((i : ℝ) + 1)) (h0 : 0 < D) (De : D + 1 ≤ En) (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (k : Fin 6) :
    (d.u j : ℝ) < mcol d ka ρ D j i k ∧ mcol d ka ρ D j i k < d.u j + 1 / 2 := by
  obtain ⟨a, b⟩ := of6_bd' i S h0 De h k
  obtain ⟨k1, k2, k3, k4, k5⟩ := S.ka1
  have r1 := S.r1
  have c1 := S.C1
  have ka0 : 0 < ka := by linarith
  have q0 : 0 < 21 * ρ + of6 (kp d ρ D j i) k := by linarith
  rw [mcol_eq]
  constructor
  · have : 0 < ((i : ℝ) + 1) * (21 * ρ + of6 (kp d ρ D j i) k) / ka := div_pos (mul_pos (by linarith) q0) ka0
    linarith
  · have : ((i : ℝ) + 1) * (21 * ρ + of6 (kp d ρ D j i) k) / ka < 1 / 2 := by rw [div_lt_iff₀ ka0]; nlinarith
    linarith

theorem mcol_bd {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i : Fin (r + 2)) (k : Fin 6) :
    (d.u j : ℝ) < mcol d A.ka A.ρ D j i k ∧ mcol d A.ka A.ρ D j i k < d.u j + 1 / 2 := mcol_bd' i (H.sz i) h0 (H.De hD) h k

/-- the row of the rim cell k of the cap i -/
noncomputable def rrow (d : Pd r J) (g : ℝ) (j : J) (i : Fin (r + 2)) (k : Fin 6) : ℝ := d.v j + sgn i * (ek k - Rr g)

theorem sgn_c (i : Fin (r + 2)) : sgn i = 1 ∨ sgn i = -1 := by unfold sgn; split_ifs <;> simp

/-- the part of a cap in z at a rim row of a cap of the same pin -/
theorem zq_low {g κ e : ℝ} {i i' : Fin (r + 2)} (r1 : 36000 ≤ g) (h1 : 2 * (105 * g ^ 2) - 2 * g - 2 < κ) (h2 : κ < 2 * (105 * g ^ 2) - 2 * g) (e0 : 0 ≤ e) (e2 : e ≤ 2) :
    -(420 * g ^ 2) ≤ (sgn i' * (sgn i * (e - Rr g)) + Rr g) ^ 2 - κ * (sgn i' * (sgn i * (e - Rr g)) + Rr g) := by
  have g2 : 36000 * g ≤ g ^ 2 := by nlinarith
  have k1 : 0 < κ := by linarith
  have c : sgn i' * sgn i = 1 ∨ sgn i' * sgn i = -1 := by rcases sgn_c i with a | a <;> rcases sgn_c i' with b | b <;> rw [a, b] <;> norm_num
  rw [← mul_assoc]
  unfold Rr
  rcases c with c | c <;> rw [c]
  · have : κ * e ≤ κ * 2 := mul_le_mul_of_nonneg_left e2 k1.le
    nlinarith [sq_nonneg e]
  · have p1 : 0 ≤ 2 * (105 * g ^ 2) - e := by nlinarith
    have p2 : 0 ≤ 2 * (105 * g ^ 2) - e - κ := by linarith
    nlinarith [mul_nonneg p1 p2, sq_nonneg g]

/-- at a rim cell of one cap the place t of another cap is far from 0 -/
theorem t_far {n g m m' o t : ℝ} (n3 : 3 ≤ n) (rn : 4000 * n ^ 2 ≤ g) (m1 : 1 ≤ m) (m2 : m ≤ n) (m1' : 1 ≤ m') (m2' : m' ≤ n) (o1 : -5 < o) (o2 : o < 5)
    (te : t * m' = 21 * g * (m - m') + m * o) (hm : m' + 1 ≤ m ∨ m + 1 ≤ m') : 100 ≤ t ^ 2 := by
  have nr : 12000 * n ≤ g := by nlinarith
  have w1 : m * o ≤ n * 5 := by nlinarith
  have w2 : -(n * 5) ≤ m * o := by nlinarith
  have far : (20 * g) ^ 2 ≤ (t * m') ^ 2 := by
    rw [te]
    rcases hm with l | l
    · have : 21 * g * 1 ≤ 21 * g * (m - m') := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have : 21 * g * 1 ≤ 21 * g * (m' - m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [← neg_sq (_ + _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  by_contra q
  have q := not_le.1 q
  have m3 : m' ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) m2' 2
  have h1 : t ^ 2 * m' ^ 2 ≤ 100 * n ^ 2 := mul_le_mul q.le m3 (by positivity) (by norm_num)
  have h2 : (12000 * n) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by linarith) nr 2
  rw [mul_pow, mul_pow] at far
  rw [mul_pow] at h2
  have : 0 < n ^ 2 := by positivity
  linarith

/-- RIM CELLS: at the column of (i,k) in its row the cap i is 0 and the other caps of the pin are > 0 -/
theorem ycap_cell {A : Dat r J nb} {W Δ B : ℕ} (H : Par d A W Δ B) {D : ℝ} (h0 : 0 < D) (hD : D < Δ) {j : J} (h : ∀ l, 0 < d.s j l ∧ d.s j l < 1) (i i' : Fin (r + 2)) (k : Fin 6) {τ : Fin r → ℝ}
    (hτ1 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (hτ : ∑ l, slp r i l * τ l = dk k) {x z : ℝ} (hx : x = mcol d A.ka A.ρ D j i k) (hz : z = rrow d A.ρ j i k) :
    (i' = i → pnt (x, x ^ 2) (z, z ^ 2) τ (ycap d A.ka A.ρ D j i') = 0) ∧ (i' ≠ i → 0 < pnt (x, x ^ 2) (z, z ^ 2) τ (ycap d A.ka A.ρ D j i')) := by
  have S := H.sz i
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := S.ka1
  have r1 := S.r1; have n3 := S.n3; have c1 := S.C1; have c2 := S.C2; have rn := S.rn
  have ka0 : (A.ka : ℝ) ≠ 0 := by have : (0 : ℝ) < A.ka := by linarith
                                  exact this.ne'
  have xi : x - d.u j = ((i : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ D j i) k) / A.ka := by rw [hx, mcol_eq, add_sub_cancel_left]
  have zi : z - d.v j = sgn i * (ek k - Rr A.ρ) := by rw [hz, rrow, add_sub_cancel_left]
  obtain ⟨b1, b2⟩ := kp_bd H h0 hD h i
  constructor
  · rintro rfl
    have c0 : (i' : ℝ) + 1 ≠ 0 := by positivity
    have s2 : sgn i' * (sgn i' * ((ek k : ℝ) - Rr A.ρ)) = ek k - Rr A.ρ := by rcases sgn_c i' with a | a <;> rw [a] <;> ring
    rw [ycap_ev, hτ]
    dsimp only
    rw [xi, zi, s2, show (A.ka : ℝ) / ((i' : ℝ) + 1) * (((i' : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ D j i') k) / A.ka) - 21 * A.ρ = of6 (kp d A.ρ D j i') k by field_simp; ring]
    have := tq_of (κ := kp d A.ρ D j i') (by nlinarith) k
    rw [sub_self, sub_self, mul_zero, sub_add_cancel]; linarith
  · intro ne
    have S' := H.sz i'
    have c1' := S'.C1; have c2' := S'.C2
    obtain ⟨b1', b2'⟩ := kp_bd H h0 hD h i'
    obtain ⟨a1, -, a3, a4, -, -, -⟩ := al_bd r1 b1' b2'
    obtain ⟨-, -, -, -, a5, a6, -⟩ := al_bd r1 b1 b2
    obtain ⟨o1, o2⟩ := of6_bd a5 a6 k
    have c0 : (0 : ℝ) < (i' : ℝ) + 1 := by linarith
    have zl := zq_low (i := i) (i' := i') r1 b1' b2' (Nat.cast_nonneg (ek k)) (by exact_mod_cast ek_le k)
    have st := (PT4.Dm.W.slp01 i' hτ1).2
    set n : ℝ := (r : ℝ) + 3
    set t : ℝ := A.ka / ((i' : ℝ) + 1) * (x - d.u j) - 21 * A.ρ with ht
    have tl := tq_low (t := t) a1 a3 a4
    rw [ycap_ev]
    dsimp only
    rw [← ht, zi, sub_self, sub_self, mul_zero]
    -- t is far from 0
    have te : t * ((i' : ℝ) + 1) = 21 * A.ρ * (((i : ℝ) + 1) - ((i' : ℝ) + 1)) + ((i : ℝ) + 1) * of6 (kp d A.ρ D j i) k := by rw [ht, xi]; field_simp; ring
    have t2 := t_far n3 rn c1 c2 c1' c2' o1 o2 te (by
      have : (i' : ℕ) ≠ i := fun e => ne (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne this with l | l
      · left; have l : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast l
        linarith
      · right; have l : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast l
        linarith)
    have g2 : 1 ≤ (A.ρ : ℝ) ^ 2 := by have := S.r4.1; linarith
    have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 12 * (A.ρ : ℝ) ^ 2 by linarith)
    linarith

end

end PT4.Fdm.W
