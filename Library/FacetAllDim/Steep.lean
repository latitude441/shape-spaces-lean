/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Arc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The tilted steep caps of a pin (D8): values, the rank at the pin, positivity for a large number ka.

For a pin y = (x0,x0^2,z0,Z0;s0) of type 1 the cap is Y = ka^2 (X - 2 x0 x + x0^2) - 2 rho c ka (x-x0) + Z - Z0 - 2 z0 (z-z0) - 2 rho t (z-z0) + be.(s-s0), c^2 + t^2 = 1.
`steep_val`: Y(p) = ka^2 (X-x^2) + (ka(x-x0) - rho c)^2 + (Z-z^2) + (z-z0-rho t)^2 - (rho^2 + Z0-z0^2 - be.(s-s0)). So Y(y) = 0, and if X >= x^2, Z >= z^2 and (X > x^2 or x /= x0), then Y(p) > 0 for all large ka. `pin_det`: a form D that is 0 at 1, x, X and at all Y_i has A + B (-2 z0 - 2 rho t_i) + be_i.h = 0, A = D(Z), B = D(z), h_j = D(s_j). i = 0, 1 (be = 0, t_0 /= t_1) give B = 0 and A = 0, i = j+2 (be = e_j) gives h_j = 0. Type 2: the factors exchanged.

2. THE STEEP CAPS. Pin y = (x0,x0^2,z0,Z0;s0), Z0 > z0^2, s0 in (0,1)^r (type 1; for type 2 exchange the factors). Take r + 2 different unit vectors (c_i,t_i) with positive algebraic coordinates, the slopes be_0 = be_1 = 0, be_(j+1) = e_j (j = 1..r), and natural numbers rho, ka: Y_i = ka^2 (X - 2 x0 x + x0^2) - 2 rho c_i ka (x-x0) + Z - Z0 - 2 z0 (z-z0) - 2 rho t_i (z-z0) + be_i.(s-s0). Value at any point: ka^2 (X-x^2) + (ka(x-x0) - rho c_i)^2 + (Z-z^2) + (z-z0-rho t_i)^2 - (rho^2 + Z0 - z0^2 - be_i.(s-s0)). So Y_i(y) = 0. The difference from (5.1) is the term with c_i. It is allowed, because v, v' (the functions of (x,X) that are 0 at (x0,x0^2)) contain it.
3. RANK AT THE PIN (`pin_det`). Let a form be 0 at v, v' and all Y_i; subtract a multiple of T(y), so that it is 0 at 1, x, X. With A, B, h_j its values at Z, z, s_j: A - B (2 z0 + 2 rho t_i) + be_i.h = 0. i = 0, 1: B = 0, A = 0, since t_0 /= t_1. The others: h_j = 0.

Notes on the statements. b = true is type 1. `th b p`, `TH b p` are x, X for b = true and z, Z for b = false.

=== STATEMENTS
* steep, steep_val, steep_zero, steep_pos, pin_det, big : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK. The tilted steep caps `steep b y ka rho c t be` at a pin y of the type b.
* dual_eq : a form on FF r, written out
-/

/-! # Facet all dim: steep

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

open PT4.Dim.Flo (Pt ev ev_apply Inner Pin tag AlgPt)

variable {r : ℕ}

/-- X for type 1, Z for type 2 -/
def TH (b : Bool) (p : Pt r) : ℝ := if b then p.1 1 else p.1 3

/-- THE STEEP CAP of the pin y of type b with the direction (c,t) and the slopes be -/
noncomputable def steep (b : Bool) (y : Pt r) (ka ρ c t : ℝ) (be : Fin r → ℝ) : FF r :=
  (if b then ![ka ^ 2 * tag b y ^ 2 - TH (!b) y + 2 * tag (!b) y ^ 2 + 2 * ρ * (c * ka * tag b y + t * tag (!b) y) - ∑ j, be j * y.2 j,
      -2 * ka ^ 2 * tag b y - 2 * ρ * c * ka, ka ^ 2, -2 * tag (!b) y - 2 * ρ * t, 1]
    else ![ka ^ 2 * tag b y ^ 2 - TH (!b) y + 2 * tag (!b) y ^ 2 + 2 * ρ * (c * ka * tag b y + t * tag (!b) y) - ∑ j, be j * y.2 j,
      -2 * tag (!b) y - 2 * ρ * t, 1, -2 * ka ^ 2 * tag b y - 2 * ρ * c * ka, ka ^ 2], be)

theorem steep_val (b : Bool) (y p : Pt r) (ka ρ c t : ℝ) (h : c ^ 2 + t ^ 2 = 1) (be : Fin r → ℝ) :
    ev p (steep b y ka ρ c t be) = ka ^ 2 * (TH b p - tag b p ^ 2) + (ka * (tag b p - tag b y) - ρ * c) ^ 2 + (TH (!b) p - tag (!b) p ^ 2) +
      (tag (!b) p - tag (!b) y - ρ * t) ^ 2 - (ρ ^ 2 + (TH (!b) y - tag (!b) y ^ 2) - ∑ j, be j * (p.2 j - y.2 j)) := by
  have e1 : ∑ j, p.2 j * be j = ∑ j, be j * (p.2 j - y.2 j) + ∑ j, be j * y.2 j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [ev_apply]
  cases b <;> simp only [steep, tag, TH, e1, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    linear_combination -ρ ^ 2 * h

theorem steep_pos (b : Bool) (y : Pt r) {ka : ℝ} (hk : 0 < ka) (ρ c t : ℝ) (be : Fin r → ℝ) : 0 < (steep b y ka ρ c t be).1 2 ∧ 0 < (steep b y ka ρ c t be).1 4 := by
  have : 0 < ka ^ 2 := by positivity
  cases b <;> simp [steep, this]

/-- the point of KK_r is on the thin side of the cap: type b -/
theorem steep_zero {b : Bool} {y : Pt r} (hy : Pin b y) (ka ρ c t : ℝ) (h : c ^ 2 + t ^ 2 = 1) (be : Fin r → ℝ) : ev y (steep b y ka ρ c t be) = 0 := by
  have e : TH b y = tag b y ^ 2 := by
    cases b
    · exact (hy.2.1 rfl).1
    · exact (hy.1 rfl).1
  rw [steep_val b y y ka ρ c t h, e]
  simp only [sub_self, mul_zero, Finset.sum_const_zero]
  linear_combination ρ ^ 2 * h

/-- a square or an excess that grows -/
theorem big {e Δ : ℝ} (he : 0 ≤ e) (h : 0 < e ∨ Δ ≠ 0) (C f : ℝ) : ∀ᶠ ka : ℕ in Filter.atTop, C < (ka : ℝ) ^ 2 * e + ((ka : ℝ) * Δ + f) ^ 2 := by
  rcases h with h | h
  · obtain ⟨N, hN⟩ := exists_nat_gt (|C| / e)
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with k hk
    have k1 : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h1 : |C| < N * e := (div_lt_iff₀ h).1 hN
    have h2 : (N : ℝ) * e ≤ (k : ℝ) ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) he
    have := le_abs_self C
    have := sq_nonneg ((k : ℝ) * Δ + f)
    linarith
  · have hD := abs_pos.2 h
    obtain ⟨N, hN⟩ := exists_nat_gt ((|f| + |C| + 1) / |Δ|)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have k1 : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : |f| + |C| + 1 < N * |Δ| := (div_lt_iff₀ hD).1 hN
    have h2 : (N : ℝ) * |Δ| ≤ k * |Δ| := mul_le_mul_of_nonneg_right k1 hD.le
    have h3 : |(k : ℝ) * Δ| = k * |Δ| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have h4 : |(k : ℝ) * Δ| ≤ |(k : ℝ) * Δ + f| + |f| := by
      have := abs_sub (((k : ℝ) * Δ + f)) f
      simpa using this
    have h5 : |C| + 1 < |(k : ℝ) * Δ + f| := by linarith
    have h6 : |C| < |(k : ℝ) * Δ + f| ^ 2 := by nlinarith [abs_nonneg C]
    rw [sq_abs] at h6
    have := le_abs_self C
    have : 0 ≤ (k : ℝ) ^ 2 * e := by positivity
    linarith

/-- a form on FF r, written out -/
theorem dual_eq (D : Dual ℝ (FF r)) (h1 : ∀ m, D (Pi.single m 1, 0) = 0) (h2 : ∀ j, D (0, Pi.single j 1) = 0) : D = 0 := by
  refine LinearMap.prod_ext ?_ ?_
  · refine LinearMap.pi_ext' fun m => LinearMap.ext_ring ?_
    simpa using h1 m
  · refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simpa using h2 j

theorem dual_val (D : Dual ℝ (FF r)) (w : FF r) : D w = ∑ m, w.1 m * D (Pi.single m 1, 0) + ∑ j, w.2 j * D (0, Pi.single j 1) := by
  have e1 : (w.1, (0 : Fin r → ℝ)) = ∑ m, w.1 m • ((Pi.single m 1 : F5), (0 : Fin r → ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact pi_eq_sum_univ' w.1
    · rw [Prod.snd_sum]; simp
  have e2 : ((0 : F5), w.2) = ∑ j, w.2 j • ((0 : F5), (Pi.single j 1 : Fin r → ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]; exact pi_eq_sum_univ' w.2
  have e : w = (w.1, 0) + (0, w.2) := by simp
  conv_lhs => rw [e, map_add, e1, e2, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- the slopes of the r + 2 caps: 0, 0, e_1, .., e_r -/
def slp (r : ℕ) (i : Fin (r + 2)) (j : Fin r) : ℝ := if (i : ℕ) = j + 2 then 1 else 0

theorem slp_sum (i : Fin (r + 2)) (h : Fin r → ℝ) : (∑ j, slp r i j * h j = 0) ∨ ∃ j, ∑ j, slp r i j * h j = h j := by
  by_cases hi : ∃ j : Fin r, (i : ℕ) = j + 2
  · obtain ⟨j, hj⟩ := hi
    refine Or.inr ⟨j, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp [slp, hj]
    · intro l _ hl
      have : ¬ (i : ℕ) = l + 2 := fun e => hl (Fin.ext (by omega))
      simp [slp, this]
    · intro h; exact absurd (Finset.mem_univ j) h
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    have : ¬ (i : ℕ) = j + 2 := fun e => hi ⟨j, e⟩
    simp [slp, this]

/-- (5.1) RANK AT THE PIN -/
theorem pin_det {b : Bool} {y : Pt r} (hy : Pin b y) {ka ρ : ℝ} (hρ : 0 < ρ) (c t : Fin (r + 2) → ℝ) (h : ∀ i, c i ^ 2 + t i ^ 2 = 1) (ht : ∀ i l, l ≠ i → t i ≠ t l)
    (H : Dual ℝ (FF r)) (h1 : ∀ e : F5, (if b then e 3 = 0 ∧ e 4 = 0 else e 1 = 0 ∧ e 2 = 0) → ev y (e, 0) = 0 → H (e, 0) = 0)
    (h2 : ∀ i, H (steep b y ka ρ (c i) (t i) (slp r i)) = 0) : ∃ l : ℝ, H = l • ev y := by
  refine ⟨H (Pi.single 0 1, 0), ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨D, hD⟩ : ∃ D, D = H - H (Pi.single 0 1, 0) • ev y := ⟨_, rfl⟩
  rw [← hD]
  have d0 : D (Pi.single 0 1, 0) = 0 := by
    rw [hD]; simp [ev_apply]
  have dY : ∀ i, D (steep b y ka ρ (c i) (t i) (slp r i)) = 0 := fun i => by
    rw [hD]; simp [h2 i, steep_zero hy _ _ _ _ (h i)]
  have dth : ∀ e : F5, (if b then e 3 = 0 ∧ e 4 = 0 else e 1 = 0 ∧ e 2 = 0) → ev y (e, 0) = 0 → D (e, 0) = 0 := fun e a1 a2 => by
    rw [hD]; simp [h1 e a1 a2, a2]
  -- the two thin coordinates
  have thin : ∀ m : Fin 5, m ≠ 0 → (if b then (Pi.single m 1 : F5) 3 = 0 ∧ (Pi.single m 1 : F5) 4 = 0 else (Pi.single m 1 : F5) 1 = 0 ∧ (Pi.single m 1 : F5) 2 = 0) →
      D (Pi.single m 1, 0) = 0 := fun m hm a => by
    have q := dth (Pi.single m 1 - ev y (Pi.single m 1, 0) • Pi.single 0 1) (by
      cases b <;> simpa using a) (by
      have : ((Pi.single m 1 - ev y (Pi.single m 1, 0) • Pi.single 0 1 : F5), (0 : Fin r → ℝ)) = (Pi.single m 1, 0) - ev y (Pi.single m 1, 0) • (Pi.single 0 1, 0) := by
        ext <;> simp
      rw [this, map_sub, map_smul]
      have : ev y ((Pi.single 0 1 : F5), (0 : Fin r → ℝ)) = 1 := by simp [ev_apply]
      rw [this]; simp)
    have e : ((Pi.single m 1 - ev y (Pi.single m 1, 0) • Pi.single 0 1 : F5), (0 : Fin r → ℝ)) = (Pi.single m 1, 0) - ev y (Pi.single m 1, 0) • (Pi.single 0 1, 0) := by
      ext <;> simp
    rw [e, map_sub, map_smul, d0, smul_zero, sub_zero] at q
    exact q
  -- the long coordinates and the levels
  have fin : ∀ A B : ℝ, (∀ i, A + B * (-2 * tag (!b) y - 2 * ρ * t i) + ∑ j, slp r i j * D (0, Pi.single j 1) = 0) → A = 0 ∧ B = 0 ∧ ∀ j, D (0, Pi.single j 1) = 0 := by
    intro A B q
    have s0 : ∑ j, slp r 0 j * D (0, Pi.single j 1) = 0 := Finset.sum_eq_zero fun j _ => by simp [slp]
    have s1 : ∑ j, slp r 1 j * D (0, Pi.single j 1) = 0 := Finset.sum_eq_zero fun j _ => by simp [slp]
    have q0 := q 0
    have q1 := q 1
    rw [s0] at q0; rw [s1] at q1
    have t01 : t 0 - t 1 ≠ 0 := sub_ne_zero.2 (ht 0 1 (by simp))
    have hB : B = 0 := by
      have : B * (2 * ρ * (t 0 - t 1)) = 0 := by linear_combination q1 - q0
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by positivity) t01)
    rw [hB] at q0
    have hA : A = 0 := by linear_combination q0
    refine ⟨hA, hB, fun j => ?_⟩
    have := q ⟨j + 2, by omega⟩
    rw [hA, hB, Finset.sum_eq_single j] at this
    · simpa [slp] using this
    · intro l _ hl
      have : ¬ (j : ℕ) + 2 = l + 2 := fun e => hl (Fin.ext (by omega))
      simp only [slp, if_neg this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  cases b
  · have d3 := thin 3 (by decide) (by simp)
    have d4 := thin 4 (by decide) (by simp)
    obtain ⟨a1, a2, a3⟩ := fin (D (Pi.single 2 1, 0)) (D (Pi.single 1 1, 0)) fun i => by
      have := dY i
      rw [dual_val, Fin.sum_univ_five, d0, d3, d4] at this
      simp [steep] at this
      simp only [Bool.not_false]
      linear_combination this
    refine dual_eq D (fun m => ?_) a3
    fin_cases m
    exacts [d0, a2, a1, d3, d4]
  · have d3 := thin 1 (by decide) (by simp)
    have d4 := thin 2 (by decide) (by simp)
    obtain ⟨a1, a2, a3⟩ := fin (D (Pi.single 4 1, 0)) (D (Pi.single 3 1, 0)) fun i => by
      have := dY i
      rw [dual_val, Fin.sum_univ_five, d0, d3, d4] at this
      simp [steep] at this
      simp only [Bool.not_true]
      linear_combination this
    refine dual_eq D (fun m => ?_) a3
    fin_cases m
    exacts [d0, d3, d4, a2, a1]

end PT4.Dim.Lay
