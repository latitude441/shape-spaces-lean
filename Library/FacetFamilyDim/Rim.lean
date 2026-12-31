/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Open
public import Library.FacetFamilyDim.Parabola
public import Library.FacetAllDim.Rim
public import Library.FacetEveryDimension.Rim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
RANKS: each cap, each linking cap, each pin and each facet vector is known from its zeros.

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* ycap_det, pin_det' : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Each cap and each pin of the regular window is known, up to a factor, from its zeros (`ycap_det`, `pin_det'`). For the linking caps and the facet vectors the lemmas are used.
* kp_01 : The caps 0 and 1 have the same number
-/

/-! # Facet family dim: rim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix)

open PT4.Dim.Lay (slp lnk slp_sum cellF cellF_apply conic four circ circ_apply circ_sq sq)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

/-- the place of the rim cell (j, i, k) -/
noncomputable def rx (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (j : J) (i : Fin (r + 2)) (k : Fin 6) : ℝ := mcol d A.ka A.ρ (D j) j i k

noncomputable def rz (d : Pd r J) (A : Dat r J nb) (j : J) (i : Fin (r + 2)) (k : Fin 6) : ℝ := rrow d A.ρ j i k

/-- RIM RANK for the cap (j, i) -/
theorem ycap_det (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (j : J) (i : Fin (r + 2)) (e : FF r)
    (h0 : ∀ k : Fin 6, (k : ℕ) < 5 → pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (t0 r) e = 0)
    (h1 : ∀ l : Fin r, pnt (rx d A D j i (kl i l), rx d A D j i (kl i l) ^ 2) (rz d A j i (kl i l), rz d A j i (kl i l) ^ 2) (t1 l) e = 0) :
    ∃ m : ℝ, e = m • ycap d A.ka A.ρ (D j) j i := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have z0 : ∀ k : Fin 6, (k : ℕ) < 5 → pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (t0 r) (ycap d A.ka A.ρ (D j) j i) = 0 := fun k hk =>
    (ycap_cell P (hD j).1 (hD j).2 (s01 j) i i k t0_box (dk_t0 hk) rfl rfl).1 rfl
  have z1 : ∀ l : Fin r, pnt (rx d A D j i (kl i l), rx d A D j i (kl i l) ^ 2) (rz d A j i (kl i l), rz d A j i (kl i l) ^ 2) (t1 l) (ycap d A.ka A.ρ (D j) j i) = 0 := fun l =>
    (ycap_cell P (hD j).1 (hD j).2 (s01 j) i i (kl i l) (t1_box l) (dk_t1 i l) rfl rfl).1 rfl
  simp only [pnt_ce, t0_sum, t1_sum, add_zero] at h0 h1 z0 z1
  have S := P.sz i
  obtain ⟨k1, k2⟩ := kp_bd P (hD j).1 (hD j).2 (s01 j) i
  obtain ⟨a1, -, -, -, a5, a6, -⟩ := al_bd S.r1 k1 k2
  have g0 := P.g0
  have c0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have ka0 : (0 : ℝ) < A.ka := by linarith
  let c : Fin 5 → ℝ × ℝ := fun k => (rx d A D j i (Fin.castSucc k), rz d A j i (Fin.castSucc k))
  have ci : Function.Injective c := fun a b h => by
    have h1 : rx d A D j i (Fin.castSucc a) = rx d A D j i (Fin.castSucc b) := congrArg Prod.fst h
    by_contra ne
    have ne : Fin.castSucc a ≠ Fin.castSucc b := fun e => ne (Fin.castSucc_injective _ e)
    have o : of6 (kp d A.ρ (D j) j i) (Fin.castSucc a) = of6 (kp d A.ρ (D j) j i) (Fin.castSucc b) := by
      unfold rx at h1
      rw [mcol_eq, mcol_eq, add_right_inj, div_left_inj' ka0.ne'] at h1
      exact add_left_cancel (mul_left_cancel₀ c0.ne' h1)
    rcases lt_or_gt_of_ne (key6_ne ne) with l | l
    · exact (of6_lt a5 a6 l).ne o
    · exact (of6_lt a5 a6 l).ne' o
  obtain ⟨m, hm⟩ := conic (f := (ycap d A.ka A.ρ (D j) j i).1) (g := e.1)
    (by show (0 : ℝ) < al (kp d A.ρ (D j) j i) * ((A.ka : ℝ) / ((i : ℝ) + 1)) ^ 2
        have : 0 < 24 * (A.ρ : ℝ) ^ 2 := by positivity
        exact mul_pos (by linarith) (pow_pos (div_pos ka0 c0) 2)) (by show (0 : ℝ) < 1; norm_num) c ci
    (fun k => z0 (Fin.castSucc k) (by simp)) fun k => h0 (Fin.castSucc k) (by simp)
  refine ⟨m, Prod.ext hm (funext fun l => ?_)⟩
  have a := h1 l; have b := z1 l
  rw [hm, map_smul, smul_eq_mul] at a
  show e.2 l = m * (ycap d A.ka A.ρ (D j) j i).2 l
  linear_combination a - m * b

/-- the caps 0 and 1 have the same number -/
theorem kp_01 {ρ D : ℝ} {j : J} : kp d ρ D j ⟨1, by omega⟩ = kp d ρ D j ⟨0, by omega⟩ := by
  have z0 : ∑ l : Fin r, slp r ⟨0, by omega⟩ l * d.s j l = 0 := Finset.sum_eq_zero fun l _ => by simp [slp]
  have z1 : ∑ l : Fin r, slp r ⟨1, by omega⟩ l * d.s j l = 0 := Finset.sum_eq_zero fun l _ => by
    have : ¬ (1 : ℕ) = l + 2 := by omega
    simp [slp, this]
  unfold kp; rw [z0, z1]

/-- RANK AT THE PIN -/
theorem pin_det' (j : J) {ka ρ D a b : ℝ} (hρ : 0 < ρ) (hk : ∀ i, kp d ρ D j i ≠ 2 * Rr ρ) (ab : a ≠ b) (H : Dual ℝ (FF r)) (h1 : H (sd r (d.u j) a) = 0) (h2 : H (sd r (d.u j) b) = 0) (h3 : ∀ i, H (ycap d ka ρ D j i) = 0) :
    ∃ m : ℝ, H = m • d.pin j (D + (d.v j : ℝ) ^ 2) := by
  refine ⟨H (cE r 0), ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = H - H (cE r 0) • d.pin j (D + (d.v j : ℝ) ^ 2) := ⟨_, rfl⟩
  have ev : ∀ w, K w = H w - H (cE r 0) * d.pin j (D + (d.v j : ℝ) ^ 2) w := fun w => by rw [hK]; rfl
  have p0 : ∀ a, d.pin j (D + (d.v j : ℝ) ^ 2) (sd r (d.u j) a) = 0 := fun a => by unfold Pd.pin; rw [pnt_sd]; ring
  have p1 : d.pin j (D + (d.v j : ℝ) ^ 2) (cE r 0) = 1 := by unfold Pd.pin; rw [pnt_all]; simp [cE]
  have pc : ∀ i, d.pin j (D + (d.v j : ℝ) ^ 2) (ycap d ka ρ D j i) = 0 := fun i => by
    have := ycap_pin (d := d) (ka := ka) hρ (D + (d.v j : ℝ) ^ 2) j i
    rwa [add_sub_cancel_right] at this
  have k0 : K (cE r 0) = 0 := by rw [ev, p1]; ring
  have ks : ∀ a, H (sd r (d.u j) a) = 0 → -(d.u j + a) * K (cE r 1) + K (cE r 2) = 0 := fun a h => by
    have := ev (sd r (d.u j) a)
    rw [h, p0, dual_all, Fin.sum_univ_five, k0] at this
    simp [sd] at this
    linarith
  have s1 := ks a h1; have s2 := ks b h2
  have k1 : K (cE r 1) = 0 := by
    have : (a - b) * K (cE r 1) = 0 := by linear_combination s2 - s1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ab)
  have k2 : K (cE r 2) = 0 := by rw [k1] at s1; linarith
  have kc : ∀ i : Fin (r + 2), (-2 * (d.v j : ℝ) + sgn i * (2 * Rr ρ - kp d ρ D j i)) * K (cE r 3) + K (cE r 4) + ∑ l, -(slp r i l) / 25 * K (PT4.Dim.pp l) = 0 := fun i => by
    have := ev (ycap d ka ρ D j i)
    rw [h3, pc, dual_all, Fin.sum_univ_five, k0, k1, k2] at this
    simp only [ycap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, one_mul, sub_zero] at this
    linarith
  have c0 := kc ⟨0, by omega⟩
  have c1 := kc ⟨1, by omega⟩
  have z0 : ∑ l : Fin r, -(slp r ⟨0, by omega⟩ l) / 25 * K (PT4.Dim.pp l) = 0 := Finset.sum_eq_zero fun l _ => by simp [slp]
  have z1 : ∑ l : Fin r, -(slp r ⟨1, by omega⟩ l) / 25 * K (PT4.Dim.pp l) = 0 := Finset.sum_eq_zero fun l _ => by
    have : ¬ (1 : ℕ) = l + 2 := by omega
    simp [slp, this]
  rw [z0] at c0; rw [z1] at c1
  have k3 : K (cE r 3) = 0 := by
    have q0 := kp_01 (d := d) (ρ := ρ) (D := D) (j := j)
    have g0 : sgn (r := r) ⟨0, by omega⟩ = 1 := by simp [sgn]
    have g1 : sgn (r := r) ⟨1, by omega⟩ = -1 := by simp [sgn]
    rw [g0] at c0; rw [g1] at c1
    rw [q0] at c1
    have : (2 * Rr ρ - kp d ρ D j ⟨0, by omega⟩) * K (cE r 3) = 0 := by linear_combination (c0 - c1) / 2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hk _).symm)
  have k4 : K (cE r 4) = 0 := by rw [k3] at c0; linarith
  have kS : ∀ l : Fin r, K (PT4.Dim.pp l) = 0 := fun l => by
    have := kc ⟨l + 2, by omega⟩
    rw [k3, k4, Finset.sum_eq_single l] at this
    · simpa [slp] using this
    · intro l' _ h
      have : -(slp r ⟨l + 2, by omega⟩ l') / 25 = 0 := by
        suffices s : slp r ⟨l + 2, by omega⟩ l' = 0 by rw [s]; norm_num
        exact ite_eq_right fun e => h (Fin.ext (by have e : (l : ℕ) + 2 = l' + 2 := e; omega))
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  have : K = 0 := LinearMap.ext fun w => by rw [dual_all, Fin.sum_univ_five, k0, k1, k2, k3, k4]; simp [kS]
  rw [hK, sub_eq_zero] at this
  exact this

end

end PT4.Fdm.W
