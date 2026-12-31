/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Cap
public import Library.FacetFamilyDim.Local
public import Library.FacetEveryDimension.Win

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE REGULAR WINDOW AT A PIN AND AT A POINT WELL INSIDE (`pin_tab`, `inn_pos`), and its continuity in the heights (`wv_c`).

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* pin_tab, inn_pos, wv_c : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The pins against the regular window: each pin is >= 0 on the window list with known zeros (`pin_tab`), a point well inside is > 0 on all core vectors (`inn_pos`), and the list is continuous in the heights (`wv_c`).
* cval_box : All columns lie in [-hh, hh]
* fw_ends : The first and the last column
* fw_gap : Neighbouring columns differ by at most 1
* side_in : The sides are > 0 well inside
* pnt_core : WELL INSIDE all vectors of the core are > 0
-/

/-! # Facet family dim: win

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp lnk slp_sum)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG sv_pt)

open PT4.Arith (pt side)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

theorem big (P : Par d A W Δ B) : (1 : ℝ) ≤ W ∧ (Δ : ℝ) + W + B + 3 ≤ A.ka ∧ 10 * (A.ka : ℝ) ≤ A.hh ∧ (100 : ℝ) ≤ A.ka := by
  have S := P.sz ⟨0, by omega⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := S.ka1
  have E2 := S.E2
  exact ⟨by exact_mod_cast P.W1, by linarith, by exact_mod_cast P.hh1, by linarith⟩

/-- all columns lie in [-hh, hh] -/
theorem cval_box (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) (x) : -(A.hh : ℝ) ≤ cval d A D x ∧ cval d A D x ≤ A.hh := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  rcases x with t | ⟨j, i, k⟩
  · have h1 : ((t : ℕ) : ℝ) ≤ 2 * A.hh := by have : (t : ℕ) ≤ 2 * A.hh := by omega
                                             exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
    show -(A.hh : ℝ) ≤ ((t : ℕ) : ℝ) - A.hh ∧ ((t : ℕ) : ℝ) - A.hh ≤ A.hh
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := mcol_bd P (hD j).1 (hD j).2 (s01 j) i k
    have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast P.bu j
    have bu := abs_le.1 bu
    have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    show -(A.hh : ℝ) ≤ mcol d A.ka A.ρ (D j) j i k ∧ mcol d A.ka A.ρ (D j) j i k ≤ A.hh
    constructor <;> linarith

theorem fw_box (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {t : ℕ} (ht : t < nb) : -(A.hh : ℝ) ≤ fw d A D t ∧ fw d A D t ≤ A.hh := by
  rw [fw_at D ht]; exact cval_box s01 P hD _

/-- the first and the last column -/
theorem fw_ends (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) : fw d A D 0 = -A.hh ∧ fw d A D (nb - 1) = A.hh := by
  obtain ⟨n3, -⟩ := nb3 P
  have inc := fw_inc P hD
  obtain ⟨a, ha, fa⟩ := col_int d A D (w := -(A.hh : ℤ)) (by rw [abs_neg]; simp)
  obtain ⟨b, hb, fb⟩ := col_int d A D (w := (A.hh : ℤ)) (by simp)
  push_cast at fa fb
  constructor
  · refine le_antisymm ?_ (fw_box s01 P hD (by omega)).1
    rw [← fa]; exact inc_le inc (Nat.zero_le _) ha
  · refine le_antisymm (fw_box s01 P hD (by omega)).2 ?_
    rw [← fb]; exact inc_le inc (by omega) (by omega)

/-- neighbouring columns differ by at most 1 -/
theorem fw_gap (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {t : ℕ} (ht : t + 1 < nb) : fw d A D (t + 1) ≤ fw d A D t + 1 := by
  have b0 := fw_box s01 P hD (show t < nb by omega)
  have b1 := fw_box s01 P hD ht
  have f1 := Int.lt_floor_add_one (fw d A D t)
  have f2 := Int.floor_le (fw d A D t)
  by_cases h : (A.hh : ℤ) < ⌊fw d A D t⌋ + 1
  · have : (A.hh : ℝ) < ⌊fw d A D t⌋ + 1 := by exact_mod_cast h
    linarith
  · have l : -(A.hh : ℤ) ≤ ⌊fw d A D t⌋ := Int.le_floor.2 (by push_cast; exact b0.1)
    obtain ⟨s, hs, fs⟩ := col_int d A D (w := ⌊fw d A D t⌋ + 1) (abs_le.2 ⟨by omega, by omega⟩)
    push_cast at fs
    have lt := fw_lt P hD (show t < nb by omega) hs (by rw [fs]; exact f1)
    have := inc_le (fw_inc P hD) (show t + 1 ≤ s from lt) hs
    linarith

/-- the sides are > 0 well inside -/
theorem side_in (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {p : ℝ × ℝ} (h1 : p.1 ^ 2 + 1 < p.2) (h2 : p.2 < (A.hh : ℝ) ^ 2) {t : ℕ} (ht : t < nb) : 0 < sv nb (fw d A D) t p := by
  by_cases h : t + 1 < nb
  · rw [sv_reg h]
    have g := fw_gap s01 P hD h
    have l := fw_inc P hD t (t + 1) (by omega) h
    nlinarith [sq_nonneg (2 * p.1 - fw d A D t - fw d A D (t + 1))]
  · obtain ⟨e0, e1⟩ := fw_ends s01 P hD
    rw [sv_cl h, show t = nb - 1 by omega, e0, e1]; nlinarith

/-- WELL INSIDE all vectors of the core are > 0 -/
theorem pnt_core (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} {p q : ℝ × ℝ} {τ : Fin r → ℝ} (h1 : p.1 ^ 2 + 1 < p.2) (h2 : q.1 ^ 2 + 1 < q.2)
    (h3 : p.2 < (W : ℝ) ^ 2) (h4 : q.2 < (W : ℝ) ^ 2) (h5 : ∀ j, 0 < τ j ∧ τ j < 1) {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} (hk : ¬ IsG k) : 0 < pnt p q τ (wv d A D g k) := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  obtain ⟨n3, m3⟩ := nb3 P
  have : NeZero nb := ⟨by omega⟩
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have Wh : (W : ℝ) ^ 2 ≤ (A.hh : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [wv, pnt_vec]
  rcases k with t | t | c | l | l | (⟨j, i⟩ | l) | c
  · exact side_in s01 P hD h1 (h3.trans_le Wh) (ZMod.val_lt t)
  · refine row_in (h4.trans_le Wh) (fun c _ => ?_) (ZMod.val_lt t)
    rw [gw_s]; nlinarith [sq_nonneg (2 * q.1 - gw A c - (gw A c + 1))]
  · exact c.elim
  · exact (h5 l).1
  · exact sub_pos.2 (h5 l).2
  · exact ycap_far P (hD j).1 (hD j).2 (s01 j) i (fun l => ⟨(h5 l).1.le, (h5 l).2.le⟩) (by linarith) (by linarith) (Or.inr h1.le)
  · have hM : (A.ka : ℝ) ≤ A.M l := by exact_mod_cast P.hM l
    have : p.1 < W := by nlinarith
    exact lnk_in (by linarith) (by linarith) (h5 l.1).1.le (by linarith)
  · exact absurd trivial hk

theorem inn_pos (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} {φ : Dual ℝ (FF r)} (h : InnP W φ) {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} (hk : ¬ IsG k) :
    0 < φ (wv d A D g k) := by
  obtain ⟨h0, p, q, τ, e, h1, h2, h3, h4, h5⟩ := h
  rw [e, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos h0 (pnt_core s01 P hD h1 h2 h3 h4 h5 hk)

/-- THE TABLE OF THE PINS on the core -/
theorem pin_tab {q : J → C} (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} (j : J)
    {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} (hk : ¬ IsG k) : 0 ≤ d.pin j (D j + (d.v j : ℝ) ^ 2) (wv d A D g k) ∧ (d.pin j (D j + (d.v j : ℝ) ^ 2) (wv d A D g k) = 0 ↔ Tab d q A j k) := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  obtain ⟨n3, m3⟩ := nb3 P
  have : NeZero nb := ⟨by omega⟩
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast P.bu j
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast P.bv j
  have bu := abs_le.1 bu; have bv := abs_le.1 bv
  obtain ⟨D0, D1⟩ := hD j
  have pos : ∀ {x : ℝ} {p : Prop}, 0 < x → ¬ p → 0 ≤ x ∧ (x = 0 ↔ p) := fun h n => ⟨h.le, ⟨fun e => absurd e h.ne', fun e => absurd e n⟩⟩
  rw [Pd.pin, wv, pnt_vec]
  rcases k with t | t | c | l | l | (⟨j', i⟩ | l) | c
  · -- the sides
    have bi := P.bu j
    have B1 : (B : ℤ) + 1 ≤ A.hh := by have : (B : ℝ) + 1 ≤ A.hh := by linarith
                                       exact_mod_cast this
    have bi := abs_le.1 bi
    let i : Fin (2 * A.hh + 1) := ⟨(d.u j + A.hh).toNat, by omega⟩
    have hi : ((i : ℕ) : ℤ) = d.u j + A.hh := Int.toNat_of_nonneg (by omega)
    let t' : Fin nb := A.e.symm (.inl i)
    have ft : fw d A D t' = d.u j := by
      rw [fw_e]; show ((i : ℕ) : ℝ) - A.hh = _
      have : ((i : ℕ) : ℝ) = d.u j + A.hh := by exact_mod_cast hi
      rw [this]; ring
    have t0 : (t' : ℕ) ≠ 0 := fun e => by
      have := (fw_ends s01 P hD).1
      rw [← e, ft] at this
      linarith
    have key := sv_pt (fw_inc P hD) n3 (ZMod.val_lt t) t'.2
    rw [ft] at key
    refine ⟨key.1, key.2.trans ⟨fun h => ⟨t', i, by simp [t'], hi, ne_first h t0⟩, ?_⟩⟩
    rintro ⟨t2, i2, e2, h2, h3⟩
    have : i2 = i := Fin.ext (by omega)
    subst this
    have : t2 = t' := (A.e.symm_apply_eq.2 e2.symm).symm
    subst this
    omega
  · -- the rows
    refine pos (row_in (p := ((d.v j : ℝ), D j + (d.v j : ℝ) ^ 2)) ?_ (fun c hc => ?_) (ZMod.val_lt t)) (fun h => h)
    · show D j + (d.v j : ℝ) ^ 2 < _
      nlinarith
    · rw [gw_s]
      show 0 < D j + (d.v j : ℝ) ^ 2 - (gw A c + (gw A c + 1)) * d.v j + gw A c * (gw A c + 1)
      have : 0 ≤ ((d.v j : ℝ) - gw A c) * ((d.v j : ℝ) - gw A c - 1) := by
        have e : (d.v j : ℝ) - gw A c = ((d.v j + A.hh - c : ℤ) : ℝ) := by unfold gw; push_cast; ring
        rw [e]
        rcases le_or_gt (d.v j + A.hh - c : ℤ) 0 with h | h
        · have h : ((d.v j + A.hh - c : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
          nlinarith
        · have h : (1 : ℝ) ≤ ((d.v j + A.hh - c : ℤ) : ℝ) := by exact_mod_cast h
          nlinarith
      nlinarith
  · exact c.elim
  · exact pos (s01 j l).1 fun h => h
  · exact pos (sub_pos.2 (s01 j l).2) fun h => h
  · by_cases h : j' = j
    · subst h
      have : pnt ((d.u j' : ℝ), (d.u j' : ℝ) ^ 2) ((d.v j' : ℝ), D j' + (d.v j' : ℝ) ^ 2) (d.s j') (ycap d A.ka A.ρ (D j') j' i) = 0 := by
        have := ycap_pin (d := d) (ka := (A.ka : ℝ)) P.g0 (D j' + (d.v j' : ℝ) ^ 2) j' i
        rwa [add_sub_cancel_right] at this
      exact ⟨this.ge, ⟨fun _ => rfl, fun _ => this⟩⟩
    · refine pos (ycap_far P (hD j').1 (hD j').2 (s01 j') i (fun l => ⟨(s01 j l).1.le, (s01 j l).2.le⟩) le_rfl ?_ (Or.inl ?_)) h
      · show (d.v j : ℝ) ^ 2 ≤ D j + (d.v j : ℝ) ^ 2; linarith
      · have : (3 : ℝ) ≤ |(d.u j : ℝ) - d.u j'| := by exact_mod_cast sep j j' (Ne.symm h)
        show 1 / 2 ≤ |(d.u j : ℝ) - d.u j'|; linarith
  · have hM : (A.ka : ℝ) ≤ A.M l := by exact_mod_cast P.hM l
    refine pos (lnk_in (p := ((d.u j : ℝ), (d.u j : ℝ) ^ 2)) (q := ((d.v j : ℝ), D j + (d.v j : ℝ) ^ 2)) le_rfl ?_ (s01 j l.1).1.le ?_) fun h => h
    · show (d.v j : ℝ) ^ 2 ≤ D j + (d.v j : ℝ) ^ 2; linarith
    · show 2 < (A.M l : ℝ) - d.u j; linarith
  · exact absurd trivial hk

/-! ## Continuity -/
theorem cval_c (x) : Continuous fun D : J → ℝ => cval d A D x := by
  rcases x with t | ⟨j, i, k⟩
  · exact continuous_const
  · exact (mcol_c (d := d) (A.ka : ℝ) (A.ρ : ℝ) j i k).comp (continuous_apply j)

theorem fw_c (t : ℕ) : Continuous fun D : J → ℝ => fw d A D t := by
  unfold fw
  by_cases h : t < nb
  · simp only [h, dite_true]; exact cval_c _
  · simp only [h, dite_false]; exact continuous_const

theorem wv_c {g : C → FF r} {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} : Continuous fun D : J → ℝ => wv d A D g k := by
  rcases k with t | t | c | l | l | (⟨j, i⟩ | l) | c
  · have s : ∀ i, Continuous fun D : J → ℝ => side nb (fw d A D) t.val i := fun i => by
      have c1 := fw_c (d := d) (A := A) t.val
      have c2 := fw_c (d := d) (A := A) (t.val + 1)
      have c3 := fw_c (d := d) (A := A) 0
      unfold side
      by_cases ht : t.val + 1 < nb
      · simp only [ht, if_true]
        fin_cases i
        · exact c1.mul c2
        · exact (c1.add c2).neg
        · exact continuous_const
      · simp only [ht, if_false]
        fin_cases i
        · exact (c1.mul c3).neg
        · exact c1.add c3
        · exact continuous_const
    show Continuous fun D : J → ℝ => ((![side nb (fw d A D) t.val 0, side nb (fw d A D) t.val 1, side nb (fw d A D) t.val 2, 0, 0] : Fin 5 → ℝ), (0 : Fin r → ℝ))
    refine (continuous_pi fun i => ?_).prodMk continuous_const
    fin_cases i
    · exact s 0
    · exact s 1
    · exact s 2
    · exact continuous_const
    · exact continuous_const
  · exact continuous_const (y := wv d A (fun _ => 0) g (.u t))
  · exact c.elim
  · exact continuous_const (y := wv d A (fun _ => 0) g (.p l))
  · exact continuous_const (y := wv d A (fun _ => 0) g (.q l))
  · exact (ycap_c (d := d) (A.ka : ℝ) (A.ρ : ℝ) j i).comp (continuous_apply j)
  · exact continuous_const (y := wv d A (fun _ => 0) g (.l (.inl (.inr l))))
  · exact continuous_const (y := wv d A (fun _ => 0) g (.l (.inr c)))

end

end PT4.Fdm.W
