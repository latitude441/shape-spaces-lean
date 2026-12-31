/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Open
public import Library.FacetAllDim.Rim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

RANKS: each cap, each linking cap, each pin and each facet vector is known from its zeros, up to a factor.
Cap i of a pin: five cells on the level 0 lie on one ellipse, so they know the part in x, X, z, Z (`conic`); one cell on each level {l} knows the coefficient of s_l. Linking cap: four cells of the circle of radius 2 (`four`), one cell of it on each other level, one cell of the circle of radius 1 on the own level. Pin: subtract the multiple of the pin that has the same value at 1. The rest is 0 at 1; the two sides at the column u kill x and X; the caps 0 and 1 (slope 0, C = 1, 2) kill z and Z; the cap l + 2 kills s_l. Facet vector: the clause `gen` of the pins.

Notes on the statements. For all r. No cited theorem.

=== STATEMENTS
* lnk_det, g_det : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Each cap, each linking cap, each pin and each vector of the facet is known, up to a factor, from its zeros (`ycap_det`, `lnk_det`, `pin_det'`, `g_det`).
* lnk_cell : The value of a linking cap at a cell
-/

/-! # Facet every dimension: rim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix)

open PT4.Dim.Lay (slp lnk slp_sum cellF cellF_apply conic four circ circ_apply circ_sq sq)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

theorem pnt_ce (x z : ℝ) (τ : Fin r → ℝ) (w : FF r) : pnt (x, x ^ 2) (z, z ^ 2) τ w = cellF x z w.1 + ∑ j, τ j * w.2 j := by
  rw [pnt_all, cellF_apply]

/-- the vertex 0 of the cube, and the vertex e_l -/
def t0 (r : ℕ) : Fin r → ℝ := fun _ => 0

def t1 {r : ℕ} (l : Fin r) : Fin r → ℝ := Pi.single l 1

theorem t0_sum (w : Fin r → ℝ) : ∑ j, t0 r j * w j = 0 := by simp [t0]

theorem t1_sum (l : Fin r) (w : Fin r → ℝ) : ∑ j, t1 l j * w j = w l := by
  rw [Finset.sum_eq_single l]
  · simp [t1]
  · intro i _ h; simp [t1, h]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- the k that is used on the level {l} -/
def kl (i : Fin (r + 2)) (l : Fin r) : Fin 6 := if (i : ℕ) = l + 2 then 5 else 0

theorem dk_t0 {i : Fin (r + 2)} {k : Fin 6} (hk : (k : ℕ) < 5) : ∑ l, slp r i l * t0 r l = dk k := by
  have : ∑ l, slp r i l * t0 r l = 0 := by simp [t0]
  rw [this]; unfold dk; rw [ite_eq_right (by omega)]; simp

theorem dk_t1 (i : Fin (r + 2)) (l : Fin r) : ∑ l', slp r i l' * t1 l l' = dk (kl i l) := by
  have : ∑ l', slp r i l' * t1 l l' = slp r i l := by
    rw [← t1_sum l (slp r i)]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this]; unfold kl dk slp
  by_cases h : (i : ℕ) = l + 2 <;> simp [h]

theorem t0_box : ∀ l : Fin r, 0 ≤ t0 r l ∧ t0 r l ≤ 1 := fun l => by simp [t0]

theorem t1_box (l : Fin r) : ∀ l', 0 ≤ t1 l l' ∧ t1 l l' ≤ 1 := fun l' => by
  unfold t1
  by_cases h : l' = l
  · subst h; simp
  · simp [h]

theorem lnk_circ (m : ℝ) (l : Fin r) : lnk m l = (circ m 0 2, (3 : ℝ) • Pi.single l 1) := by
  unfold lnk circ; congr 1; ext i; fin_cases i <;> simp <;> norm_num

/-- the value of a linking cap at a cell -/
theorem lnk_cell (m : ℝ) (l : Fin r) (x z : ℝ) (τ : Fin r → ℝ) : pnt (x, x ^ 2) (z, z ^ 2) τ (lnk m l) = (x - m) ^ 2 + z ^ 2 - 4 + 3 * τ l := by
  rw [pnt_ce, lnk_circ, circ_apply]
  have : ∑ j, τ j * ((3 : ℝ) • (Pi.single l 1 : Fin r → ℝ)) j = 3 * τ l := by
    rw [Finset.sum_eq_single l]
    · simp; ring
    · intro i _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [this]; ring

/-- a linking cap is known from r + 4 cells -/
theorem lnk_det (m : ℝ) (l : Fin r) (e : FF r) (h0 : ∀ i, pnt ((sq m 0 2 i).1, (sq m 0 2 i).1 ^ 2) ((sq m 0 2 i).2, (sq m 0 2 i).2 ^ 2) (t0 r) e = 0)
    (h1 : ∀ l', l' ≠ l → pnt ((sq m 0 2 0).1, (sq m 0 2 0).1 ^ 2) ((sq m 0 2 0).2, (sq m 0 2 0).2 ^ 2) (t1 l') e = 0)
    (h2 : pnt ((sq m 0 1 0).1, (sq m 0 1 0).1 ^ 2) ((sq m 0 1 0).2, (sq m 0 1 0).2 ^ 2) (t1 l) e = 0) : ∃ k : ℝ, e = k • lnk m l := by
  simp only [pnt_ce, t0_sum, t1_sum, add_zero] at h0 h1 h2
  have hf := four (two_pos) e.1 h0
  refine ⟨e.1 2, Prod.ext (by rw [lnk_circ]; exact hf) (funext fun l' => ?_)⟩
  rw [lnk_circ]
  show e.2 l' = e.1 2 * ((3 : ℝ) * (Pi.single l 1 : Fin r → ℝ) l')
  by_cases h : l' = l
  · subst h
    rw [hf, map_smul, smul_eq_mul, circ_apply] at h2
    have s1 : (PT4.Dim.Lay.sq m 0 1 0).1 = m + 1 := rfl
    have s2 : (PT4.Dim.Lay.sq m 0 1 0).2 = 0 := rfl
    rw [s2] at h2
    have s3 : ((PT4.Dim.Lay.sq m 0 1 0).1 - m) ^ 2 = 1 := by rw [s1]; ring
    rw [s3] at h2
    simp only [Pi.single_eq_same]
    linarith
  · have := h1 l' h
    rw [h0 0, zero_add] at this
    rw [this]; simp [h]

/-- the side with the ends a, b -/
def sd (r : ℕ) (a b : ℝ) : FF r := (![a * b, -(a + b), 1, 0, 0], 0)

theorem pnt_sd (p q : ℝ × ℝ) (τ : Fin r → ℝ) (a b : ℝ) : pnt p q τ (sd r a b) = p.2 - (a + b) * p.1 + a * b := by
  rw [pnt_all]; simp [sd]; ring

/-- a facet vector is known from its pins -/
theorem g_det {q : J → C} (Pn : Pins d q) {g : C → FF r} (h4 : ∀ c, 0 < (g c).1 4) (c : C) (e : FF r) (h : ∀ j, q j = c → d.pin j (d.hgt j (g c)) e = 0) : ∃ m : ℝ, e = m • g c := by
  refine ⟨e.1 4 / (g c).1 4, sub_eq_zero.1 (Pn.gen c _ ?_ fun j hj => ?_)⟩
  · show e.1 4 - e.1 4 / (g c).1 4 * (g c).1 4 = 0
    rw [div_mul_cancel₀ _ (h4 c).ne', sub_self]
  · have a := h j hj
    have b := (hgt_iff d j (h4 c) _).1 rfl
    rw [pin_Z] at a b
    rw [map_sub, map_smul, smul_eq_mul]
    have : e.1 4 / (g c).1 4 * d.pin j 0 (g c) = -(d.hgt j (g c) * e.1 4) := by
      have e1 : d.pin j 0 (g c) = -(d.hgt j (g c) * (g c).1 4) := by linarith
      rw [e1]; have := (h4 c).ne'; field_simp
    rw [this]; linarith

end

end PT4.Dm.W
