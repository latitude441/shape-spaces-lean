/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.StarDefs
public import Library.FacetGeneric.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
PINS WITH A FREE PIN BETWEEN ANY TWO PINS IN USE.
Let m, l, K, gap, u, z, q be the pins of `PT4.Fb.pins` for F. Take a rational number d with 0 < d < min(gap, 1/100) and put e = d/2. New pins, 2m of them: the index 2j is the pin j; the index 2j+1 is a free pin (q = none) with the column u j + e and z = 0. (`interlace`)
(1) The new gap is e: u j + e is e above u j, and u (j+1) >= u j + d = (u j + e) + e. K' = 1600/d^2 gives K' e^2 = 400.
(2) A pin with q = f keeps u, z; so |u^2 - 1| <= 1/8. A free pin with even index has u^2 = 81/100, so |u^2 - 1| <= 1/4. A free pin with odd index: |u j| <= 5/4 and |u j^2 - 1| <= 19/100, so |(u j + e)^2 - 1| <= 19/100 + (5/2) e + e^2 <= 1/4, because e <= 1/200.
(3) The four pins of a vertex, and the pins in (-1,0) and (0,1), are the ones with the indices 2j. (4) `sep`: a pin in use has an even index, so the next index is odd and that pin is free.
(5) The fourth number of the shape is 0, so gm4 = gm at each pin, and `Good4` is `Good`.

Notes on the statements. For every 3-polytope, of any face lattice; no hypothesis, no cited theorem, no table.

=== STATEMENTS
* pinsFour : For each 3-polytope there are a scale and algebraic pins, with a free pin between any two pins in use, for which it is good (`pinsFour`, the statement `PinsFour`).
* interlace : A free pin after each pin
* good_interlace : `Good4` for the new pins is `Good` for the old ones
-/

/-! # Facet every type: pins

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Pb

section

variable {O : Type} {m : ℕ}

theorem half_lt (i : Fin (2 * m)) : (i : ℕ) / 2 < m := by have := i.2; omega

/-- the pin j, new index 2j -/
def ev (j : Fin m) : Fin (2 * m) := ⟨2 * j, by have := j.2; omega⟩

/-- the free pin after j, new index 2j+1 -/
def od (j : Fin m) : Fin (2 * m) := ⟨2 * j + 1, by have := j.2; omega⟩

def u2 (e : ℝ) (u : Fin m → ℝ) (i : Fin (2 * m)) : ℝ := if (i : ℕ) % 2 = 0 then u ⟨i / 2, half_lt i⟩ else u ⟨i / 2, half_lt i⟩ + e

def z2 (z : Fin m → ℝ) (i : Fin (2 * m)) : ℝ := if (i : ℕ) % 2 = 0 then z ⟨i / 2, half_lt i⟩ else 0

def q2 (q : Fin m → Option O) (i : Fin (2 * m)) : Option O := if (i : ℕ) % 2 = 0 then q ⟨i / 2, half_lt i⟩ else none

theorem ev_od (i : Fin (2 * m)) : ∃ j, i = ev j ∨ i = od j := by
  refine ⟨⟨i / 2, half_lt i⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · left; ext; simp only [ev]; omega
  · right; ext; simp only [od]; omega

theorem ev_half (j : Fin m) (h) : (⟨((ev j : Fin (2 * m)) : ℕ) / 2, h⟩ : Fin m) = j := by ext; simp only [ev]; omega

theorem od_half (j : Fin m) (h) : (⟨((od j : Fin (2 * m)) : ℕ) / 2, h⟩ : Fin m) = j := by ext; simp only [od]; omega

theorem ev_mod (j : Fin m) : ((ev j : Fin (2 * m)) : ℕ) % 2 = 0 := by simp only [ev]; omega

theorem od_mod (j : Fin m) : ¬ ((od j : Fin (2 * m)) : ℕ) % 2 = 0 := by simp only [od]; omega

variable (e : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (j : Fin m)

theorem u2_ev : u2 e u (ev j) = u j := by rw [u2, ite_eq_left (ev_mod j), ev_half]

theorem u2_od : u2 e u (od j) = u j + e := by rw [u2, ite_eq_right (od_mod j), od_half]

theorem z2_ev : z2 z (ev j) = z j := by rw [z2, ite_eq_left (ev_mod j), ev_half]

theorem z2_od : z2 z (od j) = 0 := by rw [z2, ite_eq_right (od_mod j)]

theorem q2_ev : q2 q (ev j) = q j := by rw [q2, ite_eq_left (ev_mod j), ev_half]

theorem q2_od : q2 q (od j) = none := by rw [q2, ite_eq_right (od_mod j)]

end

/-- A FREE PIN AFTER EACH PIN -/
theorem interlace {O : Type} {m : ℕ} {l K γ d : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} (P : PT4.Fb.Pn l K γ u z q) (d0 : 0 < d) (d1 : d < γ) (d2 : d < 1 / 100) :
    Pn4 (1600 / d ^ 2) (d / 2) (u2 (d / 2) u) (z2 z) (q2 q) := by
  have uj : ∀ j, |u j ^ 2 - 1| ≤ 19 / 100 := fun j => by
    rcases h : q j with _ | f
    · rw [(P.no j h).1, abs_le]; constructor <;> norm_num
    · exact (P.so j f h).trans (by norm_num)
  have ub : ∀ j, |u j| ≤ 5 / 4 := fun j => abs_le_of_sq_le_sq (by linarith [(abs_le.1 (uj j)).2] : u j ^ 2 ≤ (5 / 4) ^ 2) (by norm_num)
  refine ⟨by linarith, by linarith, ?_, fun i i' h => ?_, fun i => ?_, fun i f h => ?_, fun i h => ?_, fun o => ?_, ?_, ?_, fun i i' h h' k => ?_⟩
  · have : d ≠ 0 := d0.ne'
    apply le_of_eq; field_simp; norm_num
  · have h : (i : ℕ) < i' := h
    obtain ⟨j, rfl | rfl⟩ := ev_od i <;> obtain ⟨j', rfl | rfl⟩ := ev_od i' <;> simp only [u2_ev, u2_od] <;> simp only [ev, od] at h
    · linarith [P.gap j j' (Fin.lt_def.2 (by omega))]
    · rcases eq_or_ne j j' with rfl | k
      · exact le_rfl
      · have k : (j : ℕ) ≠ j' := fun x => k (Fin.ext x)
        linarith [P.gap j j' (Fin.lt_def.2 (by omega))]
    · linarith [P.gap j j' (Fin.lt_def.2 (by omega))]
    · linarith [P.gap j j' (Fin.lt_def.2 (by omega))]
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [z2_ev]; exact P.z1 j
    · rw [z2_od, abs_zero]; norm_num
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [q2_ev] at h; rw [u2_ev]; exact P.so j f h
    · rw [q2_od] at h; simp at h
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [q2_ev] at h; rw [u2_ev, z2_ev]; exact ⟨(uj j).trans (by norm_num), (P.no j h).2⟩
    · rw [u2_od, z2_od]
      have a := abs_le.1 (uj j); have b := abs_le.1 (ub j)
      refine ⟨?_, rfl⟩
      rw [abs_le]; constructor <;> nlinarith [a.1, a.2, b.1, b.2]
  · obtain ⟨j, h, r⟩ := P.four o
    refine ⟨fun i => ev (j i), fun i => by rw [q2_ev]; exact h i, ?_⟩
    simp only [u2_ev, z2_ev]; exact r
  · obtain ⟨j, h⟩ := P.lo; exact ⟨ev j, by rw [u2_ev]; exact h⟩
  · obtain ⟨j, h⟩ := P.hi; exact ⟨ev j, by rw [u2_ev]; exact h⟩
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · obtain ⟨j', rfl | rfl⟩ := ev_od i'
      · simp only [ev] at k; omega
      · exact h' (q2_od q j')
    · exact h (q2_od q j)

theorem gm4_gg {O : Type} (l : ℝ) (F : O → Fin 3 → ℝ) (o : O) (x y : ℝ) : gm4 (![l ^ 2 * F o 0, l * F o 1, l * F o 2, 0]) x y = PT4.Fb.gm (PT4.Fb.gg l F o) x y := by
  simp [gm4, PT4.Fb.gm, PT4.Fb.gg]

/-- `Good4` FOR THE NEW PINS IS `Good` FOR THE OLD ONES -/
theorem good_interlace {O : Type} {m : ℕ} {l : ℝ} (e : ℝ) {u z : Fin m → ℝ} {q : Fin m → Option O} {F : O → Fin 3 → ℝ} (h : PT4.Fb.Good l u z q F) :
    Good4 (u2 e u) (z2 z) (q2 q) (fun o => ![l ^ 2 * F o 0, l * F o 1, l * F o 2, 0]) := by
  refine ⟨fun o i => ?_, fun i f hi o ho => ?_⟩
  · have a := h.1 o
    have a0 := a 0; have a1 := a 1; have a2 := a 2
    simp only [PT4.Fb.gg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · show |(0 : ℝ)| < _; norm_num
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [q2_ev] at hi
      rw [u2_ev, z2_ev, gm4_gg, gm4_gg]; exact h.2 j f hi o ho
    · rw [q2_od] at hi; simp at hi

/-- PINS WITH A FREE PIN BETWEEN ANY TWO PINS IN USE, FOR EACH 3-POLYTOPE -/
theorem pinsFour : PinsFour := by
  intro O _ F hF
  obtain ⟨m, l, K, γ, u, z, q, P, G, al, -, au, az⟩ := PT4.Fb.pins hF
  obtain ⟨d, d0, d1⟩ := exists_rat_btwn (show (0 : ℝ) < min γ (1 / 100) from lt_min P.γ0 (by norm_num))
  have aq : ∀ x : ℚ, IsAlgebraic ℚ (x : ℝ) := fun x => isAlgebraic_algebraMap x
  refine ⟨2 * m, l, _, _, _, _, _, P.l0, interlace P d0 (d1.trans_le (min_le_left _ _)) (d1.trans_le (min_le_right _ _)), good_interlace _ G, al, ?_, fun i => ?_, fun i => ?_⟩
  · have := aq (1600 / d ^ 2); push_cast at this; exact this
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [u2_ev]; exact au j
    · rw [u2_od]; have := aq (d / 2); push_cast at this; exact (au j).add this
  · obtain ⟨j, rfl | rfl⟩ := ev_od i
    · rw [z2_ev]; exact az j
    · rw [z2_od]; exact isAlgebraic_zero

end PT4.Pb
