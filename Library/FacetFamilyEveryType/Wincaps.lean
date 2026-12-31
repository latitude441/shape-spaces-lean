/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Window

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE EXPLICIT WINDOW WHOSE COLUMNS ARE RATIONAL FUNCTIONS. The window has the columns u +- sqrt(c/K); over a basic set of states these are not regular over Q. Here each cap has two FIXED rational rim columns, and its third one is found by the sum of the two roots. With s = K (x - u), K > 0 the scale: Y+ = Al(a) s^2 + Be(a) s + (z+7)(z-a),   Y- = Al(b) t^2 + Be(b) t + (z-7)(z+b), t = 21 s / 20,   Al(a) = (27+5a)/42, Be(a) = (a-3)/42, 5/2 <= a, b <= 8/3. Y+ is 0 at s = 0 (row -7), s = -3 and s = 3 - Be/Al (row -6), s = 4 (row -5); Y- at t = 0 (row 7), t = -3 and t = 3 - Be/Al (row 6), t = 4 (row 5). So the seven offsets are (-3, -20/7, 0, 20/21 (3 - Be(b)/Al(b)), 3 - Be(a)/Al(a), 80/21, 4) / K.
Al(a) 9 - 3 Be(a) = 6 + a and 16 Al(a) + 4 Be(a) = 2 (5 + a) by definition. The values of Y+ and Y- at the seven columns are linear in a, b or lie in [15/2, 8] and [46/5, 97/10]; so the signs in the 17 rows do not depend on a, b (`tabp`, `tabm`), and in the rows -4..4 one of the two is < 0 (`cover`). Al s^2 + Be s >= 9/10 s^2 - 1/100, so the caps of other pins are > 0.

Notes on the statements. `Al` is written as a maximum with 1/2, so that it is continuous and > 0 everywhere; in the range of a the maximum is (27+5a)/42 (`Al_eq`). No cited theorem; the tables are 7 x 17 linear inequalities for one block, no search.

=== STATEMENTS
* Al, Be, Dc, Ex, cl : The caps of an explicit window whose columns are rational functions of the parameters: each cap has two fixed rational rim columns, and the third column is found from the sum of the two roots of a quadratic polynomial. The order of the columns and the place of each cap (`Ex`).
* cp_facts : The values at the seven columns
* cover : In the rows -4..4 one of the two caps is < 0
* Dp_v : The vectors of the caps without a quotient by Al
* away : Columns of another pin are far
* pos_far : a cap is > 0 at a column with (K dist)^2 >= 100
* own : The value at a cell of the own columns
* same : Signs at the cells do not depend on the class
-/

/-! # Facet family every type: wincaps

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fm

export PT4.Red (T)

end PT4.Fm

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_pt sv_reg sv_cl T_A T_B T_C)

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Fb (Rg bx low_p low_m)

noncomputable def Al (a : ℝ) : ℝ := max ((27 + 5 * a) / 42) (1 / 2)

noncomputable def Be (a : ℝ) : ℝ := (a - 3) / 42

/-- the part of a cap that depends on the column -/
noncomputable def qv (a s : ℝ) : ℝ := Al a * s ^ 2 + Be a * s

theorem Al0 (a : ℝ) : 0 < Al a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem Al_eq {a : ℝ} (ha : Rg a) : Al a = (27 + 5 * a) / 42 := max_eq_left (by have := ha.1; linarith)

theorem AlBe {a : ℝ} (ha : Rg a) : 79 / 84 ≤ Al a ∧ Al a ≤ 121 / 126 ∧ -(1 / 84) ≤ Be a ∧ Be a ≤ -(1 / 126) := by
  obtain ⟨a1, a2⟩ := ha
  rw [Al_eq ⟨a1, a2⟩, Be]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- the third rim column in the variable s -/
noncomputable def er (a : ℝ) : ℝ := 3 - Be a / Al a

theorem er_bd {a : ℝ} (ha : Rg a) : 3 < er a ∧ er a ≤ 3 + 1 / 75 := by
  obtain ⟨h1, h2, h3, h4⟩ := AlBe ha
  have p := Al0 a
  unfold er
  constructor
  · have : Be a / Al a < 0 := div_neg_of_neg_of_pos (by linarith) p
    linarith
  · have : -(1 / 75) ≤ Be a / Al a := by rw [le_div_iff₀ p]; nlinarith
    linarith

theorem qv_m {a : ℝ} (ha : Rg a) : qv a (-3) = 6 + a := by unfold qv; rw [Al_eq ha, Be]; ring

theorem qv_4 {a : ℝ} (ha : Rg a) : qv a 4 = 2 * (5 + a) := by unfold qv; rw [Al_eq ha, Be]; ring

theorem qv_e {a : ℝ} (ha : Rg a) : qv a (er a) = 6 + a := by
  rw [← qv_m ha]; have := (Al0 a).ne'; unfold qv er; field_simp; ring

theorem qv_low {a : ℝ} (ha : Rg a) (s : ℝ) : 9 / 10 * s ^ 2 - 1 / 100 ≤ qv a s := by
  obtain ⟨h1, h2, h3, h4⟩ := AlBe ha
  unfold qv
  have k : (79 / 84 - 9 / 10) * s ^ 2 ≤ (Al a - 9 / 10) * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have k2 : -(1 / 84 * |s|) ≤ Be a * s := by
    have : |Be a * s| ≤ 1 / 84 * |s| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg s)
    exact (abs_le.1 this).1
  have k3 := sq_abs s
  nlinarith [sq_nonneg (|s| - 1 / 6)]

/-- the seven offsets times K -/
noncomputable def so (a b : ℝ) : Fin 7 → ℝ := ![-3, -(20 / 7), 0, 20 / 21 * er b, er a, 80 / 21, 4]

noncomputable def ofs (K a b : ℝ) (i : Fin 7) : ℝ := so a b i / K

theorem so_mono {a b : ℝ} (ha : Rg a) (hb : Rg b) : StrictMono (so a b) := by
  obtain ⟨a1, a2⟩ := er_bd ha; obtain ⟨b1, b2⟩ := er_bd hb
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [so] <;> linarith

theorem so_bd {a b : ℝ} (ha : Rg a) (hb : Rg b) (i : Fin 7) : |so a b i| ≤ 4 := by
  obtain ⟨a1, a2⟩ := er_bd ha; obtain ⟨b1, b2⟩ := er_bd hb
  rw [abs_le]
  fin_cases i <;> simp [so] <;> constructor <;> linarith

theorem ofs_mono {K a b : ℝ} (hK : 0 < K) (ha : Rg a) (hb : Rg b) : StrictMono (ofs K a b) := fun _ _ h => div_lt_div_of_pos_right (so_mono ha hb h) hK

/-- the values at the seven columns -/
theorem cp_facts {a b : ℝ} (ha : Rg a) (hb : Rg b) : qv a (so a b 0) = 6 + a ∧ qv a (so a b 1) = (27 + 5 * a) / 42 * (400 / 49) - (a - 3) / 42 * (20 / 7) ∧ qv a (so a b 2) = 0 ∧
    (15 / 2 ≤ qv a (so a b 3) ∧ qv a (so a b 3) ≤ 8) ∧ qv a (so a b 4) = 6 + a ∧ qv a (so a b 5) = (27 + 5 * a) / 42 * (6400 / 441) + (a - 3) / 42 * (80 / 21) ∧ qv a (so a b 6) = 2 * (5 + a) := by
  refine ⟨qv_m ha, ?_, ?_, ?_, qv_e ha, ?_, qv_4 ha⟩
  · show qv a (-(20 / 7)) = _; unfold qv; rw [Al_eq ha, Be]; ring
  · show qv a 0 = _; unfold qv; ring
  · obtain ⟨b1, b2⟩ := er_bd hb
    obtain ⟨h1, h2, h3, h4⟩ := AlBe ha
    show 15 / 2 ≤ qv a (20 / 21 * er b) ∧ qv a (20 / 21 * er b) ≤ 8
    obtain ⟨s, hs⟩ : ∃ s, 20 / 21 * er b = s := ⟨_, rfl⟩
    have s1 : 20 / 7 ≤ s := by linarith
    have s2 : s ≤ 72 / 25 := by linarith
    have q1 : (20 / 7) ^ 2 ≤ s ^ 2 := by nlinarith
    have q2 : s ^ 2 ≤ (72 / 25) ^ 2 := by nlinarith
    rw [hs]; unfold qv
    have m1 : 79 / 84 * (20 / 7) ^ 2 ≤ Al a * s ^ 2 := mul_le_mul h1 q1 (by positivity) (Al0 a).le
    have m2 : Al a * s ^ 2 ≤ 121 / 126 * (72 / 25) ^ 2 := mul_le_mul h2 q2 (by positivity) (by norm_num)
    constructor <;> nlinarith
  · show qv a (80 / 21) = _; unfold qv; rw [Al_eq ha, Be]; ring

theorem cm_facts {a b : ℝ} (ha : Rg a) (hb : Rg b) : qv b (21 / 20 * so a b 0) = (27 + 5 * b) / 42 * (3969 / 400) - (b - 3) / 42 * (63 / 20) ∧ qv b (21 / 20 * so a b 1) = 6 + b ∧ qv b (21 / 20 * so a b 2) = 0 ∧
    qv b (21 / 20 * so a b 3) = 6 + b ∧ (46 / 5 ≤ qv b (21 / 20 * so a b 4) ∧ qv b (21 / 20 * so a b 4) ≤ 97 / 10) ∧ qv b (21 / 20 * so a b 5) = 2 * (5 + b) ∧ qv b (21 / 20 * so a b 6) = (27 + 5 * b) / 42 * (441 / 25) + (b - 3) / 42 * (21 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show qv b (21 / 20 * -3) = _; unfold qv; rw [Al_eq hb, Be]; ring
  · show qv b (21 / 20 * -(20 / 7)) = _; rw [show (21 / 20 * -(20 / 7) : ℝ) = -3 by norm_num]; exact qv_m hb
  · show qv b (21 / 20 * 0) = _; unfold qv; ring
  · show qv b (21 / 20 * (20 / 21 * er b)) = _; rw [show 21 / 20 * (20 / 21 * er b) = er b by ring]; exact qv_e hb
  · obtain ⟨b1, b2⟩ := er_bd ha
    obtain ⟨h1, h2, h3, h4⟩ := AlBe hb
    show 46 / 5 ≤ qv b (21 / 20 * er a) ∧ qv b (21 / 20 * er a) ≤ 97 / 10
    obtain ⟨s, hs⟩ : ∃ s, 21 / 20 * er a = s := ⟨_, rfl⟩
    have s1 : 63 / 20 ≤ s := by linarith
    have s2 : s ≤ 127 / 40 := by linarith
    have q1 : (63 / 20) ^ 2 ≤ s ^ 2 := by nlinarith
    have q2 : s ^ 2 ≤ (127 / 40) ^ 2 := by nlinarith
    rw [hs]; unfold qv
    have m1 : 79 / 84 * (63 / 20) ^ 2 ≤ Al b * s ^ 2 := mul_le_mul h1 q1 (by positivity) (Al0 b).le
    have m2 : Al b * s ^ 2 ≤ 121 / 126 * (127 / 40) ^ 2 := mul_le_mul h2 q2 (by positivity) (by norm_num)
    constructor <;> nlinarith
  · show qv b (21 / 20 * (80 / 21)) = _; rw [show (21 / 20 * (80 / 21) : ℝ) = 4 by norm_num]; exact qv_4 hb
  · show qv b (21 / 20 * 4) = _; unfold qv; rw [Al_eq hb, Be]; ring

/-- the value of Y+ and Y- at a cell of its own columns, in the row -8 + r -/
noncomputable def vp (a b : ℝ) (i : Fin 7) (r : ℕ) : ℝ := qv a (so a b i) + (-8 + (r : ℝ) + 7) * (-8 + (r : ℝ) - a)

noncomputable def vm (a b : ℝ) (i : Fin 7) (r : ℕ) : ℝ := qv b (21 / 20 * so a b i) + (-8 + (r : ℝ) - 7) * (-8 + (r : ℝ) + b)

set_option maxHeartbeats 3200000 in
theorem tabp (i : Fin 7) {r : ℕ} (hr : r < 17) : (∀ a b, Rg a → Rg b → vp a b i r < 0) ∨ (∀ a b, Rg a → Rg b → vp a b i r = 0) ∨ (∀ a b, Rg a → Rg b → 0 < vp a b i r) := by
  fin_cases i <;> interval_cases r <;> simp only [vp, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> push_cast <;>
    first
    | (left; intro a b ha hb; obtain ⟨c0, c1, c2, ⟨c3, c3'⟩, c4, c5, c6⟩ := cp_facts ha hb; obtain ⟨a1, a2⟩ := ha; linarith)
    | (right; left; intro a b ha hb; obtain ⟨c0, c1, c2, ⟨c3, c3'⟩, c4, c5, c6⟩ := cp_facts ha hb; obtain ⟨a1, a2⟩ := ha; linarith)
    | (right; right; intro a b ha hb; obtain ⟨c0, c1, c2, ⟨c3, c3'⟩, c4, c5, c6⟩ := cp_facts ha hb; obtain ⟨a1, a2⟩ := ha; linarith)

set_option maxHeartbeats 3200000 in
theorem tabm (i : Fin 7) {r : ℕ} (hr : r < 17) : (∀ a b, Rg a → Rg b → vm a b i r < 0) ∨ (∀ a b, Rg a → Rg b → vm a b i r = 0) ∨ (∀ a b, Rg a → Rg b → 0 < vm a b i r) := by
  fin_cases i <;> interval_cases r <;> simp only [vm, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> push_cast <;>
    first
    | (left; intro a b ha hb; obtain ⟨c0, c1, c2, c3, ⟨c4, c4'⟩, c5, c6⟩ := cm_facts ha hb; obtain ⟨b1, b2⟩ := hb; linarith)
    | (right; left; intro a b ha hb; obtain ⟨c0, c1, c2, c3, ⟨c4, c4'⟩, c5, c6⟩ := cm_facts ha hb; obtain ⟨b1, b2⟩ := hb; linarith)
    | (right; right; intro a b ha hb; obtain ⟨c0, c1, c2, c3, ⟨c4, c4'⟩, c5, c6⟩ := cm_facts ha hb; obtain ⟨b1, b2⟩ := hb; linarith)

set_option maxHeartbeats 1600000 in
/-- in the rows -4..4 one of the two caps is < 0 -/
theorem cover {a b : ℝ} (ha : Rg a) (hb : Rg b) (i : Fin 7) {r : ℕ} (h1 : 4 ≤ r) (h2 : r ≤ 12) : vp a b i r < 0 ∨ vm a b i r < 0 := by
  obtain ⟨c0, c1, c2, ⟨c3, c3'⟩, c4, c5, c6⟩ := cp_facts ha hb
  obtain ⟨d0, d1, d2, d3, ⟨d4, d4'⟩, d5, d6⟩ := cm_facts ha hb
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  fin_cases i <;> interval_cases r <;> simp only [vp, vm, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> push_cast <;>
    first
    | (left; linarith)
    | (right; linarith)

/-- the caps -/
noncomputable def Dc {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) : Fin m × Bool → Ell
  | (j, true) => { la := K ^ 2 * Al (a j), mu := 1, c := u j - Be (a j) / (2 * K * Al (a j)), d := (a j - 7) / 2, rho := ((a j + 7) / 2) ^ 2 + Be (a j) ^ 2 / (4 * Al (a j)) }
  | (j, false) => { la := (21 / 20 * K) ^ 2 * Al (b j), mu := 1, c := u j - Be (b j) / (2 * (21 / 20 * K) * Al (b j)), d := (7 - b j) / 2, rho := ((b j + 7) / 2) ^ 2 + Be (b j) ^ 2 / (4 * Al (b j)) }

theorem Dp_T {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) (p q : ℝ × ℝ) :
    T p q (Dc K u a b (j, true)).vec = Al (a j) * (K ^ 2 * (p.2 - 2 * u j * p.1 + u j ^ 2)) + Be (a j) * (K * (p.1 - u j)) + (q.2 + (7 - a j) * q.1 - 7 * a j) := by
  rw [PT4.Fk.T_ell]; have := (Al0 (a j)).ne'; simp only [Dc]; field_simp; ring

theorem Dm_T {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) (p q : ℝ × ℝ) :
    T p q (Dc K u a b (j, false)).vec = Al (b j) * ((21 / 20 * K) ^ 2 * (p.2 - 2 * u j * p.1 + u j ^ 2)) + Be (b j) * (21 / 20 * K * (p.1 - u j)) + (q.2 - (7 - b j) * q.1 - 7 * b j) := by
  rw [PT4.Fk.T_ell]; have := (Al0 (b j)).ne'; simp only [Dc]; field_simp; ring

/-- the vectors of the caps without a quotient by Al -/
theorem Dp_v {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) : (Dc K u a b (j, true)).vec = ![Al (a j) * K ^ 2 * u j ^ 2 - Be (a j) * K * u j - 7 * a j, -(2 * Al (a j) * K ^ 2 * u j) + Be (a j) * K, Al (a j) * K ^ 2, 7 - a j, 1] := by
  have := (Al0 (a j)).ne'
  ext i
  fin_cases i <;> simp [Dc, Ell.vec] <;> (try field_simp) <;> ring

theorem Dm_v {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) :
    (Dc K u a b (j, false)).vec = ![Al (b j) * (21 / 20 * K) ^ 2 * u j ^ 2 - Be (b j) * (21 / 20 * K) * u j - 7 * b j, -(2 * Al (b j) * (21 / 20 * K) ^ 2 * u j) + Be (b j) * (21 / 20 * K), Al (b j) * (21 / 20 * K) ^ 2, -(7 - b j), 1] := by
  have := (Al0 (b j)).ne'
  ext i
  fin_cases i <;> simp [Dc, Ell.vec] <;> (try field_simp) <;> ring

theorem Dp_F {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) (x z : ℝ) : (Dc K u a b (j, true)).F x z = qv (a j) (K * (x - u j)) + (z + 7) * (z - a j) := by
  rw [← T_vec, Dp_T hK]; simp only [qv, pt]; ring

theorem Dm_F {m : ℕ} {K : ℝ} (hK : K ≠ 0) (u a b : Fin m → ℝ) (j : Fin m) (x z : ℝ) : (Dc K u a b (j, false)).F x z = qv (b j) (21 / 20 * (K * (x - u j))) + (z - 7) * (z + b j) := by
  rw [← T_vec, Dm_T hK]; simp only [qv, pt]; ring

/-- the numbers of one window -/
structure Ex {m : ℕ} (K γ : ℝ) (u a b : Fin m → ℝ) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  K1 : 30 ≤ K * γ
  gap : ∀ i j, i < j → u i + γ ≤ u j
  ub : ∀ j, |u j| ≤ 3 / 2
  ra : ∀ j, Rg (a j)
  rb : ∀ j, Rg (b j)

/-- the inner columns -/
noncomputable def cx {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) (t : Fin (7 * m)) : ℝ :=
  u ⟨t / 7, by omega⟩ + ofs K (a ⟨t / 7, by omega⟩) (b ⟨t / 7, by omega⟩) ⟨t % 7, by omega⟩

/-- all columns -/
noncomputable abbrev cl {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) : ℕ → ℝ := bx (-5) 5 (cx K u a b)

section one

variable {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ}

theorem cl_in (j : Fin m) (i : Fin 7) : cl K u a b (7 * j + i + 1) = u j + ofs K (a j) (b j) i := by
  have := j.2; have := i.2
  have e1 : (7 * (j : ℕ) + i + 1 - 1) / 7 = j := by omega
  have e2 : (7 * (j : ℕ) + i + 1 - 1) % 7 = i := by omega
  unfold cl Fb.bx
  rw [ite_eq_right (by omega), dite_eq_left (by omega : 7 * (j : ℕ) + i + 1 - 1 < 7 * m)]
  unfold cx
  simp only [e1, e2]

theorem cl_cases {t : ℕ} (ht : t < 7 * m + 2) : (t = 0 ∧ cl K u a b t = -5) ∨ (t = 7 * m + 1 ∧ cl K u a b t = 5) ∨ ∃ (j : Fin m) (i : Fin 7), t = 7 * j + i + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · exact Or.inl ⟨rfl, rfl⟩
  · by_cases k : t = 7 * m + 1
    · right; left
      refine ⟨k, ?_⟩
      unfold cl Fb.bx
      rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    · right; right
      exact ⟨⟨(t - 1) / 7, by omega⟩, ⟨(t - 1) % 7, by omega⟩, by show t = 7 * ((t - 1) / 7) + (t - 1) % 7 + 1; omega⟩

theorem Ex.K0 (E : Ex K γ u a b) : 30 ≤ K := by
  have := E.K1; have := E.γ0; have := E.γ1
  nlinarith

theorem Ex.Kn (E : Ex K γ u a b) : K ≠ 0 := by have := E.K0; intro h; linarith

/-- K times an offset -/
theorem Ex.Ko (E : Ex K γ u a b) (j : Fin m) (i : Fin 7) : K * ofs K (a j) (b j) i = so (a j) (b j) i := mul_div_cancel₀ _ E.Kn

theorem Ex.ofs_le (E : Ex K γ u a b) (j : Fin m) (i : Fin 7) : |ofs K (a j) (b j) i| ≤ γ / 5 := by
  have K0 := E.K0; have K1 := E.K1
  unfold ofs
  rw [abs_div, abs_of_pos (by linarith : 0 < K), div_le_iff₀ (by linarith)]
  have := so_bd (E.ra j) (E.rb j) i
  linarith

theorem Ex.mono (E : Ex K γ u a b) : StrictMono (cx K u a b) := by
  intro s t st
  have st : (s : ℕ) < t := st
  have g0 := E.γ0
  unfold cx
  rcases (Nat.div_le_div_right st.le : (s : ℕ) / 7 ≤ (t : ℕ) / 7).lt_or_eq with q | q
  · have h := E.gap ⟨(s : ℕ) / 7, by omega⟩ ⟨(t : ℕ) / 7, by omega⟩ q
    have h1 := abs_le.1 (E.ofs_le ⟨(s : ℕ) / 7, by omega⟩ ⟨(s : ℕ) % 7, by omega⟩)
    have h2 := abs_le.1 (E.ofs_le ⟨(t : ℕ) / 7, by omega⟩ ⟨(t : ℕ) % 7, by omega⟩)
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have e : (⟨(s : ℕ) / 7, by omega⟩ : Fin m) = ⟨(t : ℕ) / 7, by omega⟩ := Fin.ext q
    rw [e]
    have := ofs_mono (K := K) (by linarith [E.K0]) (E.ra ⟨(t : ℕ) / 7, by omega⟩) (E.rb ⟨(t : ℕ) / 7, by omega⟩) (show (⟨(s : ℕ) % 7, by omega⟩ : Fin 7) < ⟨(t : ℕ) % 7, by omega⟩ from by show (s : ℕ) % 7 < (t : ℕ) % 7; omega)
    linarith

theorem Ex.rng (E : Ex K γ u a b) (t : Fin (7 * m)) : |cx K u a b t| ≤ 2 := by
  unfold cx
  have h1 := abs_le.1 (E.ub ⟨(t : ℕ) / 7, by omega⟩)
  have h2 := abs_le.1 (E.ofs_le ⟨(t : ℕ) / 7, by omega⟩ ⟨(t : ℕ) % 7, by omega⟩)
  have := E.γ1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem Ex.inc (E : Ex K γ u a b) : Inc1 (7 * m + 2) (cl K u a b) := by
  intro s t st ht
  have R := fun t => abs_le.1 (E.rng t)
  unfold cl Fb.bx
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · omega
  · linarith [(R ⟨t - 1, h3⟩).1]
  · norm_num
  · omega
  · exact E.mono (show s - 1 < t - 1 by omega)
  · linarith [(R ⟨s - 1, h4⟩).2]
  all_goals omega

/-- columns of another pin are far -/
theorem Ex.away (E : Ex K γ u a b) {j j' : Fin m} (h : j ≠ j') (i : Fin 7) : 100 ≤ (K * (u j + ofs K (a j) (b j) i - u j')) ^ 2 := by
  have g0 := E.γ0; have K0 := E.K0; have K1 := E.K1
  have h1 := abs_le.1 (E.ofs_le j i)
  have : (4 * γ / 5) ^ 2 ≤ (u j + ofs K (a j) (b j) i - u j') ^ 2 := by
    rcases lt_or_gt_of_ne h with q | q
    · have := E.gap _ _ q
      nlinarith [h1.1, h1.2]
    · have := E.gap _ _ q
      nlinarith [h1.1, h1.2]
  have k : K ^ 2 * (4 * γ / 5) ^ 2 ≤ K ^ 2 * (u j + ofs K (a j) (b j) i - u j') ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg K)
  rw [mul_pow]
  nlinarith

/-- a cap is > 0 at a column with (K dist)^2 >= 100 -/
theorem Ex.pos_far (E : Ex K γ u a b) (k : Fin m × Bool) {x z : ℝ} (h : 100 ≤ (K * (x - u k.1)) ^ 2) : 0 < (Dc K u a b k).F x z := by
  obtain ⟨j, _ | _⟩ := k
  · rw [Dm_F E.Kn]; have := low_m (z := z) (E.rb j); have h : 100 ≤ (K * (x - u j)) ^ 2 := h; have q := qv_low (E.rb j) (21 / 20 * (K * (x - u j))); rw [mul_pow] at q; linarith
  · rw [Dp_F E.Kn]; have := low_p (z := z) (E.ra j); have h : 100 ≤ (K * (x - u j)) ^ 2 := h; have q := qv_low (E.ra j) (K * (x - u j)); linarith

theorem Ex.bord (E : Ex K γ u a b) (j : Fin m) {x : ℝ} (h : x ≤ -5 ∨ 5 ≤ x) : 100 ≤ (K * (x - u j)) ^ 2 := by
  have h1 := abs_le.1 (E.ub j)
  have : 9 ≤ (x - u j) ^ 2 := by rcases h with h | h <;> nlinarith [h1.1, h1.2]
  have K2 : 900 ≤ K ^ 2 := by nlinarith [E.K0]
  rw [mul_pow]; nlinarith

/-- the value at a cell of the own columns -/
theorem Ex.own (E : Ex K γ u a b) (j : Fin m) (i : Fin 7) (r : ℕ) :
    (Dc K u a b (j, true)).F (u j + ofs K (a j) (b j) i) (-8 + (r : ℝ)) = vp (a j) (b j) i r ∧ (Dc K u a b (j, false)).F (u j + ofs K (a j) (b j) i) (-8 + (r : ℝ)) = vm (a j) (b j) i r := by
  rw [Dp_F E.Kn, Dm_F E.Kn, add_sub_cancel_left, E.Ko]
  exact ⟨rfl, rfl⟩

theorem Ex.top (E : Ex K γ u a b) (k : Fin m × Bool) {x z : ℝ} (h : z ≤ -8 ∨ 8 ≤ z) : 0 < (Dc K u a b k).F x z := by
  obtain ⟨j, _ | _⟩ := k
  · rw [Dm_F E.Kn]
    obtain ⟨b1, b2⟩ := E.rb j
    have : 1 < (z - 7) * (z + b j) := by rcases h with h | h <;> nlinarith
    have q := qv_low (E.rb j) (21 / 20 * (K * (x - u j)))
    have := sq_nonneg (21 / 20 * (K * (x - u j)))
    linarith
  · rw [Dp_F E.Kn]
    obtain ⟨b1, b2⟩ := E.ra j
    have : 1 < (z + 7) * (z - a j) := by rcases h with h | h <;> nlinarith
    have q := qv_low (E.ra j) (K * (x - u j))
    have := sq_nonneg (K * (x - u j))
    linarith

end one

/-- signs at the cells do not depend on the class -/
theorem Ex.same {m : ℕ} {K γ : ℝ} {u a b a' b' : Fin m → ℝ} (E : Ex K γ u a b) (E' : Ex K γ u a' b') (k : Fin m × Bool) {t r : ℕ} (ht : t < 7 * m + 2) (hr : r < 17) :
    ((Dc K u a b k).F (cl K u a b t) (-8 + (r : ℝ)) < 0 ↔ (Dc K u a' b' k).F (cl K u a' b' t) (-8 + (r : ℝ)) < 0) ∧ ((Dc K u a b k).F (cl K u a b t) (-8 + (r : ℝ)) = 0 ↔ (Dc K u a' b' k).F (cl K u a' b' t) (-8 + (r : ℝ)) = 0) := by
  have pp : ∀ {x y : ℝ}, 0 < x → 0 < y → (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) := fun {x y} hx hy => ⟨⟨fun q => absurd q (not_lt.2 hx.le), fun q => absurd q (not_lt.2 hy.le)⟩, ⟨fun q => absurd q hx.ne', fun q => absurd q hy.ne'⟩⟩
  have tt : ∀ {x y : ℝ}, (x < 0 ∧ y < 0) ∨ (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y) → (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) := by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun q => absurd q h1.ne, fun q => absurd q h2.ne⟩⟩
    · rw [h1, h2]; exact ⟨Iff.rfl, Iff.rfl⟩
    · exact pp h1 h2
  rcases cl_cases (K := K) (u := u) (a := a) (b := b) ht with ⟨q, e⟩ | ⟨q, e⟩ | ⟨j, i, rfl⟩
  · have e' : cl K u a' b' t = -5 := by rw [q]; rfl
    rw [e, e']; exact pp (E.pos_far k (E.bord _ (by norm_num))) (E'.pos_far k (E'.bord _ (by norm_num)))
  · have e' : cl K u a' b' t = 5 := by
      rcases cl_cases (K := K) (u := u) (a := a') (b := b') ht with ⟨q', e'⟩ | ⟨q', e'⟩ | ⟨j, i, h⟩
      · omega
      · exact e'
      · have := j.2; have := i.2; omega
    rw [e, e']; exact pp (E.pos_far k (E.bord _ (by norm_num))) (E'.pos_far k (E'.bord _ (by norm_num)))
  · rw [cl_in, cl_in]
    obtain ⟨j', s⟩ := k
    by_cases h : j = j'
    · subst h
      cases s
      · rw [(E.own j i r).2, (E'.own j i r).2]
        apply tt
        rcases tabm i hr with h | h | h
        · exact Or.inl ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩
        · exact Or.inr (Or.inl ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩)
        · exact Or.inr (Or.inr ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩)
      · rw [(E.own j i r).1, (E'.own j i r).1]
        apply tt
        rcases tabp i hr with h | h | h
        · exact Or.inl ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩
        · exact Or.inr (Or.inl ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩)
        · exact Or.inr (Or.inr ⟨h _ _ (E.ra j) (E.rb j), h _ _ (E'.ra j) (E'.rb j)⟩)
    · exact pp (E.pos_far (j', s) (E.away h i)) (E'.pos_far (j', s) (E'.away h i))

end PT4.Fm
