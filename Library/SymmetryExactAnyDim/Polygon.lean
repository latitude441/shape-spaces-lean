/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.RigidClause
public import Library.SymmetryNoMirror.DoubleCells

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Three sides of a convex polygon are independent.
The sum S(i, .) of the values at the two ends of the side i is 0 on the side i and > 0 on each other side; so three sides are independent, and a linear form that is not 0 is 0 on at most two sides.

Notes on the statements. No cited theorem.

=== STATEMENTS
* SS_lin, indep3', two' : Three sides of a convex polygon are independent.
* meet : Two sides have at most one common column
-/

/-! # Symmetry exact any dim: polygon

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Syd.Pg

export PT4.Equi (sideZ)

section

variable {n : ℕ} [NeZero n] {g : ℕ → ℝ}

omit [NeZero n] in
theorem two_ne (hn : 3 ≤ n) : (1 : ZMod n) + 1 ≠ 0 := fun q => by
  have : ((2 : ℕ) : ZMod n) = 0 := by push_cast; rw [← q]; norm_num
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)

omit [NeZero n] in
/-- two sides have at most one common column -/
theorem meet (hn : 3 ≤ n) {a b x y : ZMod n} (h1 : x = a ∨ x = a + 1) (h2 : x = b ∨ x = b + 1) (h3 : y = a ∨ y = a + 1) (h4 : y = b ∨ y = b + 1) (ne : a ≠ b) : x = y := by
  have t := two_ne hn
  rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
  · rfl
  · rcases h2 with q | q
    · exact absurd q ne
    · rcases h4 with q' | q'
      · exfalso; rw [q, add_assoc] at q'; exact t (by simpa using q')
      · exact absurd (add_right_cancel q') ne
  · rcases h4 with q | q
    · exact absurd q ne
    · rcases h2 with q' | q'
      · exfalso; rw [q, add_assoc] at q'; exact t (by simpa using q')
      · exact absurd (add_right_cancel q') ne
  · rfl

/-- the sum of the values at the two ends of the side i -/
noncomputable def SS (g : ℕ → ℝ) (i : ZMod n) (w : Fin 3 → ℝ) : ℝ := (w 0 + g i.val * w 1 + g i.val ^ 2 * w 2) + (w 0 + g (i + 1).val * w 1 + g (i + 1).val ^ 2 * w 2)

omit [NeZero n] in
theorem SS_side (i j : ZMod n) : SS g i (side n g j.val) = sv n g j.val (pt (g i.val)) + sv n g j.val (pt (g (i + 1).val)) := rfl

theorem SS_self (hg : Inc1 n g) (hn : 3 ≤ n) (i : ZMod n) : SS g i (side n g i.val) = 0 := by
  rw [SS_side, (sideZ hg hn i i).2 (Or.inl rfl), (sideZ hg hn i (i + 1)).2 (Or.inr rfl), add_zero]

theorem SS_pos (hg : Inc1 n g) (hn : 3 ≤ n) {i j : ZMod n} (ne : i ≠ j) : 0 < SS g i (side n g j.val) := by
  have a := (sv_pt hg hn (ZMod.val_lt j) (ZMod.val_lt i)).1
  have b := (sv_pt hg hn (ZMod.val_lt j) (ZMod.val_lt (i + 1))).1
  rw [SS_side]
  refine lt_of_le_of_ne (add_nonneg a b) fun q => ?_
  have za : sv n g j.val (pt (g i.val)) = 0 := by linarith
  have zb : sv n g j.val (pt (g (i + 1).val)) = 0 := by linarith
  have e := meet hn (Or.inl rfl) ((sideZ hg hn j i).1 za) (Or.inr rfl) ((sideZ hg hn j (i + 1)).1 zb) ne
  have : (1 : ZMod n) = 0 := by simpa using e
  exact two_ne hn (by rw [this, add_zero])

omit [NeZero n] in
theorem SS_lin (i : ZMod n) (a1 a2 a3 : ℝ) (u v w : Fin 3 → ℝ) : SS g i (a1 • u + a2 • v + a3 • w) = a1 * SS g i u + a2 * SS g i v + a3 * SS g i w := by
  simp only [SS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem indep3' (hg : Inc1 n g) (hn : 3 ≤ n) {t1 t2 t3 : ZMod n} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    LinearIndependent ℝ ![side n g t1.val, side n g t2.val, side n g t3.val] := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  rw [Fin.sum_univ_three] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
  have z : ∀ t : ZMod n, SS g t (0 : Fin 3 → ℝ) = 0 := fun t => by simp [SS]
  have r1 := SS_lin (g := g) t1 (x 0) (x 1) (x 2) (side n g t1.val) (side n g t2.val) (side n g t3.val)
  have r2 := SS_lin (g := g) t2 (x 0) (x 1) (x 2) (side n g t1.val) (side n g t2.val) (side n g t3.val)
  have r3 := SS_lin (g := g) t3 (x 0) (x 1) (x 2) (side n g t1.val) (side n g t2.val) (side n g t3.val)
  rw [hx, z, SS_self hg hn] at r1 r2 r3
  have p12 := SS_pos hg hn h12; have p13 := SS_pos hg hn h13; have p23 := SS_pos hg hn h23
  have p21 := SS_pos hg hn h12.symm; have p31 := SS_pos hg hn h13.symm; have p32 := SS_pos hg hn h23.symm
  have two : ∀ p q x y : ℝ, 0 < p → 0 < q → x * p + y * q = 0 → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := by
    intro p q x y hp hq e
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · by_contra c; have := mul_pos k hp; have := mul_nonneg (not_lt.1 c) hq.le; linarith
    · by_contra c; have := mul_neg_of_neg_of_pos k hp; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) hq.le; linarith
    · subst k; simpa [hq.ne'] using e
  have a := two _ _ (x 1) (x 2) p12 p13 (by linarith)
  have b := two _ _ (x 0) (x 2) p21 p23 (by linarith)
  have c := two _ _ (x 0) (x 1) p31 p32 (by linarith)
  have g0 : x 0 = 0 := by
    rcases lt_trichotomy (x 0) 0 with k | k | k
    · have := b.2.1 k; have k2 := c.2.1 k; have := a.1 k2; linarith
    · exact k
    · have := b.1 k; have k2 := c.1 k; have := a.2.1 k2; linarith
  intro i
  fin_cases i
  · exact g0
  · exact c.2.2 g0
  · exact b.2.2 g0

theorem two' (hg : Inc1 n g) (hn : 3 ≤ n) (ψ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hψ : ψ ≠ 0) (S : Finset (ZMod n)) (hS : ∀ t ∈ S, ψ (side n g t.val) = 0) : S.card ≤ 2 := by
  by_contra c
  obtain ⟨a, ha, b, hb, d, hd, e1, e2, e3⟩ := Finset.two_lt_card.1 (not_le.1 c)
  have li := indep3' hg hn e1 e2 e3
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  refine hψ (LinearMap.ext_on sp ?_)
  rintro x ⟨i, rfl⟩
  fin_cases i
  · exact hS a ha
  · exact hS b hb
  · exact hS d hd

end

end PT4.Syd.Pg
