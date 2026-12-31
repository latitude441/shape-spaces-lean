/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PerClass.Ext

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Given a core and n names j 0, .., j (n-1) whose fractional parts are in this order for each y, there is a core with the same Y that has n more columns, all in one unit interval (c, c+1), with exactly these fractional parts.
Let P + f be the old column, c = 12 (N1 + 9) + 3, D = c - P. For i0 = c - 2 and i0 = c - 1 the chord cap [P + f, i0 + D | i0, c + f] has the same sum on both rows. Two such relations with fixed integer points i0, i0 + D and the fixed old point give the new point (c + f, (c + f)^2) (`copy`).

Notes on the statements. For all cores and all n; the order hypothesis is needed because the order of the columns must not depend on y.

=== STATEMENTS
* copy_ext, copy : Let a core and n of its names be given whose fractional parts are in this order for each y. Then there is a core with the same set Y that has n more columns, all in one unit interval (c, c+1) with c = 12 (N1 + 9) + 3, with exactly these fractional parts (`Core.copy`).
-/

/-! # Per class: copy

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Per

variable {Λ Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

/-- the place of the copies -/
def cpl (N1 : ℕ) : ℕ := 12 * (N1 + 9) + 3

/-- the fractional part of the column a -/
def frc (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (y : Y) (a : Λ) : ℝ := ξ y a - pl a

/-- the copies -/
def cxi {n : ℕ} (N1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (j : Fin n → Λ) (y : Y) (i : Fin n) : ℝ := cpl N1 + frc pl ξ y (j i)

/-- the source of the cap k -/
def src {n : ℕ} (k : Fin (2 * n)) : Fin n := ⟨k / 2, by omega⟩

/-- the four columns of the cap k -/
def cq {n : ℕ} (N1 : ℕ) (pl : Λ → ℕ) (j : Fin n → Λ) (k : Fin (2 * n)) : Fin 4 → ℕ ⊕ (Λ ⊕ Fin n) :=
  ![.inr (.inl (j (src k))), .inl (cpl N1 - 2 + k % 2 + (cpl N1 - pl (j (src k)))), .inl (cpl N1 - 2 + k % 2), .inr (.inr (src k))]

theorem copy_ext (h : Names N1 pl ξ) {n : ℕ} (j : Fin n → Λ) (hj : ∀ y, StrictMono fun i => frc pl ξ y (j i)) :
    Ext N1 (2 * cpl N1) pl (fun _ : Fin n => cpl N1) ξ (cxi N1 pl ξ j) (cq N1 pl j) := by
  have cb : 12 * N1 + 111 = cpl N1 := by unfold cpl; ring
  have fr : ∀ y a, 0 < frc pl ξ y a ∧ frc pl ξ y a < 1 := by
    intro y a; obtain ⟨h1, h2⟩ := h.bd y a; unfold frc; constructor <;> linarith
  refine ⟨by omega, fun _ => by omega, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro (a | b)
    · have := h.pl4 a; show 4 ≤ pl a ∧ pl a < _; omega
    · show 4 ≤ cpl N1 ∧ cpl N1 < _; omega
  · rintro (a | b)
    · exact h.od a
    · show cpl N1 % 12 = 3 ∨ _; left; omega
  · rintro y (a | b)
    · exact h.bd y a
    · have := fr y (j b)
      show (cpl N1 : ℝ) < cpl N1 + _ ∧ (cpl N1 : ℝ) + _ < cpl N1 + 1
      constructor <;> linarith
  · have lo : ∀ y a, ξ y a < cpl N1 := by
      intro y a
      have h1 := (h.bd y a).2
      have h2 : ((pl a + 1 : ℕ) : ℝ) ≤ cpl N1 := by exact_mod_cast (by have := h.pl4 a; omega : pl a + 1 ≤ cpl N1)
      push_cast at h2; linarith
    rintro y y' (a | a) (b | b) k
    · exact h.ord y y' a b k
    · have := lo y' a; have := (fr y' (j b)).1
      show ξ y' a < cpl N1 + _; linarith
    · have q := lo y b; have q' := (fr y (j a)).1
      have k' : (cpl N1 : ℝ) + frc pl ξ y (j a) < ξ y b := k
      linarith
    · have k' : (cpl N1 : ℝ) + frc pl ξ y (j a) < cpl N1 + frc pl ξ y (j b) := k
      have ab : a < b := (hj y).lt_iff_lt.1 (by show frc pl ξ y (j a) < frc pl ξ y (j b); linarith)
      have := hj y' ab
      show (cpl N1 : ℝ) + frc pl ξ y' (j a) < cpl N1 + frc pl ξ y' (j b)
      have : frc pl ξ y' (j a) < frc pl ξ y' (j b) := this
      linarith
  · have lo : ∀ y a, ξ y a < cpl N1 := by
      intro y a
      have h1 := (h.bd y a).2
      have h2 : ((pl a + 1 : ℕ) : ℝ) ≤ cpl N1 := by exact_mod_cast (by have := h.pl4 a; omega : pl a + 1 ≤ cpl N1)
      push_cast at h2; linarith
    rintro y (a | a) (b | b) k
    · exact congrArg _ (h.inx y a b k)
    · have := lo y a; have := (fr y (j b)).1
      have k' : ξ y a = cpl N1 + frc pl ξ y (j b) := k
      linarith
    · have := lo y b; have := (fr y (j a)).1
      have k' : cpl N1 + frc pl ξ y (j a) = ξ y b := k
      linarith
    · have k' : (cpl N1 : ℝ) + frc pl ξ y (j a) = cpl N1 + frc pl ξ y (j b) := k
      exact congrArg _ ((hj y).injective (by show frc pl ξ y (j a) = frc pl ξ y (j b); linarith))
  · intro y k
    have p := h.pl4 (j (src k))
    have f := fr y (j (src k))
    have hb := h.bd y (j (src k))
    have cR : 12 * (N1 : ℝ) + 111 = cpl N1 := by exact_mod_cast cb
    have pR : (pl (j (src k)) : ℝ) + 1 ≤ N1 := by exact_mod_cast p.2
    have nR : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    have i0 : ((cpl N1 - 2 + (k : ℕ) % 2 : ℕ) : ℝ) = cpl N1 - 2 + ((k : ℕ) % 2 : ℕ) := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    have i1 : ((cpl N1 - 2 + (k : ℕ) % 2 + (cpl N1 - pl (j (src k))) : ℕ) : ℝ) = cpl N1 - 2 + ((k : ℕ) % 2 : ℕ) + (cpl N1 - pl (j (src k))) := by rw [Nat.cast_add, i0, Nat.cast_sub (by omega)]
    have k2 : (0 : ℝ) ≤ ((k : ℕ) % 2 : ℕ) ∧ (((k : ℕ) % 2 : ℕ) : ℝ) ≤ 1 := ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (k : ℕ) % 2 ≤ 1)⟩
    show Ch (ξ y (j (src k))) ((cpl N1 - 2 + (k : ℕ) % 2 + (cpl N1 - pl (j (src k))) : ℕ) : ℝ) ((cpl N1 - 2 + (k : ℕ) % 2 : ℕ) : ℝ) (cpl N1 + frc pl ξ y (j (src k)))
    rw [i0, i1]
    have e : ξ y (j (src k)) = pl (j (src k)) + frc pl ξ y (j (src k)) := by unfold frc; ring
    rw [e]
    obtain ⟨f1, f2⟩ := f
    obtain ⟨k3, k4⟩ := k2
    constructor <;> linarith
  · intro y k
    have p := h.pl4 (j (src k))
    show ((cpl N1 - 2 + (k : ℕ) % 2 + (cpl N1 - pl (j (src k))) : ℕ) : ℝ) ≤ ((2 * cpl N1 : ℕ) : ℝ) - 1
    have : cpl N1 - 2 + (k : ℕ) % 2 + (cpl N1 - pl (j (src k))) + 1 ≤ 2 * cpl N1 := by omega
    have : ((cpl N1 - 2 + (k : ℕ) % 2 + (cpl N1 - pl (j (src k))) + 1 : ℕ) : ℝ) ≤ ((2 * cpl N1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_add] at this; push_cast at this ⊢; linarith
  · intro y B hB ho hr b
    have p := h.pl4 (j b)
    have r0 := hr ⟨2 * b, by omega⟩
    have r1 := hr ⟨2 * b + 1, by omega⟩
    have s0 : src (n := n) ⟨2 * b, by omega⟩ = b := Fin.ext (by show 2 * (b : ℕ) / 2 = b; omega)
    have s1 : src (n := n) ⟨2 * b + 1, by omega⟩ = b := Fin.ext (by show (2 * (b : ℕ) + 1) / 2 = b; omega)
    have m0 : 2 * (b : ℕ) % 2 = 0 := by omega
    have m1 : (2 * (b : ℕ) + 1) % 2 = 1 := by omega
    simp only [cq, s0, s1, m0, m1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ho] at r0 r1
    rw [hB _ (by omega), hB _ (by omega)] at r0 r1
    simp only [pt] at r0 r1
    have i0 : ((cpl N1 - 2 + 0 : ℕ) : ℝ) = cpl N1 - 2 := by rw [add_zero, Nat.cast_sub (by omega)]; norm_num
    have i1 : ((cpl N1 - 2 + 1 : ℕ) : ℝ) = cpl N1 - 2 + 1 := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; norm_num
    have d : ((cpl N1 - pl (j b) : ℕ) : ℝ) = cpl N1 - pl (j b) := Nat.cast_sub (by omega)
    rw [Nat.cast_add _ (cpl N1 - pl (j b)), i0, d] at r0
    rw [Nat.cast_add _ (cpl N1 - pl (j b)), i1, d] at r1
    have hb := h.bd y (j b)
    have cR : 12 * (N1 : ℝ) + 111 = cpl N1 := by exact_mod_cast cb
    have pR : (pl (j b) : ℝ) + 1 ≤ N1 := by exact_mod_cast p.2
    have nR : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    obtain ⟨q1, q2⟩ := copy (u := ξ y (j b)) (U := (B (.inr (.inr b))).1) (V := (B (.inr (.inr b))).2) (i := cpl N1 - 2) (D := cpl N1 - pl (j b))
      (by linear_combination r0) (by linear_combination r1) (by intro q; linarith [hb.2]) (by intro q; linarith [hb.2])
    have e : ξ y (j b) + ((cpl N1 : ℝ) - pl (j b)) = cxi N1 pl ξ j y b := by unfold cxi frc; ring
    rw [e] at q1 q2
    exact Prod.ext q1 q2

theorem Core.copy (K : Core N1 M1 pl ξ C) {n : ℕ} (j : Fin n → Λ) (hj : ∀ y, StrictMono fun i => frc pl ξ y (j i)) :
    Core (2 * cpl N1) (M1 + 4 * (2 * n) + 4) (Sum.elim pl fun _ : Fin n => cpl N1) (exi ξ (cxi N1 pl ξ j)) (exC M1 ξ (cxi N1 pl ξ j) C (cq N1 pl j)) :=
  K.ext (copy_ext K.nm j hj)

end PT4.Per
