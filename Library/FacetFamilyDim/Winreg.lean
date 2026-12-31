/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Known
public import Library.FacetFamilyDim.Base
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryDimension.Rim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The window vectors of a regular family are regular over Q.
The height is a quotient with the denominator g.Z > 0. kappa is linear in the height with rational coefficients; al and be are linear in kappa, so each cap entry is a rational number plus a rational number times the height. A column is a rational number plus a rational multiple of a place, and a place is a constant or a constant - (kappa - 10)/(5 kappa - 8) with 5 kappa - 8 > 1 in the range of the heights. The base vectors have the entries f f', -(f + f'), 1 (with the other sign at the end of the round), and those of the caps.

Notes on the statements. S is any basic set; the pins have rational places. No cited theorem.

=== STATEMENTS
* kp_reg, ycap_reg, mcol_reg, wL_reg : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The heights, the caps, the columns and all vectors of the regular window are regular over Q for a regular family of stars (`kp_reg`, `ycap_reg`, `mcol_reg`, `wL_reg`).
* dg_reg : The heights D j(y) of a regular family of vectors g(y) are regular.
* gb_reg : The vectors of a base are regular
-/

/-! # Facet family dim: winreg

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Ari

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W PT4.Fdm

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.Lay (slp lnk)

open PT4.Arith (pt side Ell)

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

section

variable {T : Type} {E0 H0 : Finset (MvPolynomial T ℚ)} {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

theorem rat_z (z : ℤ) : IsRat (z : ℝ) := ⟨z, by push_cast; rfl⟩

theorem reg_z (z : ℤ) : Reg E0 H0 fun _ => (z : ℝ) := PT4.Fm.reg_rat (rat_z z)

theorem dg_reg (sq : ∀ j l, IsRat (d.s j l)) {g : Basic E0 H0 → C → FF r} (am : ∀ c m, Reg E0 H0 fun y => (g y c).1 m) (as : ∀ c j, Reg E0 H0 fun y => (g y c).2 j) (g4 : ∀ y c, (g y c).1 4 ≠ 0) (j : J) :
    Reg E0 H0 fun y => dg d q (g y) j := by
  unfold dg Pd.hgt
  refine Reg.sub (Reg.div (Reg.neg ?_) (am _ _) fun y => g4 y _) (PT4.Fm.reg_rat ?_)
  · unfold Pd.pin
    simp only [pnt_all]
    refine Reg.add (Reg.add (Reg.add (Reg.add (Reg.add (am _ _) ((reg_z _).mul (am _ _))) (Reg.mul (PT4.Fm.reg_rat ?_) (am _ _))) ((reg_z _).mul (am _ _))) (Reg.mul Reg.zero (am _ _))) (Reg.sum _ fun l => (PT4.Fm.reg_rat (sq j l)).mul (as _ _))
    exact ⟨(d.u j : ℚ) ^ 2, by push_cast; rfl⟩
  · exact ⟨(d.v j : ℚ) ^ 2, by push_cast; rfl⟩

theorem slp_rat (i : Fin (r + 2)) (l : Fin r) : IsRat (slp r i l) := by unfold slp; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem rat_sum {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, IsRat (f i)) : IsRat (∑ i ∈ s, f i) := by
  choose g hg using h
  exact ⟨∑ i ∈ s, g i, by push_cast; exact Finset.sum_congr rfl fun i _ => hg i⟩

/-- kappa is regular -/
theorem kp_reg (sq : ∀ j l, IsRat (d.s j l)) (ρ : ℕ) {D : Basic E0 H0 → ℝ} (hD : Reg E0 H0 D) (j : J) (i : Fin (r + 2)) : Reg E0 H0 fun y => kp d ρ (D y) j i := by
  obtain ⟨s, hs⟩ := rat_sum Finset.univ fun l => (slp_rat i l).mul (sq j l)
  have e : ∀ y, kp d ρ (D y) j i = ((2 * ((105 * (ρ : ℚ) ^ 2) ^ 2 - s / 25 - 84 * (ρ : ℚ) ^ 2 + 5 * ρ) / (105 * (ρ : ℚ) ^ 2 + ρ) : ℚ) : ℝ) + ((2 / (105 * (ρ : ℚ) ^ 2 + ρ) : ℚ) : ℝ) * D y := fun y => by
    unfold kp Rr; rw [hs]; push_cast; ring
  simp only [e]
  exact (Reg.const _).add ((Reg.const _).mul hD)

theorem sgn_rat (i : Fin (r + 2)) : IsRat (sgn i) := by unfold sgn; split_ifs; exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]

/-- the caps are regular -/
theorem ycap_reg (sq : ∀ j l, IsRat (d.s j l)) (ka ρ : ℕ) {D : Basic E0 H0 → ℝ} (hD : Reg E0 H0 D) (j : J) (i : Fin (r + 2)) :
    (∀ m, Reg E0 H0 fun y => (ycap d ka ρ (D y) j i).1 m) ∧ ∀ l, Reg E0 H0 fun y => (ycap d ka ρ (D y) j i).2 l := by
  have k := kp_reg sq ρ hD j i
  obtain ⟨s, hs⟩ := sgn_rat i
  have key : ∀ (a b : ℚ) {F : Basic E0 H0 → ℝ}, (∀ y, F y = (a : ℝ) + b * kp d ρ (D y) j i) → Reg E0 H0 F := fun a b F h => by
    rw [show F = _ from funext h]; exact (Reg.const _).add ((Reg.const _).mul k)
  let c : ℚ := ka / ((i : ℕ) + 1)
  have hc : (ka : ℝ) / ((i : ℕ) + 1) = (c : ℝ) := by show _ = (((ka : ℚ) / ((i : ℕ) + 1) : ℚ) : ℝ); push_cast; rfl
  constructor
  · intro m
    fin_cases m
    · refine key (-(8 / 42) * (c ^ 2 * (d.u j : ℚ) ^ 2 + 42 * ρ * c * d.u j + 441 * (ρ : ℚ) ^ 2) + 10 / 42 * (c * d.u j + 21 * ρ) + (d.v j : ℚ) ^ 2 - s * (2 * (105 * (ρ : ℚ) ^ 2)) * d.v j + (105 * (ρ : ℚ) ^ 2) ^ 2)
        (5 / 42 * (c ^ 2 * (d.u j : ℚ) ^ 2 + 42 * ρ * c * d.u j + 441 * (ρ : ℚ) ^ 2) - 1 / 42 * (c * d.u j + 21 * ρ) + s * d.v j - 105 * (ρ : ℚ) ^ 2) fun y => ?_
      show al _ * _ - be _ * _ + _ - _ * _ * _ + _ - _ = _
      rw [hc, hs]; unfold al be Rr; push_cast; ring
    · refine key (-(8 / 42) * (-2 * c ^ 2 * d.u j - 42 * ρ * c) - 10 / 42 * c) (5 / 42 * (-2 * c ^ 2 * d.u j - 42 * ρ * c) + 1 / 42 * c) fun y => ?_
      show al _ * _ + be _ * _ = _
      rw [hc]; unfold al be; push_cast; ring
    · refine key (-(8 / 42) * c ^ 2) (5 / 42 * c ^ 2) fun y => ?_
      show al _ * _ = _
      rw [hc]; unfold al; push_cast; ring
    · refine key (-2 * d.v j + s * (2 * (105 * (ρ : ℚ) ^ 2))) (-s) fun y => ?_
      show -2 * _ + _ * _ = _
      rw [hs]; unfold Rr; push_cast; ring
    · exact Reg.one
  · intro l
    show Reg E0 H0 fun _ => -(slp r i l) / 25
    obtain ⟨t, ht⟩ := slp_rat i l
    exact PT4.Fm.reg_rat ⟨-t / 25, by rw [ht]; push_cast; rfl⟩

/-- the columns are regular -/
theorem mcol_reg (sq : ∀ j l, IsRat (d.s j l)) (ka ρ : ℕ) {D : Basic E0 H0 → ℝ} (hD : Reg E0 H0 D) (j : J) (i : Fin (r + 2)) (hbig : ∀ y, 9 ≤ 5 * kp d ρ (D y) j i) (k : Fin 6) : Reg E0 H0 fun y => mcol d ka ρ (D y) j i k := by
  have kr := kp_reg sq ρ hD j i
  have q5 : Reg E0 H0 fun _ => (5 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 5
  have q8 : Reg E0 H0 fun _ => (8 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 8
  have q10 : Reg E0 H0 fun _ => (10 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 10
  have q3 : Reg E0 H0 fun _ => (3 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 3
  have q4 : Reg E0 H0 fun _ => (-4 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) (-4)
  have rg : Reg E0 H0 fun y => rr (kp d ρ (D y) j i) := by
    have e : ∀ y, rr (kp d ρ (D y) j i) = (kp d ρ (D y) j i - 10) / (5 * kp d ρ (D y) j i - 8) := fun y => by unfold rr; rw [max_eq_left (by linarith [hbig y])]
    simp only [e]
    exact (kr.sub q10).div ((q5.mul kr).sub q8) fun y => by linarith [hbig y]
  have o : Reg E0 H0 fun y => of6 (kp d ρ (D y) j i) k := by
    unfold of6
    split_ifs
    · exact Reg.zero
    · simpa using Reg.const (E := E0) (H := H0) (-3)
    · simpa using Reg.const (E := E0) (H := H0) 4
    · exact q3.sub rg
    · exact q4.sub rg
    · simpa using Reg.const (E := E0) (H := H0) (-(1 / 5))
  have e : ∀ y, mcol d ka ρ (D y) j i k = ((d.u j + ((i : ℕ) + 1) * (21 * ρ) / ka : ℚ) : ℝ) + ((((i : ℕ) + 1) / ka : ℚ) : ℝ) * of6 (kp d ρ (D y) j i) k := fun y => by unfold mcol; push_cast; ring
  simp only [e]
  exact (Reg.const _).add ((Reg.const _).mul o)

/-- the vectors of a base are regular -/
theorem gb_reg {n m : ℕ} (n0 : 0 < n) (m0 : 0 < m) {κ Λ : Type} {f : Basic E0 H0 → ℕ → ℝ} {g : ℕ → ℝ} {E : Basic E0 H0 → κ → Ell} {ok : ZMod n → ZMod m → Prop} {Lv : Basic E0 H0 → Λ → FF r}
    (hf : ∀ t < n, Reg E0 H0 fun y => f y t) (hg : ∀ t < m, IsRat (g t)) (hE : ∀ k a, Reg E0 H0 fun y => (E y k).vec a) (hL : ∀ l, (∀ a, Reg E0 H0 fun y => (Lv y l).1 a) ∧ ∀ j, Reg E0 H0 fun y => (Lv y l).2 j) (u : Ix n m κ r Λ) :
    (∀ a, Reg E0 H0 fun y => ((gbase n m (f y) g (E y) ok).vec (Lv y) u).1 a) ∧ ∀ j, Reg E0 H0 fun y => ((gbase n m (f y) g (E y) ok).vec (Lv y) u).2 j := by
  have : NeZero n := ⟨n0.ne'⟩
  have : NeZero m := ⟨m0.ne'⟩
  have sd : ∀ (n : ℕ) (f : Basic E0 H0 → ℕ → ℝ), (∀ t, t < n → Reg E0 H0 fun y => f y t) → ∀ t, t < n → ∀ k : Fin 3, Reg E0 H0 fun y => side n (f y) t k := by
    intro n f hf t ht k
    unfold side
    by_cases q : t + 1 < n
    · simp only [q, ite_true]
      fin_cases k
      · exact (hf _ ht).mul (hf _ q)
      · exact ((hf _ ht).add (hf _ q)).neg
      · exact Reg.one
    · simp only [q, ite_false]
      fin_cases k
      · exact ((hf _ ht).mul (hf 0 (by omega))).neg
      · exact (hf _ ht).add (hf 0 (by omega))
      · exact Reg.one.neg
  have qr : ∀ x : ℚ, Reg E0 H0 fun _ => (x : ℝ) := Reg.const
  rcases u with t | c | k | j | j | l
  · have s := sd n f hf t.val (ZMod.val_lt t)
    refine ⟨fun a => ?_, fun _ => Reg.zero⟩
    fin_cases a
    exacts [s 0, s 1, s 2, Reg.zero, Reg.zero]
  · have s := sd m (fun _ => g) (fun t ht => PT4.Fm.reg_rat (hg t ht)) c.val (ZMod.val_lt c)
    refine ⟨fun a => ?_, fun _ => Reg.zero⟩
    fin_cases a
    exacts [s 0, Reg.zero, Reg.zero, s 1, s 2]
  · exact ⟨fun a => hE k a, fun _ => Reg.zero⟩
  · refine ⟨fun a => ?_, fun l => ?_⟩
    · show Reg E0 H0 fun _ => (PT4.Dim.pp (r := r) j).1 a
      refine PT4.Fm.reg_rat ?_
      exact ⟨0, by simp [PT4.Dim.pp]⟩
    · show Reg E0 H0 fun _ => (PT4.Dim.pp (r := r) j).2 l
      refine PT4.Fm.reg_rat ?_
      by_cases e : l = j
      · subst e; exact ⟨1, by simp [PT4.Dim.pp]⟩
      · exact ⟨0, by simp [PT4.Dim.pp, e]⟩
  · refine ⟨fun a => ?_, fun l => ?_⟩
    · show Reg E0 H0 fun _ => (PT4.Dim.qq (r := r) j).1 a
      refine PT4.Fm.reg_rat ?_
      fin_cases a
      exacts [⟨1, by simp [PT4.Dim.qq, PT4.Dim.one]⟩, ⟨0, by simp [PT4.Dim.qq, PT4.Dim.one]⟩, ⟨0, by simp [PT4.Dim.qq, PT4.Dim.one]⟩, ⟨0, by simp [PT4.Dim.qq, PT4.Dim.one]⟩, ⟨0, by simp [PT4.Dim.qq, PT4.Dim.one]⟩]
    · show Reg E0 H0 fun _ => (PT4.Dim.qq (r := r) j).2 l
      refine PT4.Fm.reg_rat ?_
      by_cases e : l = j
      · subst e; exact ⟨-1, by simp [PT4.Dim.qq]⟩
      · exact ⟨0, by simp [PT4.Dim.qq, e]⟩
  · exact hL l

/-- the caps and the facet vectors are regular -/
theorem wL_reg (sq : ∀ j l, IsRat (d.s j l)) {g : Basic E0 H0 → C → FF r} (am : ∀ c m, Reg E0 H0 fun y => (g y c).1 m) (as : ∀ c j, Reg E0 H0 fun y => (g y c).2 j) {D : Basic E0 H0 → J → ℝ} (hD : ∀ j, Reg E0 H0 fun y => D y j) (l : Kp r J ⊕ C) :
    (∀ a, Reg E0 H0 fun y => (wL d A (D y) (g y) l).1 a) ∧ ∀ j, Reg E0 H0 fun y => (wL d A (D y) (g y) l).2 j := by
  rcases l with (p | p) | c
  · exact ycap_reg sq A.ka A.ρ (hD p.1) p.1 p.2
  · refine ⟨fun a => ?_, fun l => ?_⟩
    · show Reg E0 H0 fun _ => (lnk (r := r) (A.M p) p.1).1 a
      refine PT4.Fm.reg_rat ?_
      fin_cases a
      exacts [⟨(A.M p : ℚ) ^ 2 - 4, by push_cast; rfl⟩, ⟨-2 * (A.M p : ℚ), by push_cast; rfl⟩, ⟨1, by push_cast; rfl⟩, ⟨0, by push_cast; rfl⟩, ⟨1, by push_cast; rfl⟩]
    · show Reg E0 H0 fun _ => (lnk (r := r) (A.M p) p.1).2 l
      refine PT4.Fm.reg_rat ?_
      by_cases e : l = p.1
      · subst e; exact ⟨3, by simp [lnk]⟩
      · exact ⟨0, by simp [lnk, e]⟩
  · exact ⟨am c, as c⟩

end

end PT4.Fdm.W
