/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Any
public import Library.BasicSys.Defs
public import Library.Classes.Cone
public import Library.Classes.Lattice
public import Library.Classes.Model
public import Library.Classes.Sys
public import Library.FacetEveryDimension.Base
public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetEveryDimension.BaseGhost
public import Library.FacetEveryDimension.BaseHost
public import Library.FacetEveryDimension.Box
public import Library.FacetFamilyEveryType.Regcore
public import Library.FacetGeneric.Family
public import Library.FacetGeneric.Host
public import Library.FacetGeneric.Shift
public import Library.FacetLists.Reg
public import Library.FacetLists.Weak
public import Library.MarkedFacetSteps.LockAddCore
public import Library.MarkedFacetSteps.LockLayout
public import Library.NumberFields.Columns
public import Library.NumberFields.Defs
public import Library.PerClass.Core
public import Library.Universal.Bridge
public import Library.Universal.Caps
public import Library.Universal.Col
public import Library.Universal.Lay
public import Library.Universal.Main
public import Library.Universal.Top
public import Library.LargeHosts.Window

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `inputP`: let S be a non-empty basic set and x_a finitely many regular functions on S near integers m_a that are divisible by 12. S and the x_a are the solutions of an elementary system: finitely many names, equations x + y = z, xy = z and constants, with exactly one solution for each point of S, and regular in it. Each name is replaced by a number that is near an integer place, so that all columns of the arithmetic are apart from each other.
(2) `mov_of_core`: a list with the properties `Core` whose further columns are in the window or left of it gives a family of bases with a moving window. Shift the centre (k₀, b₀) to (0, 0). The columns with |x - k₀| ≤ R + 1, R = (2q + 3)², are the integers and the columns k₀ + x_a. The ghost cap x² + z² - R² marks the cells that are not used. Then the lattice of the vertices, the lock and the known vectors are those of the base family.
(3) The signs of the ghost cap, and the columns and caps of the arithmetic as regular functions, are computed from the formulas.

Notes on the statements. No cited theorem.

=== STATEMENTS
* mov_of_core : a core with columns that move in a window is a family of bases with a moving window.
* inputP : regular functions on a basic set with constant integer parts that are divisible by 12 are the functions of a base host.
* the lemmas on regularity : the columns and the caps of the arithmetic are regular in the point of the basic set.
-/

/-! # Hosts of every large size: the input of the arithmetic -/

open PT4.Red hiding val aff
open Module Matrix PT4.Arith PT4.Per PT4.Ari
open PT4.Cls (VV EE gvec okc okc_same Same Grid Inc1)
open PT4.Dim (Base F5)
open PT4.Dim.K (GoodK bv)
open PT4.Fb (Host Etr Etr_F Etr_vec th bx)
open PT4.Fp (Reg)
open PT4.Fm (IsRat)

namespace PT4.Fdm.Big
open PT4.Dm PT4.Dm.W

set_option maxHeartbeats 1000000 in
/-- A CORE WITH COLUMNS THAT MOVE IN A WINDOW is a family of bases with a moving window, after the shift of the window centre (k₀, b₀) to (0, 0). Each further column is in the window (then it is k₀ + x y a) or left of it, and the caps are positive in the window.
HAND PROOF. The columns with |x - k₀| ≤ R + 1, R = (2q + 3)², are the integers and the columns k₀ + x y a. The ghost cap x² + z² - R² marks the cells that are not used. Then `Host_pre` gives the lattice, the lock and the known vectors, as in `familyBaseR`. -/
theorem mov_of_core {Λ ι Y α : Type} [Fintype Λ] [Finite ι] [Finite α] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell} (K : Core N1 M1 pl ξ C) (y0 : Y) (k0 b0 q : ℕ) (x : Y → α → ℝ) (z : α → ℤ)
    (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1) (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (hq : ∀ y a, |x y a| < 2 * q + 3)
    (p : α → Λ) (hp : ∀ y a, ξ y (p a) = k0 + x y a) (far : ∀ b, (∃ a, p a = b) ∨ pl b + ((2 * q + 3) ^ 2 + 2) ≤ k0) (h1 : (2 * q + 3) ^ 2 + 2 ≤ k0) (h2 : k0 + ((2 * q + 3) ^ 2 + 2) ≤ N1) (h3 : (2 * q + 3) ^ 2 + 2 ≤ b0) (h4 : b0 + ((2 * q + 3) ^ 2 + 2) ≤ M1)
    (free : ∀ y i (τ : ℕ ⊕ Λ) (r : ℕ), |cv (ξ y) τ - k0| ≤ ((2 * q + 3) ^ 2 : ℕ) + 1 → |(r : ℝ) - b0| ≤ ((2 * q + 3) ^ 2 : ℕ) + 1 → 0 < (C y i).F (cv (ξ y) τ) r) :
    ∃ ok, MovFam (N1 + Fintype.card Λ + 100 + 1) (mm M1) (fun y t => 1 * col N1 (XF (ξ y)) t + -(k0 : ℝ)) (fun r => (r : ℝ) + -(b0 : ℝ)) (fun y k => Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) k)) ok x q := by
  classical
  let R : ℕ := (2 * q + 3) ^ 2
  have R9 : 9 ≤ R := by
    have := Nat.pow_le_pow_left (show 3 ≤ 2 * q + 3 by omega) 2
    exact this
  have Rq : 2 * q + 3 ≤ R := by show 2 * q + 3 ≤ (2 * q + 3) ^ 2; nlinarith
  have Rr : (R : ℝ) = (2 * q + 3) ^ 2 := by show (((2 * q + 3) ^ 2 : ℕ) : ℝ) = _; push_cast; ring
  have Rq' : (2 * q + 3 : ℝ) ≤ R := by exact_mod_cast Rq
  have R9' : (9 : ℝ) ≤ R := by exact_mod_cast R9
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  -- the joined functions
  let ι := {j : ℤ // j ∈ Finset.Icc (-(R : ℤ)) R} ⊕ α
  let w : Y → ι → ℝ := fun y => Sum.elim (fun j => (j.1 : ℝ)) (x y)
  have le1 : ∀ y a (j : ℤ), (j : ℝ) ≤ x y a ↔ j ≤ z a := fun y a j => by
    constructor
    · intro h
      have : (j : ℝ) < ((z a + 1 : ℤ) : ℝ) := by push_cast; exact h.trans_lt (hz y a).2
      have : j < z a + 1 := by exact_mod_cast this
      omega
    · intro h
      have : (j : ℝ) ≤ z a := by exact_mod_cast h
      exact this.trans (hz y a).1.le
  have le2 : ∀ y a (j : ℤ), x y a ≤ (j : ℝ) ↔ z a + 1 ≤ j := fun y a j => by
    constructor
    · intro h
      have : (z a : ℝ) < j := (hz y a).1.trans_le h
      have : z a < j := by exact_mod_cast this
      omega
    · intro h
      have : ((z a + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast h
      push_cast at this
      exact (hz y a).2.le.trans this
  have hw : ∀ y y' i i', w y i ≤ w y i' → w y' i ≤ w y' i' := by
    rintro y y' (j | a) (j' | a') h
    · exact h
    · exact (le1 y' a' j.1).2 ((le1 y a' j.1).1 h)
    · exact (le2 y' a j'.1).2 ((le2 y a j'.1).1 h)
    · exact hord y y' a a' h
  obtain ⟨n', c, cm, cs⟩ := sortc y0 w hw
  let X : Y → Fin n' → ℝ := fun y j => w y (c j)
  have int0 : ∀ j : ℤ, |j| ≤ R → ∃ i, ∀ y, X y i = j := fun j hj => by
    obtain ⟨i, hi⟩ := cs (.inl ⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩)
    exact ⟨i, fun y => (hi y).symm⟩
  have wb : ∀ y i, |w y i| ≤ R := by
    rintro y (j | a)
    · have := abs_le.2 (Finset.mem_Icc.1 j.2)
      have : ((|j.1| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    · exact (hq y a).le.trans Rq'
  let a : ℚ := -((R : ℚ) + 1)
  let b : ℚ := (R : ℚ) + 1
  have ha : (a : ℝ) = -((R : ℝ) + 1) := by simp only [a]; push_cast; ring
  have hb : (b : ℝ) = (R : ℝ) + 1 := by simp only [b]; push_cast; ring
  have Xb : ∀ y j, (a : ℝ) < X y j ∧ X y j < b := fun y j => by
    have := abs_le.1 (wb y (c j))
    rw [ha, hb]; constructor <;> linarith [this.1, this.2]
  -- the signs of the ghost cap
  have sg : ∀ y y' j (r : ℤ), (X y j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2) ∧ (X y j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2) := by
    intro y y' j r
    show (w y (c j) ^ 2 + _ < _ ↔ w y' (c j) ^ 2 + _ < _) ∧ (w y (c j) ^ 2 + _ = _ ↔ w y' (c j) ^ 2 + _ = _)
    rcases c j with i | i
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · show (x y i ^ 2 + _ < _ ↔ x y' i ^ 2 + _ < _) ∧ (x y i ^ 2 + _ = _ ↔ x y' i ^ 2 + _ = _)
      by_cases hr' : |r| < R
      · have k1 : (|(r : ℝ)|) ≤ R - 1 := by
          have : |r| ≤ (R : ℤ) - 1 := by omega
          exact_mod_cast this
        have k2 : (r : ℝ) ^ 2 ≤ ((R : ℝ) - 1) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
        have k3 : ∀ y, x y i ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2 := fun y => by
          have : x y i ^ 2 < (2 * q + 3) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ (hq y i) (abs_nonneg _) two_ne_zero
          rw [← Rr] at this
          nlinarith
        exact ⟨iff_of_true (k3 y) (k3 y'), iff_of_false (k3 y).ne (k3 y').ne⟩
      · have k1 : (R : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast not_lt.1 hr'
        have k2 : (R : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← sq_abs (r : ℝ)]; exact pow_le_pow_left₀ (by positivity) k1 2
        have k3 : ∀ y, (R : ℝ) ^ 2 < x y i ^ 2 + (r : ℝ) ^ 2 := fun y => by
          have : x y i ≠ 0 := fun h => by
            have u1 := (le1 y i 0).1 (by rw [h]; simp)
            have u2 := (le2 y i 0).1 (by rw [h]; simp)
            omega
          have : 0 < x y i ^ 2 := by positivity
          linarith
        exact ⟨iff_of_false (k3 y).not_gt (k3 y').not_gt, iff_of_false (k3 y).ne' (k3 y').ne'⟩
  have hW := ghost_win R (by omega) ha hb X cm Xb (by obtain ⟨j, h⟩ := int0 R (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩)
    (by obtain ⟨j, h⟩ := int0 (-R) (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩) (by obtain ⟨j, h⟩ := int0 0 (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩) sg
  -- the host
  let d : ℝ := k0
  have k1' : ((R : ℝ) + 2) ≤ k0 := by exact_mod_cast h1
  have k2' : (k0 : ℝ) + (R + 2) ≤ N1 := by exact_mod_cast h2
  have nm := K.nm
  have finc : ∀ y, Inc1 (N1 + Fintype.card Λ + 100 + 1) (col N1 (XF (ξ y))) := fun y a b ab hb => col_mono (nm.good y) ab (by rw [nm.nn_eq]; exact hb)
  have lt_of : ∀ y {a b : ℕ}, a < N1 + Fintype.card Λ + 100 + 1 → b < N1 + Fintype.card Λ + 100 + 1 → col N1 (XF (ξ y)) a ≤ col N1 (XF (ξ y)) b → a ≤ b := fun y a b ha hb h => by
    by_contra c; exact absurd (finc y b a (not_le.1 c) ha) (not_lt.2 h)
  have ends : ∀ m : ℕ, m ≤ N1 + 100 → ∃ t, t < N1 + Fintype.card Λ + 100 + 1 ∧ ∀ y, col N1 (XF (ξ y)) t = m := fun m hm => by
    obtain ⟨t, ht, e⟩ := nm.col_of y0 (τ := .inl m) hm
    refine ⟨t, ht, fun y => ?_⟩
    obtain ⟨τ, -, e1, e2⟩ := nm.col_tau y0 y ht
    have : (.inl m : ℕ ⊕ Λ) = τ := nm.cv_inj y0 (e.symm.trans e1)
    rw [e2, ← this]; rfl
  obtain ⟨t0, ht0, f0⟩ := ends (k0 - (R + 1)) (by omega)
  obtain ⟨t1, ht1, f1⟩ := ends (k0 + (R + 1)) (by omega)
  have f0 : ∀ y, col N1 (XF (ξ y)) t0 = k0 - ((R : ℝ) + 1) := fun y => by rw [f0, Nat.cast_sub (by omega)]; push_cast; ring
  have f1 : ∀ y, col N1 (XF (ξ y)) t1 = k0 + ((R : ℝ) + 1) := fun y => by rw [f1]; push_cast; ring
  have t01 : t0 ≤ t1 := lt_of y0 ht0 ht1 (by rw [f0, f1]; linarith)
  have cols : ∀ y, t1 - t0 + 1 = n' + 2 ∧ ∀ t < t1 - t0 + 1, col N1 (XF (ξ y)) (t0 + t) = (fun t => 1 * bx a b (X y) t + (k0 : ℝ)) (0 + t) := fun y => by
    have binc : Inc1 (n' + 2) (bx a b (X y)) := bx_inc (by rw [ha, hb]; linarith) (cm y) (Xb y)
    refine enum_uniq (a := t0) (b := 0) (n1 := t1 - t0 + 1) (n2 := n' + 2) (f := col N1 (XF (ξ y))) (g := fun t => 1 * bx a b (X y) t + (k0 : ℝ)) (fun s t st ht => finc y _ _ (by omega) (by omega)) (fun s t st ht => by
      have := binc s t st ht
      show 1 * bx a b (X y) (0 + s) + (k0 : ℝ) < 1 * bx a b (X y) (0 + t) + k0
      rw [Nat.zero_add, Nat.zero_add]; linarith) (fun t ht => ?_) fun s hs => ?_
    · have lo : (k0 : ℝ) - ((R : ℝ) + 1) ≤ col N1 (XF (ξ y)) (t0 + t) := by
        rw [← f0 y]
        rcases Nat.eq_zero_or_pos t with rfl | c
        · exact le_rfl
        · exact (finc y _ _ (by omega) (by omega)).le
      have hi : col N1 (XF (ξ y)) (t0 + t) ≤ k0 + ((R : ℝ) + 1) := by
        rw [← f1 y]
        rcases (show t0 + t ≤ t1 by omega).eq_or_lt with c | c
        · rw [c]
        · exact (finc y _ _ c ht1).le
      obtain ⟨τ, -, e⟩ := nm.col_name y (show t0 + t < N1 + Fintype.card Λ + 100 + 1 by omega)
      rw [e] at lo hi ⊢
      simp only [Nat.zero_add]
      rcases τ with m | b'
      · have e1 : cv (ξ y) (.inl m) = (m : ℝ) := rfl
        rw [e1] at lo hi ⊢
        have l1 : k0 ≤ m + (R + 1) := by have : (k0 : ℝ) ≤ m + ((R : ℝ) + 1) := by linarith
                                         exact_mod_cast this
        have l2 : m ≤ k0 + (R + 1) := by exact_mod_cast hi
        by_cases c1 : m + (R + 1) = k0
        · refine ⟨0, by omega, ?_⟩
          show 1 * a + (k0 : ℝ) = m
          rw [← c1]; push_cast; rw [ha]; ring
        by_cases c2 : m = k0 + (R + 1)
        · refine ⟨n' + 1, by omega, ?_⟩
          rw [bx_last, c2, hb]; push_cast; ring
        obtain ⟨i, hi⟩ := int0 ((m : ℤ) - k0) (abs_le.2 ⟨by omega, by omega⟩)
        refine ⟨i.val + 1, by omega, ?_⟩
        rw [bx_mid]; have := hi y; push_cast at this; rw [this]; ring
      · have e1 : cv (ξ y) (.inr b') = ξ y b' := rfl
        rw [e1] at lo hi ⊢
        rcases far b' with ⟨a', rfl⟩ | k
        · obtain ⟨i, hi⟩ := cs (.inr a')
          refine ⟨i.val + 1, by omega, ?_⟩
          rw [bx_mid, hp]; have := hi y
          have e2 : X y i = x y a' := this.symm
          rw [e2]; ring
        · exfalso
          have l1 := (nm.bd y b').2
          have : (pl b' : ℝ) + (R + 2) ≤ k0 := by exact_mod_cast k
          linarith
    · simp only [Nat.zero_add]
      have key : ∃ t' < N1 + Fintype.card Λ + 100 + 1, col N1 (XF (ξ y)) t' = 1 * bx a b (X y) s + k0 ∧ a ≤ bx a b (X y) s ∧ bx a b (X y) s ≤ b := by
        have ab : (a : ℝ) ≤ b := by rw [ha, hb]; linarith
        rcases bx_cases hs with rfl | ⟨i, rfl⟩ | rfl
        · exact ⟨t0, ht0, by rw [f0]; show _ = 1 * a + (k0 : ℝ); rw [ha]; ring, le_rfl, ab⟩
        · rw [bx_mid]
          refine (?_ : ∃ t' < _, _).imp fun t' h => ⟨h.1, h.2, (Xb y i).1.le, (Xb y i).2.le⟩
          show ∃ t' < _, col N1 (XF (ξ y)) t' = 1 * w y (c i) + k0
          rcases hc : c i with j | a'
          · have j2 := Finset.mem_Icc.1 j.2
            obtain ⟨t', h1, h2⟩ := nm.col_of y (τ := .inl (k0 + j.1).toNat) (show _ ≤ _ by omega)
            refine ⟨t', h1, h2.trans ?_⟩
            show (((k0 + j.1).toNat : ℕ) : ℝ) = 1 * (j.1 : ℝ) + k0
            have : (((k0 + j.1).toNat : ℤ) : ℝ) = ((k0 + j.1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
            push_cast at this; rw [this]; ring
          · obtain ⟨t', h1, h2⟩ := nm.col_of y (τ := .inr (p a')) trivial
            refine ⟨t', h1, h2.trans ?_⟩
            show ξ y (p a') = 1 * x y a' + k0
            rw [hp]; ring
        · exact ⟨t1, ht1, by rw [f1, bx_last, hb]; ring, by rw [bx_last]; exact ab, by rw [bx_last]⟩
      obtain ⟨t', h1, h2, h3, h4⟩ := key
      have a1 := lt_of y ht0 h1 (by rw [f0, h2]; linarith [ha])
      have a2 := lt_of y h1 ht1 (by rw [f1, h2]; linarith [hb])
      exact ⟨t' - t0, by omega, by rw [Nat.add_sub_cancel' a1]; exact h2⟩
  have ncol := (cols y0).1
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = b0 - (R + 1) := ⟨_, rfl⟩
  have hδ : ∀ r : ℕ, (a : ℝ) + r + (b0 : ℝ) = ((r0 + r : ℕ) : ℝ) := fun r => by
    rw [hr0, Nat.cast_add, Nat.cast_sub (by omega), ha]; push_cast; ring
  have W1 := hW.tr one_pos (k0 : ℝ) (b0 : ℝ)
  beta_reduce at W1
  rw [show (fun r : ℕ => (a : ℝ) + (r : ℝ) + (b0 : ℝ)) = fun r : ℕ => ((r0 + r : ℕ) : ℝ) from funext hδ] at W1
  have t00 : 0 < t0 := by
    rcases Nat.eq_zero_or_pos t0 with e | e
    · exfalso
      have := f0 y0
      rw [e, nm.first y0] at this; linarith
    · exact e
  have KW : PT4.Fp.WCore N1 M1 pl ξ C := ⟨K.nm, K.sys, K.same, K.box, fun y i j τ τ' z z' u v o => K.sep y i j τ τ' z z' u v (by rcases o with ⟨-, o, -⟩ | ⟨o, -⟩ <;> omega) (by rcases o with ⟨-, -, o⟩ | ⟨o, -⟩ <;> omega), K.inj, K.rigid⟩
  have H : Host N1 M1 pl ξ C (n' + 2) (2 * R + 3) t0 r0 (fun y t => 1 * bx a b (X y) t + (k0 : ℝ)) (fun y k => Etr 1 (k0 : ℝ) (b0 : ℝ) (ghost R)) _ _ _ _ _ _ :=
    { K := KW, W := W1, t1 := t00, t2 := by
        have : t1 < N1 + Fintype.card Λ + 100 := by
          by_contra k
          obtain ⟨t2, h2, e2⟩ := ends (N1 + 100) le_rfl
          have : t2 ≤ t1 := by omega
          have l := lt_of y0 ht1 h2 (by rw [f1, e2]; push_cast; linarith)
          have e3 := e2 y0
          rw [show t2 = t1 by omega, f1] at e3
          push_cast at e3; linarith
        omega
      r1 := by omega, r2 := by omega
      ef := fun y t ht => by have := (cols y).2 t (by omega); simpa only [Nat.zero_add] using this
      top := fun y => by
        show 1 * bx a b (X y) (n' + 1) + (k0 : ℝ) ≤ _
        rw [bx_last, hb]; linarith
      free := fun y i t r ht hr => by
        have e := (cols y).2 t (by omega)
        simp only [Nat.zero_add] at e
        have b1 := (bx_inc (by rw [ha, hb]; linarith) (cm y) (Xb y) : Inc1 (n' + 2) (bx a b (X y)))
        have l1 : (a : ℝ) ≤ bx a b (X y) t := by
          rcases Nat.eq_zero_or_pos t with rfl | c
          · exact le_rfl
          · exact (b1 0 t c ht).le
        have l2 : bx a b (X y) t ≤ b := by
          have l3 : bx a b (X y) (n' + 1) = b := bx_last _ _ _
          refine le_trans ?_ l3.le
          rcases (show t ≤ n' + 1 by omega).eq_or_lt with rfl | c
          · exact le_rfl
          · exact (b1 t _ c (by omega)).le
        obtain ⟨τ, i1, e1⟩ := nm.col_name y (show t0 + t < N1 + Fintype.card Λ + 100 + 1 by omega)
        show 0 < (C y i).F (1 * bx a b (X y) t + (k0 : ℝ)) _
        rw [← e, e1]
        refine free y i τ _ ?_ ?_
        · show _ ≤ (R : ℝ) + 1
          rw [← e1, e, abs_le]; constructor <;> linarith [ha, hb]
        · show _ ≤ (R : ℝ) + 1
          rw [← hδ, ha, abs_le]
          have : (r : ℝ) ≤ 2 * R + 2 := by exact_mod_cast (by omega : r ≤ 2 * R + 2)
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          constructor <;> linarith }
  have P0 := (Host_pre H y0).tr one_pos (-(k0 : ℝ)) (-(b0 : ℝ))
  have t1 := H.t1; have t2 := H.t2; have r1 := H.r1; have r2 := H.r2
  have mbig : M1 < mm M1 := by simp only [mm]; omega
  refine ⟨okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) fun _ : Unit => Etr 1 (k0 : ℝ) (b0 : ℝ) (ghost R)), ?_⟩
  -- the columns and rows of the window
  have fw : ∀ y t, t < n' + 2 → 1 * col N1 (XF (ξ y)) (t0 + t) + -(k0 : ℝ) = bx a b (X y) t := fun y t ht => by
    rw [H.ef y t ht]; ring
  have gw : ∀ r : ℕ, ((r0 + r : ℕ) : ℝ) + -(b0 : ℝ) = a + r := fun r => by rw [← hδ]; ring
  have aq : (a : ℝ) < -(2 * q + 3) := by rw [ha]; linarith
  have bq : (2 * q + 3 : ℝ) < b := by rw [hb]; linarith
  have inc := fun y => (P0.grid y).hf
  have incg := (P0.grid y0).hg
  have bb0 : ∀ y, 1 * col N1 (XF (ξ y)) t0 + -(k0 : ℝ) = a := fun y => fw y 0 (by omega)
  have bl : ∀ y, 1 * col N1 (XF (ξ y)) (t0 + (n' + 2 - 1)) + -(k0 : ℝ) = b := fun y => (fw y (n' + 1) (by omega)).trans (bx_last _ _ _)
  have g0 : (r0 : ℝ) + -(b0 : ℝ) = a := by have := gw 0; push_cast at this; simpa using this
  have gl : ((r0 + (2 * R + 3 - 1) : ℕ) : ℝ) + -(b0 : ℝ) = b := by rw [gw, ha, hb, show 2 * R + 3 - 1 = 2 * R + 2 by omega]; push_cast; ring
  have winc : ∀ y t, t < N1 + Fintype.card Λ + 100 + 1 → |1 * col N1 (XF (ξ y)) t + -(k0 : ℝ)| ≤ 2 * q + 3 → ∃ i, i < n' + 2 ∧ t = t0 + i := fun y t ht h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact in_win (inc y) (nb := n' + 2) (by omega) (by omega) ht ((bb0 y).trans_le (by linarith)) (le_trans (by linarith) (bl y).ge)
  have winr : ∀ r, r < mm M1 → |(r : ℝ) + -(b0 : ℝ)| ≤ 2 * q + 3 → ∃ i, i < 2 * R + 3 ∧ r = r0 + i := fun r hr h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact in_win incg (nb := 2 * R + 3) (by omega) (by omega) hr (g0.trans_le (by linarith)) (le_trans (by linarith) gl.ge)
  refine { grid := P0.grid, same := P0.same, good := P0.good, dist := P0.dist, rig := P0.rig, ne := P0.ne, av := fun y t r o => ?_, caps := fun y k t r ht hr h1 h2 => ?_, int := fun j hj => ?_, mov := fun i => ?_,
           row := fun j hj => ?_, onlyc := fun y t ht h => ?_, onlyr := fun r hr h => ?_, bdc := fun y => ?_, bdr := ?_ }
  · -- no valid cell near (0,0)
    by_contra k
    push Not at k
    obtain ⟨k1, k2⟩ := k
    obtain ⟨i, hi, ei⟩ := winc y _ (ZMod.val_lt t) (k1.trans (by linarith))
    obtain ⟨j, hj, ej⟩ := winr _ (ZMod.val_lt r) (k2.trans (by linarith))
    have o' := (okc_same (H.sameJ y0 y) t r).1 o (.inl (.inr ()))
    have o' : 0 ≤ (Etr 1 (k0 : ℝ) (b0 : ℝ) (ghost R)).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) := o'
    have e1 : col N1 (XF (ξ y)) t.val = 1 * (1 * col N1 (XF (ξ y)) t.val + -(k0 : ℝ)) + k0 := by ring
    have e2 : (r.val : ℝ) = ((r.val : ℝ) + -(b0 : ℝ)) + (b0 : ℝ) := by ring
    rw [e1, e2, Etr_F (k0 : ℝ) (b0 : ℝ) one_pos, ghost_F] at o'
    have v1 := pow_le_pow_left₀ (abs_nonneg _) k1 2
    have v2 := pow_le_pow_left₀ (abs_nonneg _) k2 2
    rw [sq_abs] at v1 v2
    have : 2 * (q : ℝ) ^ 2 < (R : ℝ) ^ 2 := by nlinarith
    linarith
  · obtain ⟨i, hi, rfl⟩ := winc y t ht h1
    obtain ⟨j, hj, rfl⟩ := winr r hr h2
    have := H.freeE y k i j hi hj
    rw [← H.ef y i hi] at this
    show 0 < (Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) _).F _ _
    rw [Etr_F _ _ one_pos]; exact this
  · have hj' : |j| ≤ (R : ℤ) := by omega
    obtain ⟨i, hi⟩ := int0 j hj'
    exact ⟨t0 + (i.val + 1), by omega, fun y => (fw y _ (by omega)).trans ((bx_mid _ _ _ i).trans (hi y))⟩
  · obtain ⟨i, hi⟩ := cs (.inr i)
    exact ⟨t0 + (i.val + 1), by omega, fun y => (fw y _ (by omega)).trans ((bx_mid _ _ _ i).trans (hi y).symm)⟩
  · have hj' := abs_le.1 hj
    refine ⟨r0 + (j + (R + 1)).toNat, by omega, (gw _).trans ?_⟩
    have : (((j + (R + 1)).toNat : ℤ) : ℝ) = ((j + (R + 1) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this
    rw [this, ha]; ring
  · obtain ⟨i, hi, rfl⟩ := winc y t ht h
    rcases bx_cases hi with rfl | ⟨i, rfl⟩ | rfl
    · have := bb0 y
      rw [Nat.add_zero, this, abs_le] at h; linarith [h.1]
    · have v : ∀ y', 1 * col N1 (XF (ξ y')) (t0 + (i.val + 1)) + -(k0 : ℝ) = w y' (c i) := fun y' => (fw y' _ hi).trans (bx_mid _ _ _ i)
      rcases hc : c i with j | j
      · exact .inl ⟨j.1, fun y' => (v y').trans (by rw [hc]; rfl)⟩
      · exact .inr ⟨j, fun y' => (v y').trans (by rw [hc]; rfl)⟩
    · have := (fw y (n' + 1) (by omega)).trans (bx_last _ _ _)
      rw [this, abs_le] at h; linarith [h.2]
  · obtain ⟨i, hi, rfl⟩ := winr r hr h
    exact ⟨(i : ℤ) - (R + 1), (gw i).trans (by rw [ha]; push_cast; ring)⟩
  · constructor
    · exact lt_trans (lt_of_lt_of_eq (inc y 0 t0 t1 (by omega)) (bb0 y)) aq
    · exact lt_trans bq (lt_of_eq_of_lt (bl y).symm (inc y _ _ (by omega) (by omega)))
  · constructor
    · exact lt_trans (lt_of_lt_of_eq (incg 0 r0 r1 (by omega)) g0) aq
    · exact lt_trans bq (lt_of_eq_of_lt gl.symm (incg _ _ (by omega) (by omega)))

section
open PaperM PT4.Gf PT4.Cls
open PT4.Topo (Alg EP fv_P ext_P Dat_P)

/-- THE INPUT: regular functions x_a on a basic set S with constant integer parts m_a, 12 | m_a, are the functions of a base host -/
theorem inputP {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) {α : Type} [Fintype α] (x : Basic E0 H0 → α → ℝ) (hr : ∀ a, Reg E0 H0 fun y => x y a) (z : α → ℤ) (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1)
    (hd : ∀ a, 12 ∣ z a) (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (hinj : ∀ y a a', x y a = x y a' → a = a') (H : ℕ) (hH : ∀ a, |z a| + 1 < H) (H0' : 0 < H) :
    ∃ (I K R : Type) (_ : Fintype I) (_ : Fintype K) (_ : Fintype R) (E : ES I K R) (v : Basic E0 H0 → I → ℝ) (vm : α → I), HostInput E v vm z H ∧ (∀ y a, (z a : ℝ) + v y (vm a) = x y a) ∧ (∀ i, Reg E0 H0 fun y => v y i) ∧
      ∀ y (L : Subfield ℝ), (∀ i, v y i ∈ L) → ∀ i, y.1 i ∈ L := by
  classical
  let f : α → Basic E0 H0 → ℝ := fun a y => x y a - (z a : ℝ)
  have hf : ∀ a, Reg E0 H0 (f a) := fun a => (hr a).sub (by have := Reg.const (E := E0) (H := H0) ((z a : ℤ) : ℚ); simpa only [Rat.cast_intCast] using this)
  obtain ⟨E', H', Γ, hΓ⟩ := PT4.Fp.graph f hf
  have hv : ∀ y a, (Γ y).1 (.inr a) = f a y := fun y a => by rw [hΓ]; rfl
  have f01 : ∀ y a, 0 < f a y ∧ f a y < 1 := fun y a => ⟨sub_pos.2 (hz y a).1, by have := (hz y a).2; show x y a - z a < 1; linarith⟩
  obtain ⟨A, ok, Φ, Pp, ee, -, -, -, c, fp, -, -, hc, hF1⟩ := basic_sys E' H' (Finset.univ.image Sum.inr) (fun i hi Y hY => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨y, hy⟩ := Γ.surjective ⟨Y, hY⟩
    have e1 : Y (.inr j) = f j y := by rw [← hv, hy]
    rw [e1]; exact f01 y j)
  have qv : ∀ y j, (Φ (Γ y)).1 (c (.inr j)) = f j y := fun y j => by
    rw [← hc (Φ (Γ y)) (.inr j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Φ.symm_apply_apply, hv]
  have nm : ∀ j, Reg E0 H0 fun y => (Φ (Γ y)).1 j := fun j => by
    have hA := PT4.Fm.alg_fp E0 H0
    have co : ∀ i, Reg E0 H0 fun y => (Γ y).1 i := by
      rintro (i | j)
      · simp only [hΓ, Sum.elim_inl]; exact Reg.coord i
      · simp only [hΓ, Sum.elim_inr]; exact hf j
    have e1 : (fun y => (Φ (Γ y)).1 j) = fun y => MvPolynomial.aeval (Γ y).1 (Pp j) / Nr (Finset.univ.image Sum.inr) (Γ y).1 ^ ee j := funext fun y => fp (Γ y) j
    have e2 : Reg E0 H0 fun y => Nr (Finset.univ.image Sum.inr) (Γ y).1 := by
      unfold Nr; exact hA.add hA.one (hA.sum _ fun i _ => hA.pow (co i) 2)
    rw [e1]
    exact hA.div (hA.poly co (Pp j)) (hA.pow e2 _) fun y => (pow_pos (Nr_pos _ (Γ y).1) _).ne'
  have ex : ∀ y a, (z a : ℝ) + ext A (Φ (Γ y)).1 (.inl (c (.inr a))) = x y a := fun y a => by
    show (z a : ℝ) + (Φ (Γ y)).1 (c (.inr a)) = _
    rw [qv]; show _ + (_ - _) = _; ring
  refine ⟨In A, Kn A, Fin A.sq.length, inferInstance, inferInstance, inferInstance, big A, fun y => ext A (Φ (Γ y)).1, fun a => .inl (c (.inr a)),
    { ok := big_ok ok, sl := fun y => (ext_sl ok (Φ (Γ y)).2).1, nr := fun y => (ext_sl ok (Φ (Γ y)).2).2, inj := fun y y' e => ?_, all := fun v hv => ?_, hH := H0', dvd := hd, bd := hH, ne := fun y a b e => ?_, ord := fun y y' a b e => ?_ }, ex, fun i => ?_, fun y L hL i => ?_⟩
  · apply Γ.injective; apply Φ.injective; apply Subtype.ext; funext i
    exact congrFun e (.inl i)
  · obtain ⟨u, hu, rfl⟩ := sl_ext hv
    obtain ⟨w, hw⟩ := Φ.surjective ⟨u, hu⟩
    obtain ⟨y, rfl⟩ := Γ.surjective w
    exact ⟨y, by rw [hw]⟩
  · rw [ex, ex] at e; exact hinj y a b e
  · rw [ex, ex] at e ⊢
    by_contra k
    exact absurd (hord y' y b a (not_lt.1 k)) (not_le.2 e)
  · exact ext_P (PT4.Fm.alg_fp E0 H0) nm i
  · have k1 : ∀ j, (Φ (Γ y)).1 j ∈ L := fun j => hL (.inl j)
    have k2 := (hF1 L (Γ y)).2 k1 (.inl i)
    rw [hΓ] at k2; exact k2

/-- the columns and the caps of the arithmetic are regular -/
theorem regP {s : Type} {E0 H0 : Finset (MvPolynomial s ℚ)} {I K R Wn : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {v : Basic E0 H0 → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ} (h : HostInput E v vm mw H) (rv : ∀ i, Reg E0 H0 fun y => v y i) (N : ℕ) :
    (∀ a, Reg E0 H0 fun y => colP E v vm mw H N y a) ∧ ∀ i j, Reg E0 H0 fun y => (capP E v vm mw H N y i).vec j := by
  have hA := PT4.Fm.alg_fp E0 H0
  have hfr := fv_P hA E rv
  have rX : ∀ a, Reg E0 H0 fun y => colP E v vm mw H N y a := by
    rintro (a | a)
    · exact hA.add (hA.nat _) (hfr _)
    · exact hA.add (hA.nat _) (rv _)
  have rc : ∀ τ, Reg E0 H0 fun y => cv (colP E v vm mw H N y) τ := by
    rintro (m | a)
    · exact hA.nat m
    · exact rX a
  refine ⟨rX, fun i j => ?_⟩
  rcases i with i | k
  · exact EP.vec hA (Dat_P hA (dw_ok (Wn := Wn) h.ok h.hH N) (fun y => fv_fr E (h.sl y).bd) hfr i) j
  · have cc := fun y => (dw_add h N).ch y k
    exact EP.vec hA (PT4.Topo.chord_P hA _ (rc _) (rc _) (rc _) (fun y => (cc y).a) fun y => (cc y).b.trans (cc y).c) j

end

end PT4.Fdm.Big
