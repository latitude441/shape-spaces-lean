/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs
public import Library.Classes.Code
public import Library.Classes.Exist
public import Library.Classes.Model
public import Library.Classes.Sys
public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetGeneric.Shift
public import Library.FacetLists.Reg
public import Library.MarkedFacetSteps.LockAddCore
public import Library.MarkedFacetSteps.LockLayout
public import Library.NumberFields.Defs
public import Library.PerClass.Core
public import Library.Universal.Caps
public import Library.Universal.Lay
public import Library.Universal.Plan
public import Library.LargeHosts.Input
public import Library.FacetFamilyDim.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`baseP`. The numbers of the window columns are regular functions x_a on the basic set S. `inputP` writes S and the x_a as the solutions of an elementary system. The layout has home columns for the names, columns for the equations, and the window columns k₀ + x_a, with the caps of the arithmetic. The numbers k₀, b₀, the columns and these caps do not contain N₁ or M₁ (`col_const`). `host_coreT` gives the rigidity for N₁ = 2(k₀ + H₁) + 10 + N and M₁ = b₀ + H₁ + 2 + T for all N, T ≥ 0, and these are all pairs N₁, M₁ ≥ L. `mov_of_core` gives the lattice, the lock and the known vectors with the window columns.
The signs of the caps of the arithmetic: a chord cap (`chord_edge`) and a square cap (`sqc_edge`) with all columns ≥ 10 and centre row ≥ 10 are positive for x < 10 and for z ≤ 1; this is a direct estimate of the quadratic polynomial. All caps of the arithmetic are of these two sorts (`cap_edge`). They are positive at the rows z ≥ b₀ - H by the choice of b₀ (`cap_low`).

Notes on the statements. No cited theorem. The half width H₁ = (2q + 3)² + 2q + 10 + W₀ is larger than the half width W₀ of the window of the star, so only k₀, b₀ and L become larger. The conclusion says for W₀: k₀ > W₀ + 10, b₀ > W₀, k₀ + W₀ + 10 ≤ L, b₀ + W₀ + 2 ≤ L, and the places of the columns are ≤ L - 10.

=== STATEMENTS
* baseP : the base host for regular window columns, with one list for all sizes N₁, M₁ ≥ L; its columns, its centre and its caps of the arithmetic do not depend on N₁ and M₁.
* the lemmas on signs : the caps of the arithmetic are positive for x < 10, for z ≤ 1 and for z ≥ b₀ - W₀.
-/

/-! # Hosts of every large size: the list of the base host -/

open PT4.Red hiding val aff
open Module Matrix PT4.Arith PT4.Per PT4.Ari
open PT4.Cls (VV EE gvec Grid Inc1)
open PT4.Dim (Base F5)
open PT4.Fb (Etr th)
open PT4.Fp (Reg)
open PT4.Fm (IsRat)

namespace PT4.Fdm.Big
open PT4.Dm PT4.Dm.W PaperM PT4.Gf PT4.Cls

section
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}

/-- the list of the base host with the rows up to b₀ - H only -/
theorem core0 (h : HostInput E x vm mw H) (N : ℕ) : PT4.Per.Core (Np I K R H N) (Dw Wn E H N).M1 (plw (Dw Wn E H N) (pw I K R mw H)) (colP E x vm mw H N) (capP E x vm mw H N) :=
  add_core (dw_ok (Wn := Wn) h.ok h.hH N) (fun p hp => by obtain ⟨j, rfl⟩ := mem_pl E 0 hp; exact (pl_od E 0 j).1) (fun y => dw_val h.ok (h.sl y) (h.nr y) N)
    (fun y y' e => h.inj (funext fun i => by have := e (hp i) (pl_mem E 0 (.inl (i, false))); simpa only [fv_h] using this))
    (fun A P => by
      obtain ⟨v, h1, h2⟩ := dw_solve h.ok h.hH N P
      obtain ⟨y, rfl⟩ := h.all v h1
      exact ⟨y, h2⟩) (dw_add h N)

theorem M_eq (E : ES I K R) (H N : ℕ) : (Dw Wn E H N).M1 + H = bz I K R Wn H := rfl

/-- the caps of the arithmetic are positive at all rows z ≥ b₀ - H, for all columns -/
theorem cap_low (h : HostInput E x vm mw H) (y : Y) (i) (u z : ℝ) (hz : (bz I K R Wn H : ℝ) - H ≤ z) : 0 < (capP E x vm mw H 0 y i).F u z := by
  refine ((core0 h 0).sys y).I1 i u z (Or.inr ?_)
  have : ((Dw Wn E H 0).M1 : ℝ) + H = bz I K R Wn H := by rw [← M_eq E H 0]; push_cast; ring
  linarith

/-- the places of the columns: those of the window are k₀ + m_a, all others are left of k₀ - 24 H + 45 -/
theorem place_bd (h : HostInput E x vm mw H) (b : Nw (Dw Wn E H 0) Wn) : (∃ a, b = .inr a) ∨ plw (Dw Wn E H 0) (pw I K R mw H) b + 24 * H ≤ kz I K R H + 45 := by
  rcases b with ⟨p, hp⟩ | a
  · right
    obtain ⟨j, rfl⟩ := mem_pl E 0 hp
    show PT4.Gf.pl j + 24 * H ≤ _
    unfold kz
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · have := hp_lt' i
      cases b <;> simp only [PT4.Gf.pl] <;> omega
    · have := sl_lt (I := I) t s
      simp only [PT4.Gf.pl]; omega
  · exact Or.inl ⟨a, rfl⟩

/-- a chord cap with all columns ≥ 10 and centre row ≥ 10 is positive for x < 10 and for z ≤ 1 -/
theorem chord_edge {x1 x2 x3 x4 T : ℝ} (c : Ch x1 x2 x3 x4) (h1 : 10 ≤ x1) (hT : 10 ≤ T) {u z : ℝ} (h : u < 10 ∨ z ≤ 1) : 0 < (PT4.Cls.chord x1 x2 x3 T).F u z := by
  rcases h with h | h
  · rw [PT4.Cls.chord_F]
    have : 0 < (u - x1) * (u - x2) / ((x3 - x1) * (x2 - x3)) := div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith [c.a, c.b, c.c])) c.D
    nlinarith [sq_nonneg (z - T)]
  · exact ch_far c (by nlinarith)

/-- the same for a square cap -/
theorem sqc_edge {e a ww T : ℝ} (he : 29 ≤ e) (k : 1.2391 < PT4.Gf.kq a ww ∧ PT4.Gf.kq a ww < 1.2439) (w : |ww - 5 / 12| < 14 / 1000) (hT : 10 ≤ T) {u z : ℝ} (h : u < 10 ∨ z ≤ 1) : 0 < (PT4.Gf.sqc e a ww T).F u z := by
  rw [PT4.Gf.sqc_F]
  obtain ⟨k1, k2⟩ := k
  obtain ⟨w1, w2⟩ := abs_lt.1 w
  generalize PT4.Gf.kq a ww = k at *
  rcases h with hz | hz
  · have a1 : 19 * 33 ≤ (e - u) * (e - u + (14 + ww)) := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sq_nonneg (z - T))]
  · have a1 : 81 ≤ (z - T) ^ 2 := by nlinarith
    have a2 : 56 * k ≤ k * ((z - T) ^ 2 - 25) := by nlinarith
    nlinarith [sq_nonneg (u - e - (14 + ww) / 2)]

/-- the caps of the arithmetic are positive for x < 10 and for z ≤ 1 -/
theorem cap_edge (h : HostInput E x vm mw H) (y : Y) (i) (u z : ℝ) (hz : u < 10 ∨ z ≤ 1) : 0 < (capP E x vm mw H 0 y i).F u z := by
  have O := dw_ok (Wn := Wn) h.ok h.hH 0
  have V := dw_val (Wn := Wn) (H := H) h.ok (h.sl y) (h.nr y) 0
  have T10 : ∀ κ, (10 : ℝ) ≤ ((Dw Wn E H 0).T κ : ℝ) := fun κ => by
    have : (10 : ℤ) ≤ (Dw Wn E H 0).T κ := by unfold Dat.T; omega
    exact_mod_cast this
  rcases i with (q | r) | j
  · refine chord_edge (Dat.ch O V q) ?_ (T10 _) hz
    have e : (20 : ℤ) ≤ PT4.Gf.o1 E q := by
      have a : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
      rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
      · have := a i
        cases s <;> simp only [PT4.Gf.o1] <;> omega
      · have := a (E.nt t s)
        simp only [PT4.Gf.o1]; omega
      · simp only [PT4.Gf.o1, PT4.Gf.sl, PT4.Gf.bk]; omega
    have m := (vl_mono V.f).monotone e
    have k : vl (fv E (x y)) 20 = 10 := by
      have := vl_even (fr := fv E (x y)) 10
      norm_num at this; exact this
    rw [k] at m; exact m
  · have b1 : (29 : ℝ) ≤ (((PT4.Gf.bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 : ℤ) : ℝ) := by
      have : (29 : ℤ) ≤ (PT4.Gf.bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 := by unfold PT4.Gf.bk; omega
      exact_mod_cast this
    exact sqc_edge b1 (Dat.Val.kb V r) (V.w r) (T10 (.inr r)) hz
  · have C := (dw_add h 0).ch y j
    refine chord_edge C ?_ (by push_cast; have : (0 : ℝ) ≤ (row' I K R j : ℝ) := Nat.cast_nonneg _; linarith) hz
    show (10 : ℝ) ≤ ((hp (vm j.1) : ℕ) : ℝ) + fv E (x y) ((hp (vm j.1) : ℕ) : ℤ)
    rw [fv_h]
    have a : (15 : ℝ) ≤ hp (vm j.1) := by exact_mod_cast (by unfold hp; omega : 15 ≤ hp (vm j.1))
    have := ((h.sl y).bd (vm j.1)).1
    linarith
end

/-- THE BASE HOST FOR REGULAR WINDOW COLUMNS, one list for all N₁, M₁ ≥ L.
HAND PROOF. The numbers of the window columns are regular functions x_a on the basic set. `inputP` writes the basic set and these functions as the solutions of a system Σ. The printed layout gives home columns, columns of the equations and the window columns k₀ + x_a with the caps of the arithmetic; k₀, b₀, the columns and these caps do not contain N₁ or M₁ (`col_const`). `host_coreT` gives the rigidity for N₁ = 2(k₀ + H₁) + 10 + N, M₁ = b₀ + H₁ + 2 + T, all N, T ≥ 0, and these are all pairs N₁, M₁ ≥ L. `mov_of_core` gives the lattice, the lock and the known vectors with the window columns.
FIDELITY. The half width H₁ of the layout is (2q + 3)² + 2q + 10 + W₀, larger than the half width W₀ of the window of the star; only k₀, b₀ and L become larger. The conclusion says for W₀: k₀ > W₀ + 10, b₀ > W₀, k₀ + W₀ + 10 ≤ L, b₀ + W₀ + 2 ≤ L, the places of the columns are ≤ L - 10, and the caps of the arithmetic are positive for x < 10, for z ≤ 1 and for z ≥ b₀ - W₀. -/
theorem baseP {s : Type} [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)) (hne : (Basic E0 H0).Nonempty) {α : Type} [Fintype α] [Nonempty α] (x : Basic E0 H0 → α → ℝ) (hr : ∀ a, Reg E0 H0 fun y => x y a) (z : α → ℤ) (hz : ∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1)
    (hd : ∀ a, 12 ∣ z a) (hord : ∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') (hinj : ∀ y a a', x y a = x y a' → a = a') (q : ℕ) (hq : ∀ y a, |x y a| < 2 * q + 3) (W0 : ℕ) :
    ∃ (Λ ι : Type) (_ : Fintype Λ) (_ : Finite ι) (pl : Λ → ℕ) (ξ : Basic E0 H0 → Λ → ℝ) (C : Basic E0 H0 → ι → Ell) (k0 b0 L : ℕ),
      (W0 + 10 < k0 ∧ W0 < b0 ∧ k0 + W0 + 10 ≤ L ∧ b0 + W0 + 2 ≤ L ∧ ∀ a, pl a + 10 ≤ L) ∧ Nonempty Λ ∧ (∀ y i (u z : ℝ), (u < 10 ∨ z ≤ 1) → 0 < (C y i).F u z) ∧ (∀ y i u (z : ℝ), (b0 : ℝ) - W0 ≤ z → 0 < (C y i).F u z) ∧ (∀ a, Reg E0 H0 fun y => ξ y a) ∧ (∀ i j, Reg E0 H0 fun y => (C y i).vec j) ∧
      (∀ y (L : Subfield ℝ), (∀ a, ξ y a ∈ L) → ∀ i, y.1 i ∈ L) ∧
      ∀ N1 M1, L ≤ N1 → L ≤ M1 → PT4.Per.Core N1 M1 pl ξ C ∧
        ∃ ok, MovFam (N1 + Fintype.card Λ + 100 + 1) (mm M1) (fun y t => 1 * col N1 (XF (ξ y)) t + -(k0 : ℝ)) (fun r => (r : ℝ) + -(b0 : ℝ)) (fun y k => Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) k)) ok x q := by
  classical
  obtain ⟨y0, hy0⟩ := hne
  have zb : ∀ a, |z a| ≤ 2 * q + 4 := fun a => by
    have h1 := hz ⟨y0, hy0⟩ a; have h2 := abs_lt.1 (hq ⟨y0, hy0⟩ a)
    have a1 : -((2 * q + 4 : ℤ) : ℝ) < (z a : ℝ) := by push_cast; linarith
    have a2 : (z a : ℝ) < ((2 * q + 3 : ℤ) : ℝ) := by push_cast; linarith
    have a1 : -(2 * q + 4 : ℤ) < z a := by exact_mod_cast a1
    have a2 : z a < (2 * q + 3 : ℤ) := by exact_mod_cast a2
    rw [abs_le]; omega
  obtain ⟨H, hH⟩ : ∃ H, H = (2 * q + 3) ^ 2 + 2 * q + 10 + W0 := ⟨_, rfl⟩
  obtain ⟨I, K, R, _, _, _, E, v, vm, h, hx, rv, fld⟩ := inputP E0 H0 x hr z hz hd hord hinj H (fun a => by have := zb a; rw [hH]; push_cast; nlinarith) (by omega)
  obtain ⟨rX, rC⟩ := regP h rv 0
  have B := pw_bd h
  have k24 : 24 * H + 3 ≤ kz I K R H := by unfold kz; omega
  have bH : 20 + H ≤ bz I K R α H := by unfold bz; omega
  refine ⟨_, _, inferInstance, inferInstance, plw (Dw α E H 0) (pw I K R z H), colP E v vm z H 0, capP E v vm z H 0, kz I K R H, bz I K R α H, max (2 * (kz I K R H + H) + 10) (bz I K R α H + H + 2),
    ⟨by omega, by omega, le_trans (by omega) (le_max_left _ _), le_trans (by omega) (le_max_right _ _), fun b => le_trans ?_ (le_max_left _ _)⟩, ‹Nonempty α›.map .inr, fun y i u z' hz' => cap_edge h y i u z' hz', fun y i u z' hz' => cap_low h y i u z' (by
      have : (W0 : ℝ) ≤ H := by exact_mod_cast (by omega : W0 ≤ H)
      linarith), rX, rC, fun y L hL => fld y L fun i => ?_, fun N1 M1 h1 h2 => ?_⟩
  · rcases place_bd h b with ⟨a, rfl⟩ | k
    · have := B a
      show pw I K R z H a + 10 ≤ _; omega
    · omega
  · have := hL (.inl ⟨hp i, pl_mem E 0 (.inl (i, false))⟩)
    have e : colP E v vm z H 0 y (.inl ⟨hp i, pl_mem E 0 (.inl (i, false))⟩) = (hp i : ℝ) + v y i := by
      show ((hp i : ℕ) : ℝ) + fv E (v y) ((hp i : ℕ) : ℤ) = _; rw [fv_h]
    rw [e] at this
    have k := sub_mem this (natCast_mem L (hp i))
    rwa [add_sub_cancel_left] at k
  · obtain ⟨N, rfl⟩ := np_all (I := I) (K := K) (R := R) (le_trans (le_max_left _ _) h1)
    obtain ⟨T, rfl⟩ := mp_all (I := I) (K := K) (R := R) (Wn := α) (le_trans (le_max_right _ _) h2)
    have Kc : PT4.Per.Core (Np I K R H N) (Mp I K R α H + T) (plw (Dw α E H 0) (pw I K R z H)) (colP E v vm z H 0) (capP E v vm z H 0) := host_coreT h N T
    have eN : Np I K R H N = 2 * (kz I K R H + H) + 10 + N := rfl
    have eM : Mp I K R α H = bz I K R α H + H + 2 := rfl
    have R0 : (2 * q + 3) ^ 2 + 2 ≤ H := by omega
    refine ⟨Kc, mov_of_core Kc ⟨y0, hy0⟩ _ _ q x z hz hord hq (fun a => .inr a) (fun y a => ?_) (fun b => ?_) (by omega) (by omega) (by omega) (by omega) fun y i τ r _ hr' => cap_low h y i _ _ ?_⟩
    · show (pw I K R z H a : ℝ) + v y (vm a) = _
      have : ((pw I K R z H a : ℤ) : ℝ) = ((kz I K R H + z a : ℤ) : ℝ) := by rw [(B a).1]
      push_cast at this; rw [this, add_assoc, hx]
    · rcases place_bd h b with ⟨a, rfl⟩ | k
      · exact Or.inl ⟨a, rfl⟩
      · right; omega
    · have := (abs_le.1 hr').1
      have : (((2 * q + 3) ^ 2 : ℕ) : ℝ) + 1 ≤ H := by exact_mod_cast (by omega : (2 * q + 3) ^ 2 + 1 ≤ H)
      linarith

end PT4.Fdm.Big
