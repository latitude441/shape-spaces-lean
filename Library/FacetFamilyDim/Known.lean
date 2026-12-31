/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.HostRank
public import Library.FacetEveryDimension.Lock
public import Library.FacetEveryDimension.Known

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE MEMBER IN THE HOST, end: (C1), (C2), the order of recovery, no two vectors proportional, `HPoly` of the whole list.

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* det, np, kn, hpoly : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. One member in its host, regular window: each vector of the whole list is known, up to a factor, from the forms >= 0 on the list that are 0 at it (`Mb.det`); no two vectors are proportional (`Mb.np`); there is an order of recovery (`Mb.kn`); the whole list has the property `HPoly` (`Mb.hpoly`).
* rimX : The points of the rim cells
* pin_known : a pin and the vectors that determine it
* detL : a set of points that determines the vector a of L, with the two tables that are used later
-/

/-! # Facet family dim: known

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.K (GoodK)

open PT4.Dim.Lay (slp lnk slp_sum cellF cellF_apply circ sq circ_ind link_known)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG sv_pt pg_pt Grid)

open PT4.Arith (pt side Ell)

open PT4.Fb (Emb)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C} {G : C → FF r} {n m a0 c0 : ℕ} {κ : Type} {f g : ℕ → ℝ} {E : κ → Ell} {ok : ZMod n → ZMod m → Prop}

/-- a member with the strict conditions, in a base that contains its window -/
structure Mb (d : Pd r J) (A : Dat r J nb) (W Δ B : ℕ) (q : J → C) (G : C → FF r) (n m a0 c0 : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) : Prop where
  P : Par d A W Δ B
  Pn : Pins d q
  hD : Hts Δ (dg d q G)
  bd : ∀ c, Bd W (G c)
  pin : ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (G (q j))) (G c)
  H : BH d A (dg d q G) n m a0 c0 f g E ok

/-- the whole list -/
noncomputable def XX (d : Pd r J) (A : Dat r J nb) (q : J → C) (G : C → FF r) (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) : Ix n m κ r (Kp r J ⊕ C) → FF r :=
  (gbase n m f g E ok).vec (wL d A (dg d q G) G)

namespace Mb

variable (h : Mb d A W Δ B q G n m a0 c0 f g E ok)

include h

theorem nn : NeZero n ∧ NeZero m := by have := h.H.good.hn; have := h.H.good.hm; exact ⟨⟨by omega⟩, ⟨by omega⟩⟩

/-! ## cells -/
/-- the points of the rim cells -/
theorem rimX (j : J) (i : Fin (r + 2)) (k : Fin 6) (S : Finset (Fin r)) (hs : ∑ l, slp r i l * ind S l = dk k) (ZZ : Set (Set (Ix n m κ r (Kp r J ⊕ C)))) :
    KnS (gbase n m f g E ok) (wL d A (dg d q G) G) ZZ (.inr (pnt (rx d A (dg d q G) j i k, rx d A (dg d q G) j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (ind S))) ∧
      ∀ i', 0 ≤ pnt (rx d A (dg d q G) j i k, rx d A (dg d q G) j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (ind S) (XX d A q G n m f g E ok i') := by
  obtain ⟨t, c, e, v⟩ := rim_at (G := G) h.P h.hD h.Pn.s01 h.H j i k
  have v := v S fun a => (L_rim h.P h.hD h.Pn.sep h.Pn.s01 h.bd j i k (ind_box S) hs a).1
  rw [← TL_ind, ← e]
  exact ⟨.cell t c S v, v⟩

theorem lnkX (l : Fin r × Bool) (i : Fin 4) (R : ℕ) (S : Finset (Fin r)) (hR : R = 2 ∧ l.1 ∉ S ∨ R = 1 ∧ l.1 ∈ S) (ZZ : Set (Set (Ix n m κ r (Kp r J ⊕ C)))) :
    ∃ t c, (gbase n m f g E ok).A t c = cellF (sq (A.M l) 0 R i).1 (sq (A.M l) 0 R i).2 ∧ (gbase n m f g E ok).valid (wL d A (dg d q G) G) t c S ∧
      KnS (gbase n m f g E ok) (wL d A (dg d q G) G) ZZ (.inr (pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) (ind S))) ∧
      ∀ i', 0 ≤ pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) (ind S) (XX d A q G n m f g E ok i') := by
  obtain ⟨t, c, e, v⟩ := lnk_at (G := G) h.P h.hD h.Pn.s01 h.H l i (R := R) (by omega)
  have v := v S fun a => (L_lnk h.P h.hD h.Pn.s01 h.bd l i (ind_box S) (by
    rcases hR with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by rw [a]; norm_num, ind_not b⟩
    · exact Or.inr ⟨by rw [a]; norm_num, ind_mem b⟩) a).1
  refine ⟨t, c, e, v, ?_⟩
  rw [← TL_ind, ← e]
  exact ⟨.cell t c S v, v⟩

/-- (C1) -/
theorem c1 : (gbase n m f g E ok).C1 (wL d A (dg d q G) G) := by
  intro t c o S a
  by_contra k
  have e : PT4.Dim.TL ((gbase n m f g E ok).A t c) S = pnt (f t.val, f t.val ^ 2) (g c.val, g c.val ^ 2) (ind S) := by
    rw [← TL_ind, ← A_cell]; rfl
  rw [e] at k
  obtain ⟨p1, p2⟩ := place (τ := ind S) h.P h.hD h.Pn.s01 h.bd (p := (f t.val, f t.val ^ 2)) (q := (g c.val, g c.val ^ 2)) le_rfl le_rfl (ind_box S) a (not_lt.1 k)
  have h0 : (0 : ℝ) ≤ A.hh := Nat.cast_nonneg _
  rcases h.H.av t c o with x | x
  · exact absurd (sq_lt_sq' (by linarith) x) (by rw [sq_abs]; exact not_lt.2 p1.le)
  · exact absurd (sq_lt_sq' (by linarith) x) (by rw [sq_abs]; exact not_lt.2 p2.le)

/-- (C2) -/
theorem c2 : (gbase n m f g E ok).C2 (wL d A (dg d q G) G) := by
  have K : ∀ l : Fin r × Bool, (gbase n m f g E ok).Known (wL d A (dg d q G) G) l.1 (circ (A.M l) 0 2) 3 := fun l => by
    have := link_known (gbase n m f g E ok) (wL d A (dg d q G) G) l.1 (a := A.M l) (b := 0) (R := 2) (R' := 1) two_pos _root_.one_pos (f := circ (A.M l) 0 2) rfl (fun i => ?_) fun i => ?_
    · rwa [show (2 : ℝ) ^ 2 - 1 ^ 2 = 3 by norm_num] at this
    · obtain ⟨t, u, e, v⟩ := lnk_at (G := G) h.P h.hD h.Pn.s01 h.H l i (R := 2) le_rfl
      push_cast at e v
      exact ⟨t, u, e, fun S hS => v S fun a => (L_lnk h.P h.hD h.Pn.s01 h.bd l i (ind_box S) (Or.inl ⟨rfl, ind_not hS⟩) a).1⟩
    · obtain ⟨t, u, e, v⟩ := lnk_at (G := G) h.P h.hD h.Pn.s01 h.H l i (R := 1) (by norm_num)
      push_cast at e v
      exact ⟨t, u, e, fun S hS => v S fun a => (L_lnk h.P h.hD h.Pn.s01 h.bd l i (ind_box S) (Or.inr ⟨rfl, ind_mem hS⟩) a).1⟩
  intro j
  refine ⟨.inl (.inr (j, false)), .inl (.inr (j, true)), _, _, _, _, lnk_circ _ j, lnk_circ _ j, three_ne_zero, three_ne_zero, circ_ind fun e => ?_, K (j, false), K (j, true)⟩
  have := h.P.sepM (j, false) (j, true) (by simp)
  have e : A.M (j, false) = A.M (j, true) := by exact_mod_cast e
  rw [e, sub_self] at this; simp at this

/-! ## pins -/
theorem pinL (j : J) (a : Kp r J ⊕ C) : 0 ≤ d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (wL d A (dg d q G) G a) := by
  rcases a with a | c
  · exact (pin_tab (q := q) (g := G) h.Pn.sep h.Pn.s01 h.P h.hD j (k := .l (.inl a)) fun h => h).1
  · rw [hgt_dg]
    show 0 ≤ d.pin j _ (G c)
    by_cases e : c = q j
    · subst e; exact ((hgt_iff d j (h.bd _).2.1 _).1 rfl).ge
    · exact (h.pin j c e).le

theorem pin_wp (j : J) : Wp d A (dg d q G) ((d.u j : ℝ), (d.u j : ℝ) ^ 2) ((d.v j : ℝ), dg d q G j + (d.v j : ℝ) ^ 2) (d.s j) := by
  obtain ⟨n3, m3⟩ := nb3 h.P
  obtain ⟨b1, b2, b3, b4⟩ := big h.P
  have : NeZero nb := ⟨by omega⟩
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast h.P.bu j
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast h.P.bv j
  have bu := abs_le.1 bu; have bv := abs_le.1 bv
  have D1 := (h.hD j).2
  refine ⟨fun t ht => ?_, fun t ht => ?_, sq_lt_of (by linarith) (by linarith), ?_, fun l => ⟨(h.Pn.s01 j l).1.le, (h.Pn.s01 j l).2.le⟩⟩
  · have := (pin_tab (q := q) (g := G) h.Pn.sep h.Pn.s01 h.P h.hD j (k := .v (t : ZMod nb)) fun h => h).1
    rw [Pd.pin, wv, pnt_vec] at this
    have x : 0 ≤ sv nb (fw d A (dg d q G)) (t : ZMod nb).val _ := this
    rwa [ZMod.val_natCast_of_lt ht] at x
  · have := (pin_tab (q := q) (g := G) h.Pn.sep h.Pn.s01 h.P h.hD j (k := .u (t : ZMod (2 * A.hh + 1))) fun h => h).1
    rw [Pd.pin, wv, pnt_vec] at this
    have x : 0 ≤ sv (2 * A.hh + 1) (gw A) (t : ZMod (2 * A.hh + 1)).val _ := this
    rwa [ZMod.val_natCast_of_lt ht] at x
  · show dg d q G j + (d.v j : ℝ) ^ 2 < (A.hh : ℝ) ^ 2
    have : (d.v j : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have x : (Δ + B + 1 : ℝ) ^ 2 ≤ (A.hh : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_nonneg Δ0 B0]

theorem pinX (j : J) (i) : 0 ≤ d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (XX d A q G n m f g E ok i) :=
  pos_of h.P h.hD h.Pn.s01 h.H (h.pin_wp j) (h.pinL j) i

theorem pin_cap (j : J) (i : Fin (r + 2)) : d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (XX d A q G n m f g E ok (.l (.inl (.inl (j, i))))) = 0 :=
  (pin_tab (q := q) (g := G) h.Pn.sep h.Pn.s01 h.P h.hD j (k := .l (.inl (.inl (j, i)))) fun h => h).2.2 rfl

theorem pin_vec (j : J) : d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (XX d A q G n m f g E ok (.l (.inr (q j)))) = 0 := by
  rw [hgt_dg]; exact (hgt_iff d j (h.bd _).2.1 _).1 rfl

/-- a pin and the vectors that determine it -/
theorem pin_known (j : J) : ∃ Q : Set (Ix n m κ r (Kp r J ⊕ C)), (∀ i ∈ Q, (∃ t, i = .v t) ∨ ∃ i', i = .l (.inl (.inl (j, i')))) ∧ (∃ t, .v t ∈ Q) ∧
    (∀ i ∈ Q, d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (XX d A q G n m f g E ok i) = 0) ∧
    ∀ H : Dual ℝ (FF r), (∀ i ∈ Q, H (XX d A q G n m f g E ok i) = 0) → ∃ l : ℝ, H = l • d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) := by
  have := h.nn.1
  obtain ⟨b1, b2, b3, b4⟩ := big h.P
  have hu : |d.u j| ≤ A.hh := by
    have x := h.P.bu j
    have : (B : ℝ) ≤ A.hh := by
      have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
      have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      linarith
    exact x.trans (by exact_mod_cast this)
  obtain ⟨s, hs, fs⟩ := col_int d A (dg d q G) hu
  have t1 := h.H.emb.t1; have t2 := h.H.emb.t2
  have fs : f (a0 + s) = d.u j := by rw [h.H.emb.ef s hs, fs]
  have inc := h.H.emb.G.hf
  let x1 : ZMod n := ((a0 + s : ℕ) : ZMod n)
  let x0 : ZMod n := ((a0 + s - 1 : ℕ) : ZMod n)
  have v1 : x1.val = a0 + s := ZMod.val_natCast_of_lt (by omega)
  have v0 : x0.val = a0 + s - 1 := ZMod.val_natCast_of_lt (by omega)
  have e1 : XX d A q G n m f g E ok (.v x1) = sd r (d.u j) (f (a0 + s + 1)) := by
    show (gbase n m f g E ok).vec _ _ = _
    rw [side_sd (by omega), v1, fs]
  have e0 : XX d A q G n m f g E ok (.v x0) = sd r (d.u j) (f (a0 + s - 1)) := by
    show (gbase n m f g E ok).vec _ _ = _
    rw [side_sd (by omega), v0, sd_comm, show a0 + s - 1 + 1 = a0 + s by omega, fs]
  have ne : f (a0 + s + 1) ≠ f (a0 + s - 1) := (inc (a0 + s - 1) (a0 + s + 1) (by omega) (by omega)).ne'
  have z : ∀ a, d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (sd r (d.u j) a) = 0 := fun a => by unfold Pd.pin; rw [pnt_sd]; ring
  refine ⟨{i | i = .v x1 ∨ i = .v x0 ∨ ∃ i', i = .l (.inl (.inl (j, i')))}, ?_, ⟨x1, Or.inl rfl⟩, ?_, fun H hH => ?_⟩
  · rintro i (e | e | e)
    exacts [Or.inl ⟨_, e⟩, Or.inl ⟨_, e⟩, Or.inr e]
  · rintro i (rfl | rfl | ⟨i', rfl⟩)
    · rw [e1, z]
    · rw [e0, z]
    · exact h.pin_cap j i'
  · refine pin_det' (ka := A.ka) (ρ := A.ρ) (D := dg d q G j) j h.P.g0 (fun i => ?_) ne H (by rw [← e1]; exact hH _ (Or.inl rfl)) (by rw [← e0]; exact hH _ (Or.inr (Or.inl rfl))) fun i => hH (.l (.inl (.inl (j, i)))) (Or.inr (Or.inr ⟨i, rfl⟩))
    have a := (kp_bd h.P (h.hD j).1 (h.hD j).2 (h.Pn.s01 j) i).2
    have b := h.P.g0
    unfold Rr; exact ne_of_lt (by linarith)

variable {ZZ : Set (Set (Ix n m κ r (Kp r J ⊕ C)))}

/-- a set of points that determines the vector a of L, with the two tables that are used later -/
theorem detL (hZZ : ∀ Z ∈ ZZ, ∀ i ∈ Z, ∃ c, i = .l (.inr c)) (a : Kp r J ⊕ C) : ∃ P : Set (Dual ℝ (FF r)), (∀ T ∈ P, KnS (gbase n m f g E ok) (wL d A (dg d q G) G) ZZ (.inr T)) ∧
    (∀ T ∈ P, ∀ i, 0 ≤ T (XX d A q G n m f g E ok i)) ∧ (∀ T ∈ P, T (wL d A (dg d q G) G a) = 0) ∧ ∀ e, (∀ T ∈ P, T e = 0) → ∃ l : ℝ, e = l • wL d A (dg d q G) G a := by
  have cap : ∀ p : J × Fin (r + 2), ∃ P : Set (Dual ℝ (FF r)), (∀ T ∈ P, KnS (gbase n m f g E ok) (wL d A (dg d q G) G) ZZ (.inr T)) ∧
      (∀ T ∈ P, ∀ i, 0 ≤ T (XX d A q G n m f g E ok i)) ∧ (∀ T ∈ P, T (wL d A (dg d q G) G (.inl (.inl p))) = 0) ∧ ∀ e, (∀ T ∈ P, T e = 0) → ∃ l : ℝ, e = l • wL d A (dg d q G) G (.inl (.inl p)) := by
    rintro ⟨j, i⟩
    refine ⟨{T | ∃ k S, ∑ l, slp r i l * ind S l = dk k ∧ T = pnt (rx d A (dg d q G) j i k, rx d A (dg d q G) j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (ind S)}, ?_, ?_, ?_, fun e he => ?_⟩
    · rintro _ ⟨k, S, hs, rfl⟩; exact (h.rimX j i k S hs ZZ).1
    · rintro _ ⟨k, S, hs, rfl⟩; exact (h.rimX j i k S hs ZZ).2
    · rintro _ ⟨k, S, hs, rfl⟩; exact (ycap_cell h.P (h.hD j).1 (h.hD j).2 (h.Pn.s01 j) i i k (ind_box S) hs rfl rfl).1 rfl
    · refine ycap_det h.P h.hD h.Pn.s01 j i e (fun k hk => ?_) fun l => ?_
      · rw [← ind_e]; exact he _ ⟨k, ∅, by rw [ind_e]; exact dk_t0 hk, rfl⟩
      · rw [← ind_1]; exact he _ ⟨_, {l}, by rw [ind_1]; exact dk_t1 i l, rfl⟩
  rcases a with (p | l) | c
  · exact cap p
  · refine ⟨{T | ∃ (i : Fin 4) (R : ℕ) (S : Finset (Fin r)), (R = 2 ∧ l.1 ∉ S ∨ R = 1 ∧ l.1 ∈ S) ∧ T = pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) (ind S)}, ?_, ?_, ?_, fun e he => ?_⟩
    · rintro _ ⟨i, R, S, hs, rfl⟩; obtain ⟨-, -, -, -, a, -⟩ := h.lnkX l i R S hs ZZ; exact a
    · rintro _ ⟨i, R, S, hs, rfl⟩; obtain ⟨-, -, -, -, -, a⟩ := h.lnkX l i R S hs ZZ; exact a
    · rintro _ ⟨i, R, S, hR, rfl⟩
      exact (L_lnk h.P h.hD h.Pn.s01 h.bd l i (ind_box S) (by
        rcases hR with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by rw [a]; norm_num, ind_not b⟩
        · exact Or.inr ⟨by rw [a]; norm_num, ind_mem b⟩) _).2 rfl
    · refine lnk_det (A.M l) l.1 e (fun i => ?_) (fun l' hl => ?_) ?_
      · have := he _ ⟨i, 2, ∅, Or.inl ⟨rfl, by simp⟩, rfl⟩
        rw [ind_e] at this; push_cast at this; exact this
      · have := he _ ⟨0, 2, {l'}, Or.inl ⟨rfl, by simpa using fun e => hl e.symm⟩, rfl⟩
        rw [ind_1] at this; push_cast at this; exact this
      · have := he _ ⟨0, 1, {l.1}, Or.inr ⟨rfl, by simp⟩, rfl⟩
        rw [ind_1] at this; push_cast at this; exact this
  · refine ⟨{T | ∃ j, q j = c ∧ T = d.pin j (dg d q G j + (d.v j : ℝ) ^ 2)}, ?_, ?_, ?_, fun e he => ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨Q, q1, ⟨t, q2⟩, q3, q4⟩ := h.pin_known j
      refine .pin _ Q (h.pinX j) (fun h0 => ?_) (fun hZ => ?_) (fun i hi => ?_) q3 q4
      · have := congrArg (fun T : Dual ℝ (FF r) => T (PT4.Dim.one, 0)) h0
        have x : d.pin j (dg d q G j + (d.v j : ℝ) ^ 2) (PT4.Dim.one, 0) = 1 := by unfold Pd.pin; rw [pnt_all]; simp [PT4.Dim.one]
        simp only [x] at this; exact one_ne_zero this
      · obtain ⟨c, hc⟩ := hZZ _ hZ (.v t) (q3 _ q2); cases hc
      · rcases q1 i hi with ⟨t, rfl⟩ | ⟨i', rfl⟩
        · exact .base _ (by simp)
        · obtain ⟨P, p1, p2, p3, p4⟩ := cap (j, i')
          exact .vec _ P p1 p3 p4
    · rintro _ ⟨j, hj, rfl⟩; exact h.pinX j
    · rintro _ ⟨j, rfl, rfl⟩; exact h.pin_vec j
    · refine g_det h.Pn (fun c => (h.bd c).2.1) c e fun j hj => ?_
      have := he _ ⟨j, hj, rfl⟩
      rw [hgt_dg, hj] at this; exact this

theorem kn (hZZ : ∀ Z ∈ ZZ, ∀ i ∈ Z, ∃ c, i = .l (.inr c)) (a : Kp r J ⊕ C) : KnS (gbase n m f g E ok) (wL d A (dg d q G) G) ZZ (.inl (.l a)) := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h.detL hZZ a
  exact .vec a P p1 p3 p4

/-! ## no two vectors are proportional -/
theorem w4 (a : Kp r J ⊕ C) : 0 < (wL d A (dg d q G) G a).1 4 := by
  rcases a with (⟨j, i⟩ | l) | c
  · show (0 : ℝ) < 1; norm_num
  · show (0 : ℝ) < 1; norm_num
  · exact (h.bd c).2.1

theorem npL (a b : Kp r J ⊕ C) (ab : a ≠ b) (l : ℝ) : wL d A (dg d q G) G b ≠ l • wL d A (dg d q G) G a := by
  intro e
  have l0 : l ≠ 0 := fun k => by
    have := h.w4 b
    rw [e, k, zero_smul] at this; exact lt_irrefl _ this
  -- one form that is 0 at one of the two and not at the other
  have key : ∀ T : Dual ℝ (FF r), T (wL d A (dg d q G) G a) = 0 ↔ T (wL d A (dg d q G) G b) = 0 := fun T => by
    rw [e, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right l0]
  have cap : ∀ p a', a' ≠ Sum.inl (Sum.inl p) → ∃ T : Dual ℝ (FF r), T (wL d A (dg d q G) G (.inl (.inl p))) = 0 ∧ T (wL d A (dg d q G) G a') ≠ 0 := by
    rintro ⟨j, i⟩ a' ne
    have hs : ∑ l, slp r i l * t0 r l = dk 0 := dk_t0 (by simp)
    exact ⟨_, (ycap_cell h.P (h.hD j).1 (h.hD j).2 (h.Pn.s01 j) i i 0 t0_box hs rfl rfl).1 rfl, ((L_rim h.P h.hD h.Pn.sep h.Pn.s01 h.bd j i 0 t0_box hs a').2 ne).ne'⟩
  have vec : ∀ c a', (∀ c', a' = Sum.inr c' → c' ≠ c) → (∀ p, a' ≠ .inl (.inl p)) → ∃ T : Dual ℝ (FF r), T (wL d A (dg d q G) G (.inr c)) = 0 ∧ T (wL d A (dg d q G) G a') ≠ 0 := by
    intro c a' ne ne'
    obtain ⟨j, rfl⟩ := h.Pn.sur c
    refine ⟨_, h.pin_vec (f := f) (g := g) (E := E) (ok := ok) (n := n) (m := m) j, ?_⟩
    rcases a' with (p | l) | c'
    · exact absurd rfl (ne' p)
    · intro k
      exact (pin_tab (q := q) (g := G) h.Pn.sep h.Pn.s01 h.P h.hD j (k := .l (.inl (.inr l))) fun h => h).2.1 k
    · rw [hgt_dg]; exact (h.pin j c' (ne c' rfl)).ne'
  have fin : ∀ {a b : Kp r J ⊕ C}, (∃ T : Dual ℝ (FF r), T (wL d A (dg d q G) G a) = 0 ∧ T (wL d A (dg d q G) G b) ≠ 0) → (∀ T : Dual ℝ (FF r), T (wL d A (dg d q G) G a) = 0 ↔ T (wL d A (dg d q G) G b) = 0) → False :=
    fun ⟨T, t1, t2⟩ k => t2 ((k T).1 t1)
  have key' := fun T => (key T).symm
  rcases a with (p | l1) | c
  · exact fin (cap p b (Ne.symm ab)) key
  · rcases b with (p | l2) | c'
    · exact fin (cap p _ ab) key'
    · have e4 := congrArg (fun w : FF r => w.1 4) e
      have e1 := congrArg (fun w : FF r => w.1 1) e
      have e4 : (1 : ℝ) = l * 1 := e4
      have e1 : -2 * (A.M l2 : ℝ) = l * (-2 * (A.M l1 : ℝ)) := e1
      have hl : l = 1 := by linarith
      rw [hl] at e1
      have e2 : (A.M l1 : ℝ) = A.M l2 := by linarith
      have e2 : A.M l1 = A.M l2 := by exact_mod_cast e2
      have := h.P.sepM l1 l2 fun k => ab (by rw [k])
      rw [e2, sub_self] at this; simp at this
    · exact fin (vec c' _ (by simp) (by simp)) key'
  · rcases b with (p | l2) | c'
    · exact fin (cap p _ ab) key'
    · exact fin (vec c _ (by simp) (by simp)) key
    · exact fin (vec c _ (fun c'' k => by rw [← Sum.inr_injective k]; exact fun k => ab (by rw [k])) (by simp)) key

theorem np (i j : Ix n m κ r (Kp r J ⊕ C)) (ij : i ≠ j) (l : ℝ) : XX d A q G n m f g E ok j ≠ l • XX d A q G n m f g E ok i :=
  PT4.Dim.K.list_np h.H.good h.H.dist h.c1 h.npL i j ij l

theorem det (i : Ix n m κ r (Kp r J ⊕ C)) (e : FF r) (he : ∀ T : Dual ℝ (FF r), (∀ i', 0 ≤ T (XX d A q G n m f g E ok i')) → T (XX d A q G n m f g E ok i) = 0 → T e = 0) :
    ∃ l : ℝ, e = l • XX d A q G n m f g E ok i := by
  by_cases k : ∃ a, i = .l a
  · obtain ⟨a, rfl⟩ := k
    obtain ⟨P, p1, p2, p3, p4⟩ := h.detL (ZZ := ∅) (by simp) a
    exact p4 e fun T hT => he T (p2 T hT) (p3 T hT)
  · exact PT4.Dim.K.list_det h.H.good i (fun a e => k ⟨a, e⟩) e fun t c S o z => he _ (PT4.Dim.K.ok_valid h.H.good h.c1 o S) z

/-- THE WHOLE LIST IS THE VERTEX LIST OF A POLYTOPE -/
theorem hpoly [Finite J] [Finite C] [Finite κ] : PU6.HPoly (XX d A q G n m f g E ok) := by
  classical
  have := h.nn.1; have := h.nn.2
  have : Finite (Ix n m κ r (Kp r J ⊕ C)) := finite_Ix n m κ r _
  let _ : Fintype (Ix n m κ r (Kp r J ⊕ C)) := Fintype.ofFinite _
  have sep : ∀ i j, j ≠ i → ∃ T : Dual ℝ (FF r), (∀ i', 0 ≤ T (XX d A q G n m f g E ok i')) ∧ T (XX d A q G n m f g E ok i) = 0 ∧ 0 < T (XX d A q G n m f g E ok j) := fun i j ij => by
    by_contra k
    push Not at k
    obtain ⟨l, hl⟩ := h.det i (XX d A q G n m f g E ok j) fun T h1 h2 => le_antisymm (k T h1 h2) (h1 j)
    exact h.np i j (Ne.symm ij) l hl
  have vert : ∀ i, ∃ H : Dual ℝ (FF r), H (XX d A q G n m f g E ok i) = 0 ∧ ∀ j, j ≠ i → 0 < H (XX d A q G n m f g E ok j) := fun i => by
    have : ∀ j, ∃ T : Dual ℝ (FF r), (∀ i', 0 ≤ T (XX d A q G n m f g E ok i')) ∧ T (XX d A q G n m f g E ok i) = 0 ∧ (j ≠ i → 0 < T (XX d A q G n m f g E ok j)) := fun j => by
      by_cases ij : j = i
      · exact ⟨0, fun _ => le_rfl, rfl, fun k => absurd ij k⟩
      · obtain ⟨T, a, b, c⟩ := sep i j ij; exact ⟨T, a, b, fun _ => c⟩
    choose T a b c using this
    refine ⟨∑ j, T j, ?_, fun j hj => ?_⟩
    · rw [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => b j
    · rw [LinearMap.sum_apply]; exact Finset.sum_pos' (fun j' _ => a j' j) ⟨j, Finset.mem_univ _, c j hj⟩
  refine ⟨?_, ?_, vert⟩
  · by_contra k
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    exact φ0 (PT4.Dim.K.base_span (L := wL d A (dg d q G) G) h.H.good φ fun i _ => hφ (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨n1, -, -⟩ := PT4.Dim.two_ne h.H.good.hn
    obtain ⟨H0, a0, b0⟩ := vert (.v 0)
    obtain ⟨H1, a1, b1⟩ := vert (.v 1)
    have ne : (.v 1 : Ix n m κ r (Kp r J ⊕ C)) ≠ .v 0 := fun e => n1 (Ix.v.inj e)
    refine ⟨H0 + H1, fun i => ?_⟩
    rw [LinearMap.add_apply]
    by_cases k : i = .v 0
    · rw [k, a0, zero_add]; exact b1 _ ne.symm
    · by_cases k' : i = .v 1
      · rw [k', a1, add_zero]; exact b0 _ ne
      · exact add_pos (b0 _ k) (b1 _ k')

end Mb

end

end PT4.Fdm.W
