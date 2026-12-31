/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Host
public import Library.FacetKAllDim.Host
public import Library.FacetKAllDim.Win
public import Library.PerClass.Lay
public import Library.FacetEveryDimension.Link

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `Win`: The window: the cells with |x - k0| <= H and |z - b0| <= H. `okW`: The outer cells: outside the window, and no cap is negative. `WinOk`: The place of the window, and the caps are positive in it. `pbase`: THE BASE HOST: sides, caps, cells, outer cells.

=== STATEMENTS
* sysJ : a system of caps is a weak system
* win_lt : The columns of the window are < N, its rows are < M
* win_pos : All caps are positive in the window
* rim_okW : a cell where a cap is 0 is an outer cell
* okf : a cell outside the box of the arithmetic caps and in no hole of a frame cap is valid
* rowW : Three outer cells in each row
* colW : Three outer cells in each column
* connW : The outer cells are connected through common rows and columns
* quad0 : a quadratic function with three zeros is 0
* col_zero : a function that is 0 at the outer cells of a column is 0 at all cells of the column
* row_zero : The same for the rows
* goodW : The facts (B2), (B3), (B4) of the base host with its window
-/

/-! # Marked facet steps: lock window

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PaperM

open PT4.Dim (Base F5 FF Ix TL one)

open PT4.Dim.K (GoodK RigFor bv cbase cgood Mx plane)

open PT4.Red hiding val aff

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle ok1' ok2' ok_free row_free col_free connected

open PT4.Cls (VV EE gv okc Sys0 layout0 PG sv)

section

variable {ι : Type} {N M c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- a system of caps is a weak system -/
theorem sysJ (S : Sys0 N M X C) : PT4.Face.J.SysJ N M X C where
  hX := S.hX
  ell := fun i => ⟨(S.ell i).1, (S.ell i).2.1⟩
  I1 := S.I1
  prop := fun i j k e => PT4.Fb.core_prop S i j k e
  I3 := fun i e h => S.I3 i e fun x hx z hz h0 => h x hx z hz h0 fun j => by
    by_cases q : j = i
    · subst q; exact h0.ge
    · by_contra k
      have := S.I2 j i q x hx z hz (not_le.1 k)
      rw [h0] at this; exact lt_irrefl _ this

/-- the window: the cells with |x - k0| <= H and |z - b0| <= H -/
def Win (N M c : ℕ) (X : Finset ℝ) (k0 b0 H : ℕ) (t : ZMod (N + c + 100 + 1)) (r : ZMod (mm M)) : Prop :=
  |col N X t.val - k0| ≤ H ∧ |(r.val : ℝ) - b0| ≤ H

/-- the outer cells: outside the window, and no cap is negative -/
def okW (N M c : ℕ) (X : Finset ℝ) (C : ι → Ell) (k0 b0 H : ℕ) (t : ZMod (N + c + 100 + 1)) (r : ZMod (mm M)) : Prop :=
  okc N M c X C t r ∧ ¬ Win N M c X k0 b0 H t r

/-- the place of the window, and the caps are positive in it -/
structure WinOk (N M c : ℕ) (X : Finset ℝ) (C : ι → Ell) (k0 b0 H : ℕ) : Prop where
  hk : k0 + H < N
  hb : b0 + H < M
  pos : ∀ i t r, Win N M c X k0 b0 H t r → 0 < (C i).F (col N X t.val) (r.val : ℝ)

/-- THE BASE HOST: sides, caps, cells, outer cells -/
noncomputable def pbase (N M c : ℕ) (X : Finset ℝ) (C : ι → Ell) (k0 b0 H : ℕ) : Base (N + c + 100 + 1) (mm M) (ι ⊕ {d : Ix0 // d.Ok N M c}) where
  v i := gv N M c X C (.inl i)
  u i := gv N M c X C (.inr (.inl i))
  cap k := (EE N M c X C k).vec
  A t r := PT4.Arith.TL (pt (col N X t.val)) (pt (r.val : ℝ))
  ok := okW N M c X C k0 b0 H

theorem pA_eq {k0 b0 H : ℕ} (t : ZMod (N + c + 100 + 1)) (r : ZMod (mm M)) (e : F5) :
    (pbase N M c X C k0 b0 H).A t r e = e 0 + e 1 * col N X t.val + e 2 * col N X t.val ^ 2 + e 3 * (r.val : ℝ) + e 4 * (r.val : ℝ) ^ 2 :=
  PT4.Dim.K.cA_eq (C := C) (g := id) t r e

theorem pcap {k0 b0 H : ℕ} (k : ι ⊕ {d : Ix0 // d.Ok N M c}) (t : ZMod (N + c + 100 + 1)) (r : ZMod (mm M)) :
    (pbase N M c X C k0 b0 H).A t r ((pbase N M c X C k0 b0 H).cap k) = (EE N M c X C k).F (col N X t.val) (r.val : ℝ) := T_vec _ _ _

/-- the columns of the window are < N, its rows are < M -/
theorem win_lt {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) {t : ZMod (N + c + 100 + 1)} {r : ZMod (mm M)} (w : Win N M c X k0 b0 H t r) : col N X t.val < N ∧ r.val < M := by
  obtain ⟨w1, w2⟩ := w
  rw [abs_le] at w1 w2
  have h1 : (k0 : ℝ) + H < N := by exact_mod_cast W.hk
  have h2 : (b0 : ℝ) + H < M := by exact_mod_cast W.hb
  refine ⟨by linarith [w1.2], ?_⟩
  have : (r.val : ℝ) < M := by linarith [w2.2]
  exact_mod_cast this

/-- all caps are positive in the window -/
theorem win_pos (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (k : ι ⊕ {d : Ix0 // d.Ok N M c}) {t : ZMod (N + c + 100 + 1)} {r : ZMod (mm M)}
    (w : Win N M c X k0 b0 H t r) : 0 < (EE N M c X C k).F (col N X t.val) (r.val : ℝ) := by
  subst h
  rcases k with i | ⟨d, hd⟩
  · exact W.pos i t r w
  · obtain ⟨l1, l2⟩ := win_lt W w
    show 0 < (cap0 N M X d).F _ _
    by_contra q
    have hg : Good N X := S.hX
    have ht : t.val < nn N X := ZMod.val_lt t
    have b := non_out (cell hg ht) ((c0_signs hg hd ht r.val).2 (not_lt.1 q))
    have l1' := (lt_iff_xi (col N X t.val) N).1 (by exact_mod_cast l1)
    omega

/-- a cell where a cap is 0 is an outer cell -/
theorem rim_okW (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (k : ι ⊕ {d : Ix0 // d.Ok N M c}) {t : ZMod (N + c + 100 + 1)} {r : ZMod (mm M)}
    (e : (EE N M c X C k).F (col N X t.val) (r.val : ℝ) = 0) : okW N M c X C k0 b0 H t r := by
  refine ⟨?_, fun w => (win_pos S h W k w).ne' e⟩
  subst h
  rw [PT4.Cls.okc_iff]
  exact (layout0 S).rim_ok k t r (by show (cap N M X C k).F _ _ = 0; rw [← PT4.Cls.EE_cap]; exact e)

/-- a cell outside the box of the arithmetic caps and in no hole of a frame cap is valid -/
theorem okf (S : Sys0 N M X C) {t r : ℕ} (ht : t < nn N X) (hr : r < mm M) (h : N + X.card ≤ t ∨ M ≤ r)
    (k : ∀ d, ¬ Hol N M X.card t (xi (col N X t)) r d) : okc N M X.card X C (t : ZMod (nn N X)) (r : ZMod (mm M)) := by
  have hg : Good N X := S.hX
  intro κ
  rw [vt ht, vr hr]
  rcases κ with i | ⟨d, hd⟩
  · refine (S.I1 i _ _ ?_).le
    rcases h with h | h
    · left
      rcases col_cases hg ht with a | a
      · omega
      · rw [a.2.2]
        have : ((N + X.card : ℕ) : ℝ) ≤ t := by exact_mod_cast h
        push_cast at this; linarith
    · right; exact_mod_cast h
  · by_contra q
    exact k d ((c0_signs hg hd ht r).1 (not_le.1 q))

/-- three outer cells in each row -/
theorem rowW (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (r : ZMod (mm M)) (a b : ZMod (N + c + 100 + 1)) :
    ∃ t, okW N M c X C k0 b0 H t r ∧ t ≠ a ∧ t ≠ b := by
  subst h
  by_cases hr : r.val < M
  · have e : ((r.val : ℕ) : ZMod (mm M)) = r := ZMod.natCast_zmod_val r
    have ne : ∀ q q' : ℕ, q ≤ 98 → q' ≤ 98 → q ≠ q' → ((N + q + X.card : ℕ) : ZMod (nn N X)) ≠ ((N + q' + X.card : ℕ) : ZMod (nn N X)) := fun q q' h h' h3 =>
      cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)
    have f : ∀ q, 96 ≤ q ∧ q ≤ 98 → okW N M X.card X C k0 b0 H ((N + q + X.card : ℕ) : ZMod (nn N X)) r := fun q hq => by
      obtain ⟨f1, f2⟩ := free_col (q := q) S.hX (by omega)
      refine ⟨?_, fun w => ?_⟩
      · rw [← e]
        refine okf S f1 (ZMod.val_lt r) (Or.inl (by omega)) fun d hd => ?_
        rw [f2] at hd
        exact free1 hq (Or.inl hr) d (hol_non hd)
      · have := (win_lt W w).1
        rw [vt f1, col_int S.hX (by omega) (by omega)] at this
        have : N + q < N := by exact_mod_cast this
        omega
    exact pick3 (P := fun t => okW N M X.card X C k0 b0 H t r) (f 96 (by omega)) (f 97 (by omega)) (f 98 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) a b
  · obtain ⟨t, o, h1, h2⟩ := (layout0 S).row r a b
    exact ⟨t, ⟨(PT4.Cls.okc_iff t r).2 o, fun w => hr (win_lt W w).2⟩, h1, h2⟩

/-- three outer cells in each column -/
theorem colW (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (t : ZMod (N + c + 100 + 1)) (a b : ZMod (mm M)) :
    ∃ r, okW N M c X C k0 b0 H t r ∧ r ≠ a ∧ r ≠ b := by
  subst h
  have ht : t.val < nn N X := ZMod.val_lt t
  by_cases hc : col N X t.val < N
  · have e : ((t.val : ℕ) : ZMod (nn N X)) = t := ZMod.natCast_zmod_val t
    have ne : ∀ q q' : ℕ, q ≤ 100 → q' ≤ 100 → q ≠ q' → ((M + q : ℕ) : ZMod (mm M)) ≠ ((M + q' : ℕ) : ZMod (mm M)) := fun q q' h h' h3 =>
      cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega)
    have ht' : t.val < N + X.card := by
      rcases col_cases S.hX ht with q | q
      · exact q.1
      · exfalso
        have l := (lt_iff_xi (col N X t.val) N).1 (by exact_mod_cast hc)
        have := cell S.hX ht
        unfold Cl at this
        omega
    have f : ∀ q, (q = 35 ∨ q = 36 ∨ q = 100) → okW N M X.card X C k0 b0 H t ((M + q : ℕ) : ZMod (mm M)) := fun q hq => by
      refine ⟨?_, fun w => ?_⟩
      · rw [← e]
        exact okf S ht (by simp only [mm]; omega) (Or.inr (by omega)) (free3 (cell S.hX ht) (Or.inl ht') (by omega))
      · have := (win_lt W w).2
        rw [vr (by simp only [mm]; omega)] at this
        omega
    exact pick3 (P := fun r => okW N M X.card X C k0 b0 H t r) (f 35 (by omega)) (f 36 (by omega)) (f 100 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) a b
  · obtain ⟨r, o, h1, h2⟩ := (layout0 S).colu t a b
    exact ⟨r, ⟨(PT4.Cls.okc_iff t r).2 o, fun w => hc (win_lt W w).1⟩, h1, h2⟩

/-- the outer cells are connected through common rows and columns -/
theorem connW (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) : Conn (okW N M c X C k0 b0 H) := by
  intro a b hab
  -- a valid cell that is not an outer cell is joined through a third row and column
  refine (cgood (g := id) (sysJ S) h).conn a b fun t r o => ?_
  by_cases w : Win N M c X k0 b0 H t r
  swap
  · exact hab t r ⟨o, w⟩
  subst h
  obtain ⟨l1, l2⟩ := win_lt W w
  have ht : t.val < nn N X := ZMod.val_lt t
  have ht' : t.val < N + X.card := by
    rcases col_cases S.hX ht with q | q
    · exact q.1
    · exfalso
      have l := (lt_iff_xi (col N X t.val) N).1 (by exact_mod_cast l1)
      have := cell S.hX ht
      unfold Cl at this
      omega
  have et : ((t.val : ℕ) : ZMod (nn N X)) = t := ZMod.natCast_zmod_val t
  have er : ((r.val : ℕ) : ZMod (mm M)) = r := ZMod.natCast_zmod_val r
  obtain ⟨f1, f2⟩ := free_col (q := 97) S.hX (by omega)
  have big : ∀ r', ¬ Win N M X.card X k0 b0 H ((N + 97 + X.card : ℕ) : ZMod (nn N X)) r' := fun r' w => by
    have := (win_lt W w).1
    rw [vt f1, col_int S.hX (by omega) (by omega)] at this
    have : N + 97 < N := by exact_mod_cast this
    omega
  have o1 : okW N M X.card X C k0 b0 H ((N + 97 + X.card : ℕ) : ZMod (nn N X)) r := ⟨by
    rw [← er]
    refine okf S f1 (ZMod.val_lt r) (Or.inl (by omega)) fun d hd => ?_
    rw [f2] at hd
    exact free1 (by omega) (Or.inl l2) d (hol_non hd), big r⟩
  have hM : M + 35 < mm M := by simp only [mm]; omega
  have o2 : okW N M X.card X C k0 b0 H ((N + 97 + X.card : ℕ) : ZMod (nn N X)) ((M + 35 : ℕ) : ZMod (mm M)) := ⟨by
    refine okf S f1 hM (Or.inl (by omega)) fun d hd => ?_
    rw [f2] at hd
    exact free1 (by omega) (Or.inr (by omega)) d (hol_non hd), big _⟩
  have o3 : okW N M X.card X C k0 b0 H t ((M + 35 : ℕ) : ZMod (mm M)) := ⟨by
    rw [← et]
    exact okf S ht hM (Or.inr (by omega)) (free3 (cell S.hX ht) (Or.inl ht') (by omega)), fun w => by
      have := (win_lt W w).2
      rw [vr hM] at this
      omega⟩
  rw [hab _ _ o3, ← hab _ _ o2, hab _ _ o1]

/-- a quadratic function with three zeros is 0 -/
theorem quad0 {a b d x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : a + b * x + d * x ^ 2 = 0) (h2 : a + b * y + d * y ^ 2 = 0) (h3 : a + b * z + d * z ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have e1 : b + d * (x + y) = 0 := by
    have : (x - y) * (b + d * (x + y)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have e2 : b + d * (x + z) = 0 := by
    have : (x - z) * (b + d * (x + z)) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
  have e3 : d = 0 := by
    have : (y - z) * d = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  have e4 : b = 0 := by rw [e3] at e1; linarith
  exact ⟨by rw [e3, e4] at h1; linarith, e4, e3⟩

theorem col_injW (S : Sys0 N M X C) (h : X.card = c) {t t' : ZMod (N + c + 100 + 1)} (e : col N X t.val = col N X t'.val) : t = t' := by
  subst h
  exact ZMod.val_injective _ (col_inj S.hX (ZMod.val_lt t) (ZMod.val_lt t') e)

/-- a function that is 0 at the outer cells of a column is 0 at all cells of the column -/
theorem col_zero (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (t : ZMod (N + c + 100 + 1)) (e : F5)
    (he : ∀ r, okW N M c X C k0 b0 H t r → (pbase N M c X C k0 b0 H).A t r e = 0) (r : ZMod (mm M)) : (pbase N M c X C k0 b0 H).A t r e = 0 := by
  obtain ⟨r1, o1, -, -⟩ := colW S h W t 0 0
  obtain ⟨r2, o2, n2, -⟩ := colW S h W t r1 r1
  obtain ⟨r3, o3, n3, n4⟩ := colW S h W t r1 r2
  have h1 := he r1 o1; have h2 := he r2 o2; have h3 := he r3 o3
  rw [pA_eq] at h1 h2 h3 ⊢
  have ne : ∀ r r' : ZMod (mm M), r ≠ r' → (r.val : ℝ) ≠ r'.val := fun r r' q e => q (ZMod.val_injective _ (Nat.cast_injective e))
  obtain ⟨a, b, d⟩ := quad0 (a := e 0 + e 1 * col N X t.val + e 2 * col N X t.val ^ 2) (ne _ _ n2.symm) (ne _ _ n3.symm) (ne _ _ n4.symm) h1 h2 h3
  rw [a, b, d]; ring

/-- the same for the rows -/
theorem row_zero (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) (r : ZMod (mm M)) (e : F5)
    (he : ∀ t, okW N M c X C k0 b0 H t r → (pbase N M c X C k0 b0 H).A t r e = 0) (t : ZMod (N + c + 100 + 1)) : (pbase N M c X C k0 b0 H).A t r e = 0 := by
  obtain ⟨t1, o1, -, -⟩ := rowW S h W r 0 0
  obtain ⟨t2, o2, n2, -⟩ := rowW S h W r t1 t1
  obtain ⟨t3, o3, n3, n4⟩ := rowW S h W r t1 t2
  have h1 := he t1 o1; have h2 := he t2 o2; have h3 := he t3 o3
  rw [pA_eq] at h1 h2 h3 ⊢
  have ne : ∀ t t' : ZMod (N + c + 100 + 1), t ≠ t' → col N X t.val ≠ col N X t'.val := fun t t' q e => q (col_injW S h e)
  obtain ⟨a, b, d⟩ := quad0 (a := e 0 + e 3 * (r.val : ℝ) + e 4 * (r.val : ℝ) ^ 2) (b := e 1) (d := e 2) (ne _ _ n2.symm) (ne _ _ n3.symm) (ne _ _ n4.symm)
    (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  rw [b, d]; linear_combination a

theorem Dom_mono {n m : ℕ} {κ : Type} {ok ok' : ZMod n → ZMod m → Prop} {rim rim' : κ → ZMod n → ZMod m → Prop} (h : ∀ k t r, rim k t r → ok' t r ∧ rim' k t r) {k : κ} {i : ZMod n} {j : ZMod m}
    (D : Dom ok rim k i j) : Dom ok' rim' k i j := by
  obtain ⟨-, ⟨a, b, c, d⟩, t, -, e, f, g⟩ := D
  exact ⟨⟨(h _ _ _ a).1, (h _ _ _ b).1, (h _ _ _ c).1, (h _ _ _ d).1⟩, ⟨(h _ _ _ a).2, (h _ _ _ b).2, (h _ _ _ c).2, (h _ _ _ d).2⟩, t, (h _ _ _ e).1, (h _ _ _ e).2, f, g⟩

theorem Three_mono {n m : ℕ} {κ : Type} {ok ok' : ZMod n → ZMod m → Prop} {rim rim' : κ → ZMod n → ZMod m → Prop} (h : ∀ k t r, rim k t r → ok' t r ∧ rim' k t r) {j : ZMod m}
    (D : Three ok rim j) : Three ok' rim' j := by
  obtain ⟨c1, c2, c3, i1, i2, i3, a, b, d, r⟩ := D
  exact ⟨c1, c2, c3, i1, i2, i3, Dom_mono h a, Dom_mono h b, Dom_mono h d, r⟩

/-- the facts (B2), (B3), (B4) of the base host with its window -/
theorem goodW (S : Sys0 N M X C) (h : X.card = c) {k0 b0 H : ℕ} (W : WinOk N M c X C k0 b0 H) : GoodK (pbase N M c X C k0 b0 H) := by
  have G := cgood (g := id) (sysJ S) h
  have R : ∀ k t r, (cbase N M c X C id).rim k t r → okW N M c X C k0 b0 H t r ∧ (pbase N M c X C k0 b0 H).rim k t r := fun k t r q => by
    have e : (EE N M c X C k).F (col N X t.val) (r.val : ℝ) = 0 := by rw [← pcap (k0 := k0) (b0 := b0) (H := H)]; exact q.1
    have o := rim_okW S h W k e
    exact ⟨o, q.1, o⟩
  refine
  { hn := G.hn
    hm := G.hm
    one := G.one
    av := G.av
    au := G.au
    four := G.four
    nonneg := fun t r o k => by rw [pcap]; exact o.1 k
    off := fun k => ?_
    row := rowW S h W
    col := colW S h W
    dom := ?_
    dom' := ?_
    conn := connW S h W
    kv := fun i e he => G.kv i e fun t r _ hi => col_zero S h W t e (fun r' o => he t r' o ((G.av t r' i).2.2 ((G.av t r i).2.1 hi))) r
    ku := fun i e he => G.ku i e fun t r _ hi => row_zero S h W r e (fun t' o => he t' r o ((G.au t' r i).2.2 ((G.au t r i).2.1 hi))) t
    kc := fun k e he => G.kc k e fun t r q => he t r (R k t r q).2 }
  · by_contra k'
    push Not at k'
    -- a cap that is 0 at all outer cells would determine every vector
    refine PT4.Dim.not_all_mult ((pbase N M c X C k0 b0 H).cap k) fun g => ?_
    have z : ∀ t r, (pbase N M c X C k0 b0 H).A t r ((pbase N M c X C k0 b0 H).cap k) = 0 := fun t r => col_zero S h W t _ (fun r' o => (k' t r' o).1) r
    have L := G.kv 0 ((pbase N M c X C k0 b0 H).cap k) fun t r _ _ => z t r
    obtain ⟨l, hl⟩ := L
    obtain ⟨t, o, t1, t2⟩ := rowW S h W 0 0 (0 + 1)
    have q := z t 0
    rw [hl] at q
    have q : l * (cbase N M c X C id).A t 0 ((cbase N M c X C id).v 0) = 0 := by rw [← smul_eq_mul, ← map_smul]; exact q
    have l0 := (mul_eq_zero.1 q).resolve_right fun q => ((G.av t 0 0).2.1 q).elim t1 t2
    -- the coefficient at X is positive
    exfalso
    have p : (pbase N M c X C k0 b0 H).cap k = 0 := by rw [hl, l0, zero_smul]
    have p2 : (EE N M c X C k).la = 0 := by simpa [pbase, Ell.vec] using congrFun p 2
    subst h
    have := (PT4.Cls.cap_pos S k).1
    rw [← PT4.Cls.EE_cap, p2] at this
    exact lt_irrefl _ this
  · obtain ⟨j0, h0⟩ := G.dom
    exact ⟨j0, fun j a b d => Three_mono R (h0 j a b d)⟩
  · obtain ⟨j0, h0⟩ := G.dom'
    exact ⟨j0, fun j a b d => Three_mono (fun k t r => R k r t) (h0 j a b d)⟩

end

end PaperM
