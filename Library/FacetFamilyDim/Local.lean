/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Cap
public import Library.FacetEveryDimension.Local
public import Library.FacetEveryDimension.Whole
public import Library.FacetAllDim.Steep
public import Library.FacetEveryType.Local

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A form >= 0 on the regular window sees the height of one pin only (`loc1_m`).

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* pt_of, loc1_m : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. A form, not 0, that is >= 0 on the regular window is a positive multiple of a point (`pt_of`). For each such form there is one pin such that the sides and caps at which the form is 0 depend on the height of this pin only (`loc1_m`).
* mcol_in : a moving column of the pin j lies between u j and u j + 1
* col_int : The integer w is a column
* mv_btw : The neighbours of a moving column of j lie in [u j, u j + 1]
* cap_near : a cap of the pin j is 0 only near u j
* one_pos : a form >= 0 on the window is > 0 at the constant function 1
* core_dep : a vector of the window depends on the heights of its pins only
-/

/-! # Facet family dim: local

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (FF Ix one)

open PT4.Dim.Lay (slp lnk slp_sum)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG)

open PT4.Arith (side)

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ}

/-! ### the numbers -/
theorem num (P : Par d A W Δ B) : ∃ T : ℝ, 1 ≤ T ∧ 100 * T ≤ A.ka ∧ (Δ : ℝ) + 1 ≤ T ∧ (B : ℝ) + 1 ≤ T := by
  have S := P.sz ⟨0, by omega⟩
  have k := S.ka1.2.2.2.1
  have : (1 : ℝ) ≤ W := by exact_mod_cast P.W1
  have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  exact ⟨(Δ : ℝ) + W + B + 1, by linarith, by linarith, by linarith, by linarith⟩

/-- a moving column of the pin j lies between u j and u j + 1 -/
theorem mcol_in (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : ℝ} (hD : 0 < D ∧ D < Δ) (j : J) (i : Fin (r + 2)) (k : Fin 6) :
    (d.u j : ℝ) < mcol d A.ka A.ρ D j i k ∧ mcol d A.ka A.ρ D j i k < d.u j + 1 := by
  obtain ⟨a, b⟩ := mcol_bd P hD.1 hD.2 (s01 j) i k
  exact ⟨a, by linarith⟩

/-! ### the columns -/
theorem fw_at (D : J → ℝ) {t : ℕ} (h : t < nb) : fw d A D t = cval d A D (A.e ⟨t, h⟩) := dite_eq_left h

theorem fw_e (D : J → ℝ) (y) : fw d A D (A.e.symm y).val = cval d A D y := by rw [fw_at D (A.e.symm y).2]; simp

theorem fw_inc (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) : Inc1 nb (fw d A D) := fun a b ab hb => by
  rw [fw_at D (ab.trans hb), fw_at D hb]; exact P.mono D hD (show (⟨a, ab.trans hb⟩ : Fin nb) < ⟨b, hb⟩ from ab)

theorem fw_lt (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {a b : ℕ} (ha : a < nb) (_ : b < nb) (h : fw d A D a < fw d A D b) : a < b := by
  by_contra c
  rcases (not_lt.1 c).eq_or_lt with e | e
  · rw [e] at h; exact lt_irrefl _ h
  · exact lt_asymm h (fw_inc P hD b a e ha)

theorem nb3 (P : Par d A W Δ B) : 3 ≤ nb ∧ 3 ≤ 2 * A.hh + 1 := by
  obtain ⟨T, T1, Tk, -⟩ := num P
  have h1 : (10 : ℝ) * A.ka ≤ A.hh := by exact_mod_cast P.hh1
  have h2 : (1 : ℝ) ≤ A.hh := by linarith
  have h3 : 1 ≤ A.hh := by exact_mod_cast h2
  have c := Fintype.card_le_of_injective (fun i : Fin (2 * A.hh + 1) => A.e.symm (.inl i)) fun a b h => by simpa using h
  simp only [Fintype.card_fin] at c
  omega

/-- the integer w is a column -/
theorem col_int (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) {w : ℤ} (h : |w| ≤ A.hh) : ∃ s, s < nb ∧ fw d A D s = w := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨(A.e.symm (.inl ⟨(w + A.hh).toNat, by omega⟩)).val, Fin.is_lt _, ?_⟩
  rw [fw_e]
  show (((w + A.hh).toNat : ℕ) : ℝ) - A.hh = w
  have : (((w + A.hh).toNat : ℕ) : ℤ) = w + A.hh := Int.toNat_of_nonneg (by omega)
  have : (((w + A.hh).toNat : ℕ) : ℝ) = w + A.hh := by exact_mod_cast this
  rw [this]; ring

/-- the neighbours of a moving column of j lie in [u j, u j + 1] -/
theorem mv_btw (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {j : J} {s : ℕ} (h : Mv A j s) :
    (∃ a, a < s ∧ fw d A D a = d.u j) ∧ ∃ b, s < b ∧ b < nb ∧ fw d A D b = d.u j + 1 := by
  obtain ⟨hs, ⟨j', i, k⟩, e, rfl⟩ := h
  obtain ⟨m1, m2⟩ := mcol_in s01 P (hD j') j' i k
  have fs : fw d A D s = mcol d A.ka A.ρ (D j') j' i k := by rw [fw_at D hs, e]; rfl
  rw [← fs] at m1 m2
  obtain ⟨T, T1, Tk, -, TB⟩ := num P
  have h1 : (10 : ℝ) * A.ka ≤ A.hh := by exact_mod_cast P.hh1
  have h2 : (B : ℝ) + 1 ≤ A.hh := by linarith
  have h3 : B + 1 ≤ A.hh := by exact_mod_cast h2
  have bu := abs_le.1 (P.bu j')
  obtain ⟨a, ha, fa⟩ := col_int d A D (w := d.u j') (abs_le.2 ⟨by omega, by omega⟩)
  obtain ⟨b, hb, fb⟩ := col_int d A D (w := d.u j' + 1) (abs_le.2 ⟨by omega, by omega⟩)
  rw [Int.cast_add, Int.cast_one] at fb
  exact ⟨⟨a, fw_lt P hD ha hs (by rw [fa]; exact m1), fa⟩, b, fw_lt P hD hs hb (by rw [fb]; exact m2), hb, fb⟩

/-! ### the caps -/
/-- a cap of the pin j is 0 only near u j -/
theorem cap_near (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : ℝ} (hD : 0 < D ∧ D < Δ) {j : J} {i : Fin (r + 2)} {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (e : pnt p q τ (ycap d A.ka A.ρ D j i) = 0) : |p.1 - d.u j| < 1 := by
  by_contra c
  have := not_lt.1 c
  exact (ycap_far P hD.1 hD.2 (s01 j) i hτ hp hq (Or.inl (by linarith))).ne' e

/-! ### the point of a form -/
theorem pt_of (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} {φ : Dual ℝ (FF r)} (φ0 : φ ≠ 0) (hφ : ∀ i, 0 ≤ φ (wv d A D g i)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ), 0 < c ∧ φ = c • pnt p q τ ∧ p.1 ^ 2 ≤ p.2 ∧ q.1 ^ 2 ≤ q.2 ∧ (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) := by
  obtain ⟨n3, m3⟩ := nb3 P
  have : NeZero nb := ⟨by omega⟩
  have inc := fw_inc P hD
  have g1 : Inc1 (2 * A.hh + 1) (gw A) := fun a b ab _ => by unfold gw; have : (a : ℝ) < b := (by exact_mod_cast ab); linarith
  obtain ⟨c, p, q, τ, c0, e⟩ := nf (PT4.Fb.bare n3 m3 inc g1) φ0 hφ
  have nn : ∀ i, 0 ≤ vlst nb (2 * A.hh + 1) (fw d A D) (gw A) (fun e : Empty => e.elim) (wL d A D g) p q τ i := fun i => by
    have := hφ i
    rw [e, LinearMap.smul_apply, smul_eq_mul] at this
    rw [← pnt_vec (ok := fun _ _ => True)]
    exact nonneg_of_mul_nonneg_right this c0
  refine ⟨c, p, q, τ, c0, e, PT4.Fk.pg_sq inc n3 fun t ht => ?_, PT4.Fk.pg_sq g1 m3 fun t ht => ?_, fun l => ⟨nn (.p l), sub_nonneg.1 (nn (.q l))⟩⟩
  · have := nn (.v (t : ZMod nb))
    simpa only [vlst, ZMod.val_natCast_of_lt ht] using this
  · have := nn (.u (t : ZMod (2 * A.hh + 1)))
    simpa only [vlst, ZMod.val_natCast_of_lt ht] using this

/-- a form >= 0 on the window is > 0 at the constant function 1 -/
theorem one_pos (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} {φ : Dual ℝ (FF r)} (φ0 : φ ≠ 0) (hφ : ∀ i, 0 ≤ φ (wv d A D g i)) : 0 < φ (one, 0) := by
  obtain ⟨c, p, q, τ, c0, rfl, -⟩ := pt_of P hD φ0 hφ
  rw [LinearMap.smul_apply, pnt_one, smul_eq_mul, mul_one]; exact c0

/-! ### one pin -/
theorem near (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r} {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1)
    {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} {j : J} (hk : Tch k j) (e : pnt p q τ (wv d A D g k) = 0) : (d.u j : ℝ) - 1 ≤ p.1 ∧ p.1 ≤ d.u j + 1 := by
  have inc := fw_inc P hD
  have n3 := (nb3 P).1
  have : NeZero nb := ⟨by omega⟩
  rw [wv, pnt_vec] at e
  rcases k with t | t | c | l | l | (⟨j', i⟩ | l) | c
  · have tl := ZMod.val_lt t
    have e : sv nb (fw d A D) t.val p = 0 := e
    rcases hk with h | ⟨ht, h⟩ | ⟨ht, h⟩
    · obtain ⟨⟨a, a1, a2⟩, b, b1, b2, b3⟩ := mv_btw s01 P hD h
      obtain ⟨h1, h2⟩ := PT4.Pb.side_btw inc hp (by omega) e
      have := inc_le inc a1.le tl
      have := inc_le inc (show t.val + 1 ≤ b from b1) b2
      constructor <;> linarith
    · obtain ⟨⟨a, a1, a2⟩, b, b1, b2, b3⟩ := mv_btw s01 P hD h
      obtain ⟨h1, h2⟩ := PT4.Pb.side_btw inc hp ht e
      have := inc_le inc (show a ≤ t.val by omega) tl
      have := inc_le inc b1.le b2
      constructor <;> linarith
    · obtain ⟨⟨a, a1, -⟩, -⟩ := mv_btw s01 P hD h
      omega
  · exact hk.elim
  · exact c.elim
  · exact hk.elim
  · exact hk.elim
  · have hk : j' = j := hk
    subst hk
    have := abs_lt.1 (cap_near s01 P (hD j') hp hq hτ e)
    constructor <;> linarith
  · exact hk.elim
  · exact hk.elim

theorem fw_dep {D D' : J → ℝ} {s : ℕ} (h : ∀ j, Mv A j s → D j = D' j) : fw d A D s = fw d A D' s := by
  unfold fw
  split_ifs with hs
  · rcases hx : A.e ⟨s, hs⟩ with i | x
    · rfl
    · show mcol _ _ _ _ _ _ _ = mcol _ _ _ _ _ _ _
      rw [h x.1 ⟨hs, x, hx, rfl⟩]
  · rfl

/-- a vector of the window depends on the heights of its pins only -/
theorem core_dep {D D' : J → ℝ} {g g' : C → FF r} {k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C)} (hk : ¬ IsG k) (h : ∀ j, Tch k j → D j = D' j) : wv d A D g k = wv d A D' g' k := by
  rcases k with t | t | c | l | l | (⟨j', i⟩ | l) | c
  · have es : side nb (fw d A D) t.val = side nb (fw d A D') t.val := by
      have e1 : fw d A D t.val = fw d A D' t.val := fw_dep fun j hj => h j (.inl hj)
      unfold side
      by_cases ht : t.val + 1 < nb
      · have e2 : fw d A D (t.val + 1) = fw d A D' (t.val + 1) := fw_dep fun j hj => h j (.inr (.inl ⟨ht, hj⟩))
        simp only [ht, ite_true, e1, e2]
      · have e2 : fw d A D 0 = fw d A D' 0 := fw_dep fun j hj => h j (.inr (.inr ⟨ht, hj⟩))
        simp only [ht, ite_false, e1, e2]
    show ((![side nb (fw d A D) t.val 0, side nb (fw d A D) t.val 1, side nb (fw d A D) t.val 2, 0, 0] : Fin 5 → ℝ), (0 : Fin r → ℝ)) = (![_, _, _, 0, 0], 0)
    rw [es]
  · rfl
  · exact c.elim
  · rfl
  · rfl
  · show ycap d A.ka A.ρ (D j') j' i = ycap d A.ka A.ρ (D' j') j' i
    rw [h j' rfl]
  · rfl
  · exact absurd trivial hk

/-- ONE PIN IS SEEN -/
theorem loc1_m [Nonempty J] (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {D : J → ℝ} (hD : Hts Δ D) {g : C → FF r}
    {φ : Dual ℝ (FF r)} (φ0 : φ ≠ 0) (hφ : ∀ i, 0 ≤ φ (wv d A D g i)) :
    ∃ j0 : J, ∀ k : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C), ¬ IsG k → φ (wv d A D g k) = 0 → ∀ (D' D'' : J → ℝ) (g' g'' : C → FF r), D' j0 = D'' j0 → wv d A D' g' k = wv d A D'' g'' k := by
  obtain ⟨c, p, q, τ, c0, rfl, hp, hq, hτ⟩ := pt_of P hD φ0 hφ
  have z : ∀ {k}, (c • pnt p q τ) (wv d A D g k) = 0 → pnt p q τ (wv d A D g k) = 0 := fun h => by
    rw [LinearMap.smul_apply, smul_eq_mul] at h; exact (mul_eq_zero.1 h).resolve_left c0.ne'
  by_cases hex : ∃ k j, Tch k j ∧ (c • pnt p q τ) (wv d A D g k) = 0
  · obtain ⟨k0, j0, h1, h2⟩ := hex
    refine ⟨j0, fun k hk e D' D'' g' g'' h => core_dep hk fun j hj => ?_⟩
    have a := near s01 P hD hp hq hτ h1 (z h2)
    have b := near s01 P hD hp hq hτ hj (z e)
    have : j = j0 := by
      by_contra ne
      have s := sep j j0 ne
      have h3 : |(d.u j : ℝ) - d.u j0| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h4 : |d.u j - d.u j0| ≤ 2 := by exact_mod_cast h3
      omega
    rw [this]; exact h
  · exact ⟨Classical.arbitrary J, fun k hk e D' D'' g' g'' h => core_dep hk fun j hj => absurd ⟨k, j, hj, e⟩ hex⟩

end PT4.Fdm.W
