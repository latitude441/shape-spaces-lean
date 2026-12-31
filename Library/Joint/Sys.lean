/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Joint.Layout
public import Library.Classes.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE JOIN of a system A with disjoint holes (`Sys0`, several solutions) and a weak system B (`SysJ`, holes may overlap) that is shifted far to the right and up. The join is a weak system; its first columns are those of A, its later columns do not depend on A.
Shift: the cap w goes to w(x-T1, z-T2). Each cap of B is <= 0 only in a bounded set and there are finitely many, so for large T1, T2 all shifted caps are > 0 at x <= N1+200 and at z <= M1+200. No two caps are proportional: a cap of A has a hole cell, and there the caps of B are > 0; two caps of A have disjoint holes; two caps of B are not proportional before the shift. (I3): a zero cell of a cap of A is in no hole of A (disjoint holes) and in no hole of B, so it is a valid cell; a valid zero cell of a cap of B stays valid, because the caps of A are > 0 at x >= N1. Columns: the number of a column is the number of columns on its left. On the left of N1+100 the join has the columns of A only. For a column x >= N1 all of X is on its left, so its number depends on the number of elements of X only.

Notes on the statements. No cited theorem, no table.

=== STATEMENTS
* sh, Big, big_exists, XJ, CJ, col_left, col_right : A cell is a pair (x,z), x in {0,..,N1} or in a finite set X of further columns (numbers between 0 and N1 that are no integers), z in {0,..,M1}; it stands for the point (x, x^2, z, z^2) of R^4. A cap is a function la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0; its hole is the set where it is negative. The host construction adds 100 columns, 100 rows and nine kinds of integer caps and gives a 4-polytope `pol`; its vertices are the sides of the two polygons with vertices on the parabola and all caps. A cell is valid if no cap is negative there.
* col_ge : The columns from N1 on have a number >= N1
* col_le : The first columns have a number <= N1+q
* xi_J : The codes of the columns of two joins are equal if those of the two systems A are equal
-/

/-! # Joint: sys

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

open PT4.Cls (Sys0)

namespace PT4.Face.J

/-! ## 1. Shifted caps -/
/-- the cap w moved by T1 columns and T2 rows -/
noncomputable def sh (T1 T2 : ℕ) (w : Ell) : Ell := ⟨w.la, w.mu, w.rho, w.c + T1, w.d + T2⟩

theorem sh_F (T1 T2 : ℕ) (w : Ell) (x z : ℝ) : (sh T1 T2 w).F x z = w.F (x - T1) (z - T2) := by
  simp only [sh, Ell.F]; ring

/-- THE SHIFT IS LARGE -/
structure Big {β : Type} (N1 M1 T1 T2 : ℕ) (B : β → Ell) : Prop where
  h1 : N1 + 200 ≤ T1
  h2 : M1 + 200 ≤ T2
  far : ∀ j, ∀ x z : ℝ, x ≤ ((N1 + 200 : ℕ) : ℝ) ∨ z ≤ ((M1 + 200 : ℕ) : ℝ) → 0 < (sh T1 T2 (B j)).F x z

theorem big_exists {β : Type} [Finite β] (B : β → Ell) (hB : ∀ j, 0 < (B j).la ∧ 0 < (B j).mu) (N1 M1 : ℕ) : ∃ T1 T2 : ℕ, Big N1 M1 T1 T2 B := by
  have bd : ∀ g : β → ℝ, ∃ T : ℕ, ∀ j, g j ≤ T := by
    intro g
    obtain ⟨M, hM⟩ := (Set.finite_range g).bddAbove
    obtain ⟨T, hT⟩ := exists_nat_ge M
    exact ⟨T, fun j => (hM ⟨j, rfl⟩).trans hT⟩
  obtain ⟨t1, h1⟩ := bd fun j => 1 + |(B j).rho| / (B j).la - (B j).c
  obtain ⟨t2, h2⟩ := bd fun j => 1 + |(B j).rho| / (B j).mu - (B j).d
  have key : ∀ l r u : ℝ, 0 < l → 1 + |r| / l ≤ u → r < l * u ^ 2 := by
    intro l r u hl hu
    have q : 0 ≤ |r| / l := by positivity
    have u1 : 1 ≤ u := by linarith
    have u2 : u ≤ u ^ 2 := by nlinarith
    have e : l * (|r| / l) = |r| := by field_simp
    have a := le_abs_self r
    have b := mul_le_mul_of_nonneg_left (hu.trans u2) hl.le
    rw [mul_add, e] at b
    linarith
  refine ⟨N1 + 200 + t1, M1 + 200 + t2, by omega, by omega, fun j x z h => ?_⟩
  obtain ⟨pl, pm⟩ := hB j
  rw [sh_F]
  simp only [Ell.F]
  rcases h with h | h
  · have a := key (B j).la (B j).rho ((B j).c - (x - ((N1 + 200 + t1 : ℕ) : ℝ))) pl (by have := h1 j; push_cast at h ⊢; linarith)
    have b := mul_nonneg pm.le (sq_nonneg (z - ((M1 + 200 + t2 : ℕ) : ℝ) - (B j).d))
    have e : (x - ((N1 + 200 + t1 : ℕ) : ℝ) - (B j).c) ^ 2 = ((B j).c - (x - ((N1 + 200 + t1 : ℕ) : ℝ))) ^ 2 := by ring
    rw [e]; linarith
  · have a := key (B j).mu (B j).rho ((B j).d - (z - ((M1 + 200 + t2 : ℕ) : ℝ))) pm (by have := h2 j; push_cast at h ⊢; linarith)
    have b := mul_nonneg pl.le (sq_nonneg (x - ((N1 + 200 + t1 : ℕ) : ℝ) - (B j).c))
    have e : (z - ((M1 + 200 + t2 : ℕ) : ℝ) - (B j).d) ^ 2 = ((B j).d - (z - ((M1 + 200 + t2 : ℕ) : ℝ))) ^ 2 := by ring
    rw [e]; linarith

/-! ## 2. The join -/
/-- the further columns of the join -/
noncomputable def XJ (T1 : ℕ) (X XB : Finset ℝ) : Finset ℝ := X ∪ XB.image fun x => x + (T1 : ℝ)

/-- the caps of the join -/
noncomputable def CJ {ι β : Type} (T1 T2 : ℕ) (A : ι → Ell) (B : β → Ell) : ι ⊕ β → Ell := Sum.elim A fun j => sh T1 T2 (B j)

section

variable {ι β : Type} {N1 M1 NB MB T1 T2 : ℕ} {X X' XB : Finset ℝ} {A : ι → Ell} {B : β → Ell}

theorem good_XJ (hX : Good N1 X) (hB : Good NB XB) (h : N1 ≤ T1) : Good (T1 + NB) (XJ T1 X XB) := by
  intro x hx
  have hT : (N1 : ℝ) ≤ T1 := by exact_mod_cast h
  rcases Finset.mem_union.1 hx with h' | h'
  · obtain ⟨a, b, c⟩ := hX x h'
    have : (0 : ℝ) ≤ NB := Nat.cast_nonneg _
    exact ⟨a, by push_cast; linarith, c⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h'
    obtain ⟨a, b, c⟩ := hB y hy
    have : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    exact ⟨by linarith, by push_cast; linarith, fun k e => c (k - T1) (by push_cast; linarith)⟩

theorem card_XJ (hX : Good N1 X) (hB : Good NB XB) (h : N1 ≤ T1) : (XJ T1 X XB).card = X.card + XB.card := by
  have hT : (N1 : ℝ) ≤ T1 := by exact_mod_cast h
  unfold XJ
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective _)]
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
  have := (hX _ h1).2.1; have := (hB y hy).1
  linarith

theorem cols_le (hX : Good N1 X) {N : ℕ} (hN : N1 ≤ N) {x : ℝ} (h : x ∈ Cols N X) : 0 ≤ x ∧ x ≤ N := by
  rcases h with k | ⟨k, hk, rfl⟩
  · have a := hX x k
    have : (N1 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨a.1.le, by linarith [a.2.1]⟩
  · exact ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩

/-! ## 3. The columns of the join -/
theorem count {N : ℕ} (hX : Good N X) {t : ℕ} (ht : t < nn N X) : ((colSet N X).filter fun y => y < col N X t).card = t := by
  have e : (colSet N X).filter (fun y => y < col N X t) = (Finset.range t).image (col N X) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, rfl⟩ := col_surj hX (mem_colSet.1 h1)
      exact ⟨s, (col_lt_iff hX hs ht).1 h2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_colSet.2 (col_mem hX (hs.trans ht)), col_mono hX hs ht⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  have ha' : a < t := by simpa using ha
  have hb' : b < t := by simpa using hb
  exact col_inj hX (ha'.trans ht) (hb'.trans ht) h

theorem col_of {N : ℕ} (hX : Good N X) {x : ℝ} (hx : x ∈ colSet N X) {t : ℕ} (h : ((colSet N X).filter fun y => y < x).card = t) : t < nn N X ∧ col N X t = x := by
  obtain ⟨s, hs, rfl⟩ := col_surj hX (mem_colSet.1 hx)
  rw [count hX hs] at h; subst h; exact ⟨hs, rfl⟩

/-- the first columns of the join are the columns of A -/
theorem col_left (hX : Good N1 X) (hB : Good NB XB) (h : N1 + 200 ≤ T1) {t : ℕ} (ht : t < nn N1 X) : col (T1 + NB) (XJ T1 X XB) t = col N1 X t := by
  have gJ := good_XJ hX hB (by omega : N1 ≤ T1)
  have hT : (N1 : ℝ) + 200 ≤ T1 := by exact_mod_cast h
  have m := col_mem hX ht
  have b := (cols_le hX (by omega : N1 ≤ N1 + 100) m).2
  push_cast at b
  refine (col_of gJ ?_ ?_).2
  · rcases m with k | ⟨k, hk, e⟩
    · exact mem_colSet.2 (Or.inl (Finset.mem_union_left _ k))
    · exact mem_colSet.2 (Or.inr ⟨k, by omega, e⟩)
  · refine Eq.trans ?_ (count hX ht)
    congr 1
    ext y
    simp only [Finset.mem_filter, and_congr_left_iff]
    intro hy
    rw [mem_colSet, mem_colSet]
    constructor
    · rintro (k | ⟨k, hk, rfl⟩)
      · rcases Finset.mem_union.1 k with k | k
        · exact Or.inl k
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 k
          have := (hB u hu).1; exfalso; linarith
      · refine Or.inr ⟨k, ?_, rfl⟩
        have : (k : ℝ) < ((N1 + 100 : ℕ) : ℝ) := by push_cast; linarith
        exact (Nat.cast_lt.1 this).le
    · rintro (k | ⟨k, hk, rfl⟩)
      · exact Or.inl (Finset.mem_union_left _ k)
      · exact Or.inr ⟨k, by omega, rfl⟩

/-- the columns from N1 on have a number >= N1 -/
theorem col_ge (hX : Good N1 X) (hB : Good NB XB) (h : N1 + 200 ≤ T1) {t : ℕ} (h1 : N1 + X.card ≤ t) (ht : t < nn (T1 + NB) (XJ T1 X XB)) : (N1 : ℝ) ≤ col (T1 + NB) (XJ T1 X XB) t := by
  have gJ := good_XJ hX hB (by omega : N1 ≤ T1)
  have e := col_left hX hB h (t := N1 + X.card) (by simp only [nn]; omega)
  have e0 := col_big hX 0 (by omega)
  rw [add_zero] at e0
  rw [e0] at e
  rcases h1.eq_or_lt with q | q
  · rw [← q, e]; simp
  · have := col_mono gJ q ht; rw [e] at this; push_cast at this; linarith

/-- the first columns have a number <= N1+q -/
theorem col_le (hX : Good N1 X) (hB : Good NB XB) (h : N1 + 200 ≤ T1) {t q : ℕ} (hq : q ≤ 100) (h1 : t ≤ N1 + X.card + q) : col (T1 + NB) (XJ T1 X XB) t ≤ (N1 : ℝ) + q := by
  rw [col_left hX hB h (by simp only [nn]; omega), ← col_big hX q hq]
  rcases h1.eq_or_lt with k | k
  · rw [k]
  · exact (col_mono hX k (by simp only [nn]; omega)).le

/-- the columns from N1 on do not depend on X -/
theorem col_right (hX : Good N1 X) (hX' : Good N1 X') (hB : Good NB XB) (h : N1 + 200 ≤ T1) (hc : X'.card = X.card) {t : ℕ} (h1 : N1 + X.card ≤ t) (ht : t < nn (T1 + NB) (XJ T1 X XB)) :
    col (T1 + NB) (XJ T1 X' XB) t = col (T1 + NB) (XJ T1 X XB) t := by
  have gJ := good_XJ hX hB (by omega : N1 ≤ T1)
  have gJ' := good_XJ hX' hB (by omega : N1 ≤ T1)
  have hT : (N1 : ℝ) + 200 ≤ T1 := by exact_mod_cast h
  have big := col_ge hX hB h h1 ht
  have m := col_mem gJ ht
  have cnt := count gJ ht
  generalize col (T1 + NB) (XJ T1 X XB) t = x at big m cnt
  have R : ∀ Y : Finset ℝ, Good N1 Y → ((colSet (T1 + NB) (XJ T1 Y XB)).filter fun y => y < x).card = Y.card + ((colSet (T1 + NB) (XB.image fun x => x + (T1 : ℝ))).filter fun y => y < x).card := by
    intro Y hY
    have e : (colSet (T1 + NB) (XJ T1 Y XB)).filter (fun y => y < x) = Y ∪ (colSet (T1 + NB) (XB.image fun x => x + (T1 : ℝ))).filter fun y => y < x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, mem_colSet, Cols, Set.mem_ofPred_eq, XJ]
      constructor
      · rintro ⟨(k | k) | k, k'⟩
        · exact Or.inl k
        · exact Or.inr ⟨Or.inl k, k'⟩
        · exact Or.inr ⟨Or.inr k, k'⟩
      · rintro (k | ⟨k | k, k'⟩)
        · exact ⟨Or.inl (Or.inl k), by linarith [(hY y k).2.1]⟩
        · exact ⟨Or.inl (Or.inr k), k'⟩
        · exact ⟨Or.inr k, k'⟩
    rw [e, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro y k1 k2
    rcases mem_colSet.1 (Finset.mem_filter.1 k2).1 with k | ⟨k, -, e⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 k
      have := (hB u hu).1; have := (hY _ k1).2.1; linarith
    · exact (hY y k1).2.2 k (by rw [e]; norm_cast)
  refine (col_of gJ' ?_ ?_).2
  · rcases m with k | k
    · rcases Finset.mem_union.1 k with k | k
      · exact absurd (hX x k).2.1 (not_lt.2 big)
      · exact mem_colSet.2 (Or.inl (Finset.mem_union_right _ k))
    · exact mem_colSet.2 (Or.inr k)
  · rw [R X' hX', hc, ← R X hX, cnt]

/-- the codes of the columns of two joins are equal if those of the two systems A are equal -/
theorem xi_J (hX : Good N1 X) (hX' : Good N1 X') (hB : Good NB XB) (h : N1 + 200 ≤ T1) (hc : X'.card = X.card) (hx : ∀ t, t < nn N1 X → xi (col N1 X t) = xi (col N1 X' t)) {t : ℕ} (ht : t < nn (T1 + NB) (XJ T1 X XB)) :
    xi (col (T1 + NB) (XJ T1 X XB) t) = xi (col (T1 + NB) (XJ T1 X' XB) t) := by
  rcases Nat.lt_or_ge t (N1 + X.card) with k | k
  · rw [col_left hX hB h (by simp only [nn]; omega), col_left hX' hB h (by simp only [nn]; omega)]
    exact hx t (by simp only [nn]; omega)
  · rw [col_right hX hX' hB h hc k ht]

end

end PT4.Face.J
