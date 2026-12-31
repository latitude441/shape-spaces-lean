/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Faces.Defs
public import Mathlib
public import Library.NumberFields.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

a system (SysW) that forces finitely many given algebraic columns and contains the chain of caps K_j = [a f_j(x-b), (z-k)(z-k-2h)], f_j(y) = al_j y + be_j y^2.
(1) `Rig S B`: the caps S force each column of B. The union of two such systems is one (`Rig.union`). For each algebraic number y there is one with y in B (`rigid`), so also for a finite set Y.
(2) Shift: if s is in B, the two chord caps {s+k, 0 | s, k}, {s+k, 1 | s, k+1} force the column s+k (lemma S; new columns are s+k and integers). So all y + k, y in Y, are forced, k a natural number as large as we like. Take k larger than all numbers of B + 1; then, if |y| > 1 for y in Y, no column that is not an integer is in (k-1,k+1).
(3) `place` moves all columns by one number T and puts the caps into disjoint blocks of rows: an arithmetic system with N1, M1. Put b = k + T; the columns b + y, y in Y, are there.
(4) Add the chain in the rows M1 + 1, .., M1 + 1 + 2h (M1 is the old bound). On all columns f_j >= 0, because x - b is 0 or has absolute value >= 1. So K_j > 0 in the rows <= M1, and the old caps are > 0 in the rows >= M1: the old caps keep their valid rim cells, so (I3), (I4) stay true for them, and (I4) needs only them.
(5) K_j is known from its valid rim cells (b, k), (b, k+2h), (b+y1, k+m1), (b+y2, k+m2): the last two are valid, because K_j is the smallest cap of the chain at y1, y2. The first two give e(b+y, z) = p y + r y^2 + e4 L(z), the last two give p = e4 a al_j, r = e4 a be_j.
(6) No two caps are proportional: two old caps because of the holes, an old cap and K_j because of the cell (b,k), K_i and K_j because (al_i, be_i) /= (al_j, be_j).

Notes on the statements. For each finite family (al_j, be_j) of pairs of real algebraic numbers with |al_j| + 1 <= be_j such that each j has a w in (-1,1) with al_j w + be_j smaller than all others. No cited theorem, no table.

=== STATEMENTS
* Rig, union, rig_all, shift_all, columns : There are a real number a > 0, natural numbers h > 0, b, k, N1, M1, n and a finite set X with 1 <= b, b + 1 <= N1, k + 2h < M1 and no number of X in [b-1, b+1], and a weak arithmetic system SysW N1 M1 X C whose caps are n ellipses and, for each j, the cap K_j = a f_j(x-b) + (z-k)(z-k-2h); the n other caps are positive at the two cells (b,k) and (b,k+2h).
-/

/-! # Face: system

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Face

/-! ## 1. Rigid systems of columns -/
/-- the caps S force each column of B -/
def Rig (S : List Fld.Ell) (B : Set ℝ) : Prop :=
  B.Finite ∧ (∀ w ∈ S, Fld.OK w B) ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Fld.Hyp S B A a → ∀ x ∈ B, a x = Fld.pt x

theorem Rig.union {S S' : List Fld.Ell} {B B' : Set ℝ} (h : Rig S B) (h' : Rig S' B') : Rig (S ++ S') (B ∪ B') := by
  refine ⟨h.1.union h'.1, fun w hw => ?_, fun A a H x hx => ?_⟩
  · rcases List.mem_append.1 hw with q | q
    · exact (h.2.1 w q).mono Set.subset_union_left
    · exact (h'.2.1 w q).mono Set.subset_union_right
  · rcases hx with q | q
    · exact h.2.2 A a (H.mono (List.subset_append_left _ _) Set.subset_union_left) x q
    · exact h'.2.2 A a (H.mono (List.subset_append_right _ _) Set.subset_union_right) x q

theorem rig_one {y : ℝ} (hy : IsAlgebraic ℚ y) : ∃ S B, Rig S B ∧ y ∈ B := by
  obtain ⟨p, hp, h0⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hy
  obtain ⟨S, B, f, ok, -, hB, rig⟩ := Fld.rigid (K := ⊤) (α := y) trivial hp h0
  exact ⟨S, B, ⟨f, ok, rig⟩, hB⟩

theorem rig_all (Y : Finset ℝ) (hY : ∀ y ∈ Y, IsAlgebraic ℚ y) : ∃ S B, Rig S B ∧ ∀ y ∈ Y, y ∈ B := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨[], ∅, ⟨Set.finite_empty, by simp, by simp⟩, by simp⟩
  | insert y Y _ ih =>
    obtain ⟨S, B, h1, h2⟩ := ih fun z hz => hY z (Finset.mem_insert_of_mem hz)
    obtain ⟨S', B', h1', h2'⟩ := rig_one (hY y (Finset.mem_insert_self _ _))
    refine ⟨S ++ S', B ∪ B', h1.union h1', fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Or.inr h2'
    · exact Or.inl (h2 z hz)

theorem Rig.shift {S : List Fld.Ell} {B : Set ℝ} (h : Rig S B) {s : ℝ} (hs : s ∈ B) (k : ℤ) :
    ∃ S' B', Rig S' B' ∧ B ⊆ B' ∧ s + k ∈ B' ∧ ∀ x ∈ B', x ∈ B ∨ x = s + k ∨ ∃ n : ℤ, x = n := by
  by_cases hi : ∃ n : ℤ, s = n
  · obtain ⟨n, rfl⟩ := hi
    refine ⟨S, B ∪ {(n : ℝ) + k}, ⟨h.1.union (Set.finite_singleton _), fun w hw => (h.2.1 w hw).mono Set.subset_union_left, fun A a H x hx => ?_⟩,
      Set.subset_union_left, Or.inr rfl, fun x hx => hx.imp id fun q => Or.inl q⟩
    rcases hx with q | q
    · exact h.2.2 A a (H.mono (fun _ q => q) Set.subset_union_left) x q
    · obtain rfl := Set.mem_singleton_iff.1 q
      have := H.2.2.1 (n + k) (by push_cast; exact H.1 (Or.inr rfl))
      push_cast at this; exact this
  by_cases hk : k = 0
  · subst hk
    exact ⟨S, B, h, fun _ q => q, by simpa using hs, fun x hx => Or.inl hx⟩
  have hs' : ∀ n : ℤ, s ≠ n := fun n hn => hi ⟨n, hn⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have ne : ∀ n : ℤ, s + k ≠ n := fun n hn => hs' (n - k) (by push_cast; linarith)
  obtain ⟨w1, n1, o1, p1⟩ := Fld.chord_ex (x := s + k) (y := ((0 : ℤ) : ℝ)) (u := s) (v := (k : ℝ)) (by push_cast; ring) (ne 0) (fun q => hk' (by linarith)) (ne k)
  obtain ⟨w2, n2, o2, p2⟩ := Fld.chord_ex (x := s + k) (y := ((1 : ℤ) : ℝ)) (u := s) (v := ((k + 1 : ℤ) : ℝ)) (by push_cast; ring) (ne 1) (fun q => hk' (by linarith)) (ne (k + 1))
  let B1 : Set ℝ := {s + k, ((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), (k : ℝ), ((k + 1 : ℤ) : ℝ), (n1 : ℝ), (n2 : ℝ)}
  have b1 : ({s + k, ((0 : ℤ) : ℝ), s, (k : ℝ), (n1 : ℝ)} : Set ℝ) ⊆ B ∪ B1 := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (by simp [B1])
    · exact Or.inr (by simp [B1])
    · exact Or.inl hs
    · exact Or.inr (by simp [B1])
    · exact Or.inr (by simp [B1])
  have b2 : ({s + k, ((1 : ℤ) : ℝ), s, ((k + 1 : ℤ) : ℝ), (n2 : ℝ)} : Set ℝ) ⊆ B ∪ B1 := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (by simp [B1])
    · exact Or.inr (by simp [B1])
    · exact Or.inl hs
    · exact Or.inr (by simp [B1])
    · exact Or.inr (by simp [B1])
  have cov : ∀ x ∈ B1, x = s + k ∨ ∃ n : ℤ, x = n := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | hx)
    · exact Or.inl rfl
    all_goals first
      | exact Or.inr ⟨_, rfl⟩
      | (obtain rfl := hx; exact Or.inr ⟨_, rfl⟩)
  refine ⟨S ++ [w1, w2], B ∪ B1, ⟨h.1.union (by simp [B1]), fun w hw => ?_, fun A a H x hx => ?_⟩, Set.subset_union_left, Or.inr (by simp [B1]),
    fun x hx => hx.imp id (cov x)⟩
  · rcases List.mem_append.1 hw with q | q
    · exact (h.2.1 w q).mono Set.subset_union_left
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at q
      rcases q with rfl | rfl
      · exact o1.mono b1
      · exact o2.mono b2
  · have as : a s = Fld.pt s := h.2.2 A a (H.mono (List.subset_append_left _ _) Set.subset_union_left) s hs
    have ai : ∀ n : ℤ, (n : ℝ) ∈ B1 → a n = Fld.pt n := fun n hn => H.2.2.1 n (H.1 (Or.inr hn))
    rcases hx with q | q
    · exact h.2.2 A a (H.mono (List.subset_append_left _ _) Set.subset_union_left) x q
    · rcases cov x q with rfl | ⟨n, rfl⟩
      · have q1 := p1 A a (b1.trans H.1) (H.2.2.2 w1 (by simp))
        have q2 := p2 A a (b2.trans H.1) (H.2.2.2 w2 (by simp))
        rw [ai 0 (by simp [B1]), as, ai k (by simp [B1])] at q1
        rw [ai 1 (by simp [B1]), as, ai (k + 1) (by simp [B1])] at q2
        exact Fld.lemS q1 q2 (hs' k) (hs' (k + 1)) (by norm_num) (by push_cast; ring) (by push_cast; ring)
      · exact ai n q

theorem Rig.shift_all {S : List Fld.Ell} {B : Set ℝ} (h : Rig S B) (Y : Finset ℝ) (hY : ∀ y ∈ Y, y ∈ B) (k : ℤ) :
    ∃ S' B', Rig S' B' ∧ B ⊆ B' ∧ (∀ y ∈ Y, y + k ∈ B') ∧ ∀ x ∈ B', x ∈ B ∨ (∃ y ∈ Y, x = y + k) ∨ ∃ n : ℤ, x = n := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨S, B, h, fun _ q => q, by simp, fun x hx => Or.inl hx⟩
  | insert y Y _ ih =>
    obtain ⟨S1, B1, h1, h2, h3, h4⟩ := ih fun z hz => hY z (Finset.mem_insert_of_mem hz)
    obtain ⟨S2, B2, g1, g2, g3, g4⟩ := h1.shift (h2 (hY y (Finset.mem_insert_self _ _))) k
    refine ⟨S2, B2, g1, h2.trans g2, fun z hz => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact g3
      · exact g2 (h3 z hz)
    · rcases g4 x hx with q | q | q
      · rcases h4 x q with q | ⟨z, hz, q⟩ | q
        · exact Or.inl q
        · exact Or.inr (Or.inl ⟨z, Finset.mem_insert_of_mem hz, q⟩)
        · exact Or.inr (Or.inr q)
      · exact Or.inr (Or.inl ⟨y, Finset.mem_insert_self _ _, q⟩)
      · exact Or.inr (Or.inr q)

open PT4.Arith

/-- (3): an arithmetic system with a column b such that all columns b + y, y in Y, are there, and no further column is in (b-1,b+1) -/
theorem columns (Y : Finset ℝ) (hY : ∀ y ∈ Y, IsAlgebraic ℚ y) (hY1 : ∀ y ∈ Y, 1 < y ∨ y < -1) :
    ∃ (b N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n → Ell), 1 ≤ b ∧ ArithSys N1 M1 X C ∧ (∀ y ∈ Y, 0 < y + b ∧ ((∀ k : ℤ, y ≠ k) → y + b ∈ X)) ∧
      ∀ x ∈ X, x < b - 1 ∨ b + 1 < x := by
  obtain ⟨S, B, h1, h2⟩ := rig_all Y hY
  obtain ⟨up, hup⟩ := h1.1.bddAbove
  obtain ⟨lo, hlo⟩ := h1.1.bddBelow
  obtain ⟨k, hk⟩ := exists_nat_gt (max (up + 1) (max (-lo) 1))
  have k1 : up + 1 < k := lt_of_le_of_lt (le_max_left _ _) hk
  have k2 : -lo < k := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk
  have k3 : (1 : ℝ) < k := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk
  obtain ⟨S', B', g1, -, g3, g4⟩ := h1.shift_all Y h2 k
  obtain ⟨T, N1, M1, n, X, C, -, -, hA, hX⟩ := Fld.place g1.1 g1.2.1 g1.2.2 0
  have k0 : 1 ≤ k := by exact_mod_cast k3.le
  refine ⟨k + T, N1, M1, n, X, _, by omega, of_Fld hA, fun y hy => ⟨?_, fun hi => ?_⟩, fun x hx => ?_⟩
  · have := hlo (h2 y hy)
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    push_cast; linarith
  · refine (hX _).2 ⟨y + ((k : ℤ) : ℝ), g3 y hy, fun j hj => hi (j - k) (by push_cast at *; linarith), by push_cast; ring⟩
  · obtain ⟨β, hβ, hi, rfl⟩ := (hX x).1 hx
    push_cast
    rcases g4 β hβ with q | ⟨y, hy, rfl⟩ | ⟨j, rfl⟩
    · have := hup q
      exact Or.inl (by linarith)
    · push_cast
      rcases hY1 y hy with q | q
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact absurd rfl (hi j)

theorem vec_F {w w' : Ell} {k : ℝ} (h : w'.vec = k • w.vec) (x z : ℝ) : w'.F x z = k * w.F x z := by
  have := (TL (pt x) (pt z)).map_smul k w.vec
  rw [TL_apply, TL_apply, T_vec, smul_eq_mul, ← h, T_vec] at this
  exact this

end PT4.Face
