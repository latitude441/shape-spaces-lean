/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The host with a window, with two further clauses.

As in the text. New: (1) the numbers of a finite set Xi of algebraic numbers are put in the list of the columns that the theorem `columns` gives, so x + b is a column for x in Xi. (2) The proof of condition (I4) in the text uses the hypothesis only for the caps C (.inl i) and only at cells with z <= M0 of the old system; so it proves the stronger last clause, in which the caps D_i do not occur but for the validity of the cells.

2. BASE WITH A WINDOW. The window theorem is used with a GHOST CAP x^2 + z^2 - (2q+2)^2, moved to the centre of the window. OK = the cells valid for the system with the ghost cap; so OK avoids the window. The ghost cap is not a vector of the base. (B3) holds without it, because condition (I4) holds from the other caps alone.

Notes on the statements. The last clause is (I4) with the caps D_i forgotten.

=== STATEMENTS
* windowX : The statement of the theorem `PT4.Lock.window` with two further clauses. Given finitely many ellipses D_i with positive coefficients at x^2 and z^2, each with a finite set S_i of points (x algebraic, z an integer) at which D_i is 0 and all D_j are >= 0, which determine D_i up to a factor among the combinations of 1, x, x^2, z, z^2, no two D_i proportional, and a finite set Xi of algebraic numbers and a number q: there is a system `SysW` of columns and caps C that contains the D_i, shifted by (b,k), with b, k and the distance to the ends at least q. New: (1) x + b is a column for each x in Xi. (2) The caps of the system other than the D_i already fix all columns, from the cells at which no cap is negative.
-/

/-! # Facet all dim: winx

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim

open PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply

open PT4.Lock (shift shift_F ell_bound)

/-- new: the prescribed further columns `Xi`, and the last clause, which says that the caps `C (.inl i)` ALONE
fix the columns of X, from the cells at which no cap of C is negative) -/
theorem windowX {I : Type} [Finite I] (D : I → Ell) (hell : ∀ i, 0 < (D i).la ∧ 0 < (D i).mu) (S : I → Finset (ℝ × ℤ)) (hne : ∀ i, (S i).Nonempty)
    (halg : ∀ i, ∀ p ∈ S i, IsAlgebraic ℚ p.1) (hS : ∀ i, ∀ p ∈ S i, (D i).F p.1 p.2 = 0 ∧ ∀ j, 0 ≤ (D j).F p.1 p.2)
    (hker : ∀ i, ∀ e : Fin 5 → ℝ, (∀ p ∈ S i, e 0 + e 1 * p.1 + e 2 * p.1 ^ 2 + e 3 * p.2 + e 4 * (p.2 : ℝ) ^ 2 = 0) →
      ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (D i).F x z)
    (hprop : ∀ i j, ∀ k : ℝ, (∀ x z, (D j).F x z = k * (D i).F x z) → i = j) (Xi : Finset ℝ) (hXi : ∀ x ∈ Xi, IsAlgebraic ℚ x) (q : ℕ) :
    ∃ (b k N1 M1 n : ℕ) (X : Finset ℝ) (C : Fin n ⊕ I → Ell), SysW N1 M1 X C ∧ q ≤ b ∧ q ≤ k ∧ 2 * b + q ≤ N1 ∧ 2 * k + q ≤ M1 ∧
      (∀ i, C (.inr i) = shift (D i) b k) ∧ (∀ i x z, (k : ℝ) - q ≤ z → 0 < (C (.inl i)).F x z) ∧ (∀ x ∈ Xi, x + b ∈ Cols N1 X) ∧
      ∀ a : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → Set.InjOn a (Cols N1 X) →
        (∀ i : Fin n, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C (.inl i)).F x z = 0 → (∀ j, 0 ≤ (C j).F x z) → aff f (a x) + aff g (pt z) = 0) ∧
          ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (∀ j, 0 ≤ (C j).F x z) → 0 < (C (.inl i)).F x z → 0 < aff f (a x) + aff g (pt z)) →
        ∀ x ∈ X, a x = pt x := by
  classical
  have := Fintype.ofFinite I
  -- the bound R
  obtain ⟨R, R1, R2, R3⟩ : ∃ R : ℕ, (∀ i, ∀ x z : ℝ, (R : ℝ) ≤ |x| ∨ (R : ℝ) ≤ |z| → 0 < (D i).F x z) ∧ (∀ i, ∀ p ∈ S i, |p.1| ≤ R ∧ |p.2| ≤ (R : ℤ)) ∧
      ∀ x ∈ Xi, |x| ≤ R := by
    choose r hr using fun i => ell_bound (D i) (hell i).1 (hell i).2
    obtain ⟨u, hu⟩ := (Set.finite_range r).bddAbove
    have f1 : (⋃ i, ((fun p : ℝ × ℤ => |p.1|) '' (S i : Set (ℝ × ℤ)))).Finite := Set.finite_iUnion fun i => (S i).finite_toSet.image _
    have f2 : (⋃ i, ((fun p : ℝ × ℤ => |(p.2 : ℝ)|) '' (S i : Set (ℝ × ℤ)))).Finite := Set.finite_iUnion fun i => (S i).finite_toSet.image _
    obtain ⟨u1, hu1⟩ := f1.bddAbove
    obtain ⟨u2, hu2⟩ := f2.bddAbove
    obtain ⟨u3, hu3⟩ := (Xi.finite_toSet.image fun x : ℝ => |x|).bddAbove
    obtain ⟨R', hR'⟩ := exists_nat_ge (max u3 (max u (max u1 u2)))
    obtain ⟨R, hR0⟩ : ∃ R : ℕ, R = R' := ⟨R', rfl⟩
    rw [← hR0] at hR'
    have hR := (le_max_right _ _).trans hR'
    refine ⟨R, fun i x z h => hr i x z ?_, fun i p hp => ⟨?_, ?_⟩, fun x hx => (hu3 ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans hR')⟩
    · have := (hu ⟨i, rfl⟩).trans ((le_max_left _ _).trans hR)
      exact h.imp this.trans this.trans
    · exact (hu1 (Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
    · have : |(p.2 : ℝ)| ≤ R := (hu2 (Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
      exact_mod_cast this
  let Q : ℕ := R + q + 2
  have Qr : (Q : ℝ) = R + q + 2 := by simp only [Q]; push_cast; ring
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  let Y0 : Finset ℝ := Finset.univ.biUnion fun i => (S i).image fun p => p.1 + Q
  let Y : Finset ℝ := Y0 ∪ Xi.image fun x => x + Q
  have mY : ∀ y, y ∈ Y0 ↔ ∃ i, ∃ p ∈ S i, p.1 + Q = y := by
    intro y; simp only [Y0, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  obtain ⟨b0, N0, M0, n, X, C, hb0, hA, hXY, -⟩ := columns Y
    (fun y hy => by
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨i, p, hp, rfl⟩ := (mY y).1 hy
        exact (halg i p hp).add (isAlgebraic_natCast Q)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (hXi x hx).add (isAlgebraic_natCast Q))
    (fun y hy => by
      rcases Finset.mem_union.1 hy with hy | hy
      swap
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have := (abs_le.1 (R3 x hx)).1
        exact Or.inl (by rw [Qr]; linarith)
      obtain ⟨i, p, hp, rfl⟩ := (mY y).1 hy
      have := (abs_le.1 (R2 i p hp).1).1
      exact Or.inl (by rw [Qr]; linarith))
  let b : ℕ := b0 + Q
  let k : ℕ := M0 + R + q + 1
  let N1 : ℕ := N0 + 2 * b + R + q + 1
  let M1 : ℕ := M0 + 2 * k + R + q + 1
  let E : Fin n ⊕ I → Ell := Sum.elim C fun i => shift (D i) b k
  have br : (b : ℝ) = b0 + Q := by simp only [b]; push_cast; ring
  have kr : (k : ℝ) = M0 + R + q + 1 := by simp only [k]; push_cast; ring
  have N1r : (N1 : ℝ) = N0 + 2 * b + R + q + 1 := by simp only [N1]; push_cast; ring
  have M1r : (M1 : ℝ) = M0 + 2 * k + R + q + 1 := by simp only [M1]; push_cast; ring
  have c0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
  have c4 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c5 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have oldpos : ∀ i x z, (M0 : ℝ) ≤ z → 0 < (C i).F x z := fun i x z hz => hA.I1 i x z (Or.inr hz)
  have newpos : ∀ i x z, z ≤ (M0 : ℝ) → 0 < (shift (D i) b k).F x z := by
    intro i x z hz
    rw [shift_F]
    refine R1 i _ _ (Or.inr ?_)
    rw [abs_of_nonpos (by linarith)]; linarith
  have sub : ∀ x ∈ Cols N0 X, x ∈ Cols N1 X := by
    rintro x (hx | ⟨m, hm, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨m, by simp only [N1]; omega, rfl⟩
  -- the zero cells of the old caps are valid
  have oldv : ∀ i, ∀ x ∈ Cols N0 X, ∀ z : ℕ, z ≤ M0 → (C i).F x z = 0 → ∀ j, 0 ≤ (E j).F x z := by
    intro i x hx z hz hF j
    rcases j with j | j
    · show 0 ≤ (C j).F x z
      by_contra h
      by_cases hij : j = i
      · rw [hij, hF] at h; exact h le_rfl
      · have := hA.I2 j i hij x hx z hz (not_le.1 h)
        rw [hF] at this; exact lt_irrefl _ this
    · exact (newpos j x z (by exact_mod_cast hz)).le
  -- the columns of the window
  have colX : ∀ x : ℝ, |x| ≤ R → x + Q ∈ Y → x + b ∈ Cols N1 X := by
    intro x a1 hx
    have a3 := abs_le.1 a1
    obtain ⟨u1, u2⟩ := hXY (x + Q) hx
    by_cases hi : ∀ m : ℤ, x + Q ≠ m
    · have := u2 hi
      rw [show x + (b : ℝ) = x + Q + b0 by rw [br]; ring]
      exact Or.inl this
    · push Not at hi
      obtain ⟨m, hm⟩ := hi
      have r1 : (0 : ℤ) < m + b0 := by have : (0 : ℝ) < m + b0 := by rw [← hm]; exact u1
                                       exact_mod_cast this
      have r2 : (m : ℝ) + b0 ≤ N1 := by rw [← hm, N1r, br]; have : (0 : ℝ) ≤ b0 := Nat.cast_nonneg _; linarith
      have r2' : m + b0 ≤ (N1 : ℤ) := by exact_mod_cast r2
      refine Or.inr ⟨(m + b0).toNat, by omega, ?_⟩
      have : (((m + b0).toNat : ℤ) : ℝ) = ((m + b0 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg r1.le]
      push_cast at this
      rw [br, this, ← hm]; ring
  -- the cells of the window
  have cellW : ∀ i, ∀ p ∈ S i, p.1 + b ∈ Cols N1 X ∧ ∃ z : ℕ, z ≤ M1 ∧ (z : ℝ) = p.2 + k ∧ (E (.inr i)).F (p.1 + b) z = 0 ∧ ∀ j, 0 ≤ (E j).F (p.1 + b) z := by
    intro i p hp
    obtain ⟨a1, a2⟩ := R2 i p hp
    have a3 := abs_le.1 a1
    have a4 := abs_le.1 a2
    refine ⟨colX p.1 a1 (Finset.mem_union_left _ ((mY _).2 ⟨i, p, hp, rfl⟩)), (p.2 + k).toNat, ?_, ?_⟩
    · simp only [M1, k]; omega
    · have e1 : (((p.2 + k).toNat : ℕ) : ℝ) = p.2 + k := by
        have : (((p.2 + k).toNat : ℤ) : ℝ) = ((p.2 + k : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by simp only [k]; push_cast; omega)]
        push_cast at this; exact this
      have e2 : ∀ j, (shift (D j) b k).F (p.1 + b) ((p.2 + k).toNat : ℕ) = (D j).F p.1 p.2 := by
        intro j; rw [shift_F, e1, add_sub_cancel_right, add_sub_cancel_right]
      refine ⟨e1, by show (shift (D i) b k).F _ _ = 0; rw [e2]; exact (hS i p hp).1, ?_⟩
      rintro (j | j)
      · refine (oldpos j _ _ ?_).le
        rw [e1, kr]
        have : -(R : ℝ) ≤ p.2 := by exact_mod_cast a4.1
        linarith
      · show 0 ≤ (shift (D j) b k).F _ _
        rw [e2]; exact (hS i p hp).2 j
  have I4' : ∀ a : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → Set.InjOn a (Cols N1 X) →
      (∀ i : Fin n, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (E (.inl i)).F x z = 0 → (∀ j, 0 ≤ (E j).F x z) → aff f (a x) + aff g (pt z) = 0) ∧
        ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (∀ j, 0 ≤ (E j).F x z) → 0 < (E (.inl i)).F x z → 0 < aff f (a x) + aff g (pt z)) →
      ∀ x ∈ X, a x = pt x := by
    intro a' ha' inj hC
    refine hA.I4 a' (fun m hm => ha' m (by simp only [N1]; omega)) (inj.mono sub) fun i => ?_
    obtain ⟨f, g, g1, g2⟩ := hC i
    refine ⟨f, g, fun x hx z hz hF => g1 x (sub x hx) z (by simp only [M1]; omega) hF (oldv i x hx z hz hF),
      fun x hx z hz hall hpos => g2 x (sub x hx) z (by simp only [M1]; omega) ?_ hpos⟩
    rintro (j | j)
    · exact hall j
    · exact (newpos j x z (by exact_mod_cast hz)).le
  have hsys : SysW N1 M1 X E :=
    { hX := fun x hx => ⟨(hA.hX x hx).1, by have := (hA.hX x hx).2.1; linarith, (hA.hX x hx).2.2⟩
      ell := by
        rintro (i | j)
        · exact ⟨(hA.ell i).1, (hA.ell i).2.1⟩
        · exact hell j
      I1 := by
        rintro (i | j) x z hxz
        · refine hA.I1 i x z (hxz.imp (fun h => ?_) (fun h => ?_)) <;> linarith
        · show 0 < (shift (D j) b k).F x z
          rw [shift_F]
          refine R1 j _ _ (hxz.imp (fun h => ?_) (fun h => ?_))
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
      prop := by
        have zero : ∀ i, ∃ x z : ℝ, (M0 : ℝ) ≤ z ∧ (shift (D i) b k).F x z = 0 := by
          intro i
          obtain ⟨p, hp⟩ := hne i
          obtain ⟨-, z, -, h2, h3, -⟩ := cellW i p hp
          refine ⟨p.1 + b, z, ?_, h3⟩
          have : -(R : ℝ) ≤ p.2 := by exact_mod_cast (abs_le.1 (R2 i p hp).2).1
          rw [h2, kr]; linarith
        rintro (i | i) (j | j) t ht
        · by_contra hij
          have hij' : i ≠ j := fun h => hij (by rw [h])
          obtain ⟨x, hx, z, hz, hF⟩ := hA.I2hole i
          have r1 := hA.I2 i j hij' x hx z hz hF
          have r2 : (C j).F x z = t * (C i).F x z := vec_F ht x z
          have r3 : (C j).mu = t * (C i).mu := congrFun ht 4
          have r4 := (hA.ell j).2.1
          have r5 := (hA.ell i).2.1
          rw [r3] at r4
          have r6 : 0 < t := (mul_pos_iff_of_pos_right r5).1 r4
          rw [r2] at r1
          exact absurd r1 (not_lt.2 (mul_neg_of_pos_of_neg r6 hF).le)
        · exfalso
          obtain ⟨x, z, hz, h0⟩ := zero j
          have r2 : (shift (D j) b k).F x z = t * (C i).F x z := vec_F ht _ _
          rw [h0] at r2
          have r3 : t = 0 := (mul_eq_zero.1 r2.symm).resolve_right (oldpos i x z hz).ne'
          have r4 : (D j).mu = t * (C i).mu := congrFun ht 4
          rw [r3, zero_mul] at r4
          exact (hell j).2.ne' r4
        · exfalso
          obtain ⟨x, z, hz, h0⟩ := zero i
          have r2 : (C j).F x z = t * (shift (D i) b k).F x z := vec_F ht _ _
          rw [h0, mul_zero] at r2
          exact (oldpos j x z hz).ne' r2
        · have r2 : ∀ x z, (shift (D j) b k).F x z = t * (shift (D i) b k).F x z := vec_F ht
          rw [hprop i j t fun x z => by
            have := r2 (x + b) (z + k)
            rwa [shift_F, shift_F, add_sub_cancel_right, add_sub_cancel_right] at this]
      I3 := by
        rintro (i | j) e he
        · obtain ⟨t, ht⟩ := hA.I3 i e fun x hx z hz hF => he x (sub x hx) z (by simp only [M1]; omega) hF (oldv i x hx z hz hF)
          exact ⟨t, ht⟩
        · let e' : Fin 5 → ℝ := ![e 0 + e 1 * b + e 2 * (b : ℝ) ^ 2 + e 3 * k + e 4 * (k : ℝ) ^ 2, e 1 + 2 * b * e 2, e 2, e 3 + 2 * k * e 4, e 4]
          have hv : ∀ x z : ℝ, e' 0 + e' 1 * x + e' 2 * x ^ 2 + e' 3 * z + e' 4 * z ^ 2 =
              e 0 + e 1 * (x + b) + e 2 * (x + b) ^ 2 + e 3 * (z + k) + e 4 * (z + k) ^ 2 := by
            intro x z; simp [e']; ring
          obtain ⟨t, ht⟩ := hker j e' fun p hp => by
            obtain ⟨h1, z, h2, h3, h4, h5⟩ := cellW j p hp
            have := he _ h1 z h2 h4 h5
            rw [h3] at this
            rw [hv]; exact this
          refine ⟨t, fun x z => ?_⟩
          show _ = t * (shift (D j) b k).F x z
          rw [shift_F, ← ht, hv]
          ring
      I4 := fun a' ha' inj hC => I4' a' ha' inj fun i => hC (.inl i) }
  refine ⟨b, k, N1, M1, n, X, E, hsys, by simp only [b, Q]; omega, by simp only [k]; omega, by simp only [N1]; omega, by simp only [M1]; omega, fun i => rfl,
    fun i x z hz => oldpos i x z (by rw [kr] at hz; linarith), fun x hx => colX x (R3 x hx) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)), I4'⟩

end PT4.Dim
