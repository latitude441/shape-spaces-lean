/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Unique
public import Library.NumberFields.ProjectiveUniqueness
public import Library.Face.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The uniqueness half for systems in the weak sense (SysW): the polytope is projectively unique, although holes of caps may overlap.
Theorem R, Corollary R1 and the completion theorem do not mention holes at all: they need the values of the facet forms at the valid cells only. The rim is the set of the valid zero cells. The rim lists of Theorem 4.4 belong to caps of C0, whose zero cells are all valid. In the step to (I4) the equations are known at the valid zero cells of the caps of the system, and this is what (I4) of SysW asks for.

Notes on the statements. The conclusion is PU6.ProjectivelyUnique of the definitions: every polytope w and every isomorphism of the face lattices, so every realization. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Face: pu

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Face

open PT4.Red hiding val aff

open Module PT4.Arith

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem puColInj (L : Layout N1 M1 X C) {t t' : ℕ} (ht : t < nn N1 X) (ht' : t' < nn N1 X) (e : col N1 X t = col N1 X t') : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd e (L.mono t t' h ht').ne
  · exact h
  · exact absurd e.symm (L.mono t' t h ht).ne

theorem puCidxSpec (L : Layout N1 M1 X C) {x : ℝ} (hx : x ∈ Cols (N1 + 100) X) : puCidx N1 X x < nn N1 X ∧ col N1 X (puCidx N1 X x) = x := by
  have h : ∃ t, t < nn N1 X ∧ col N1 X t = x := L.surj x hx
  rw [puCidx, dif_pos h]
  exact h.choose_spec

theorem puIotaCol (L : Layout N1 M1 X C) {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ N1 + 100) : col N1 X (puIota N1 X k).val = k := by
  have hx : (k : ℝ) ∈ Cols (N1 + 100) X := by
    refine Or.inr ⟨k.toNat, by omega, ?_⟩
    have := Int.toNat_of_nonneg h0
    exact_mod_cast this.symm
  obtain ⟨lt, e⟩ := puCidxSpec L hx
  have v : (puIota N1 X k).val = puCidx N1 X k := ZMod.val_natCast_of_lt lt
  rw [v, e]

theorem puLayOf (L : Layout N1 M1 X C) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X R) :
    ∃ c, Lay (ok N1 M1 X C) (rim N1 M1 X C) (puIota N1 X) (puIota' M1) c R := by
  obtain ⟨d, hc⟩ := h
  refine ⟨.inr d, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := hR p.1 p.2 hp
  have hr : val N1 M1 X C (.inr d) (puIota N1 X p.1) (puIota' M1 p.2) = 0 := by
    show (cap0 N1 M1 X d.1).F (col N1 X (puIota N1 X p.1).val) ((puIota' M1 p.2).val : ℝ) = 0
    rw [puIotaCol L a0 a1, puIota'Val b0 b1]
    exact hc p hp
  exact ⟨L.rim0 d _ _ hr, hr, L.rim0 d _ _ hr⟩

theorem puKerV (L : Layout N1 M1 X C) (s : ZMod (nn N1 X)) (y : Fin 5 → ℝ)
    (h : ∀ t r, ok N1 M1 X C t r → (t = s ∨ t = s + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inl s) := by
  obtain ⟨r1, o1, -, -⟩ := L.colu s 0 0
  obtain ⟨r2, o2, n21, -⟩ := L.colu s r1 r1
  obtain ⟨r3, o3, n31, n32⟩ := L.colu s r1 r2
  obtain ⟨r4, o4, -, -⟩ := L.colu (s + 1) 0 0
  have e1 := h s r1 o1 (Or.inl rfl)
  have e2 := h s r2 o2 (Or.inl rfl)
  have e3 := h s r3 o3 (Or.inl rfl)
  have e4 := h (s + 1) r4 o4 (Or.inr rfl)
  simp only [TT, Red.T, pt] at e1 e2 e3 e4
  have d21 : (r2.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n21 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d31 : (r3.val : ℝ) - r1.val ≠ 0 := sub_ne_zero.2 (fun e => n31 (ZMod.val_injective _ (Nat.cast_injective e)))
  have d32 : (r3.val : ℝ) - r2.val ≠ 0 := sub_ne_zero.2 (fun e => n32 (ZMod.val_injective _ (Nat.cast_injective e)))
  have q1 : y 3 + y 4 * ((r2.val : ℝ) + r1.val) = 0 := by
    have k : ((r2.val : ℝ) - r1.val) * (y 3 + y 4 * ((r2.val : ℝ) + r1.val)) = 0 := by linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left d21
  have q2 : y 3 + y 4 * ((r3.val : ℝ) + r1.val) = 0 := by
    have k : ((r3.val : ℝ) - r1.val) * (y 3 + y 4 * ((r3.val : ℝ) + r1.val)) = 0 := by linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left d31
  have y4 : y 4 = 0 := by
    have k : ((r3.val : ℝ) - r2.val) * y 4 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left d32
  have y3 : y 3 = 0 := by rw [y4] at q1; linarith
  have E1 : y 0 + col N1 X s.val * y 1 + col N1 X s.val ^ 2 * y 2 = 0 := by rw [y3, y4] at e1; linear_combination e1
  have E4 : y 0 + col N1 X (s + 1).val * y 1 + col N1 X (s + 1).val ^ 2 * y 2 = 0 := by rw [y3, y4] at e4; linear_combination e4
  have hns : s ≠ s + 1 := by
    intro e
    have one : (1 : ZMod (nn N1 X)) = 0 := by linear_combination -e
    exact nz1 (n := nn N1 X) (by simp only [nn]; omega) one
  have dc : col N1 X s.val - col N1 X (s + 1).val ≠ 0 :=
    sub_ne_zero.2 (fun e => hns (ZMod.val_injective _ (puColInj L (ZMod.val_lt s) (ZMod.val_lt (s + 1)) e)))
  have hv := puValSucc (n := nn N1 X) (by simp only [nn]; omega) s
  by_cases hlt : s.val + 1 < nn N1 X
  · rw [if_pos hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X (s.val + 1))) := by
      have k : (col N1 X s.val - col N1 X (s.val + 1)) * (y 1 + y 2 * (col N1 X s.val + col N1 X (s.val + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X (s.val + 1)) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]
  · rw [if_neg hlt] at hv
    rw [hv] at E4 dc
    have f1 : y 1 = -(y 2 * (col N1 X s.val + col N1 X 0)) := by
      have k : (col N1 X s.val - col N1 X 0) * (y 1 + y 2 * (col N1 X s.val + col N1 X 0)) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dc
      linarith
    have f0 : y 0 = y 2 * (col N1 X s.val * col N1 X 0) := by linear_combination E1 - col N1 X s.val * f1
    refine ⟨-y 2, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f1
    · simp [vec, side, hlt, -ZMod.natCast_val]
    · simp [vec, side, hlt, -ZMod.natCast_val, y3]
    · simp [vec, side, hlt, -ZMod.natCast_val, y4]

theorem puKerU (L : Layout N1 M1 X C) (j : ZMod (mm M1)) (y : Fin 5 → ℝ)
    (h : ∀ t r, ok N1 M1 X C t r → (r = j ∨ r = j + 1) → TT N1 M1 X t r y = 0) :
    ∃ l : ℝ, y = l • vec N1 M1 X C (Sum.inr (Sum.inl j)) := by
  obtain ⟨t1, o1, -, -⟩ := L.row j 0 0
  obtain ⟨t2, o2, n21, -⟩ := L.row j t1 t1
  obtain ⟨t3, o3, n31, n32⟩ := L.row j t1 t2
  obtain ⟨t4, o4, -, -⟩ := L.row (j + 1) 0 0
  have e1 := h t1 j o1 (Or.inl rfl)
  have e2 := h t2 j o2 (Or.inl rfl)
  have e3 := h t3 j o3 (Or.inl rfl)
  have e4 := h t4 (j + 1) o4 (Or.inr rfl)
  simp only [TT, Red.T, pt] at e1 e2 e3 e4
  have cd : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val - col N1 X b.val ≠ 0 := fun hab =>
    sub_ne_zero.2 (fun e => hab (ZMod.val_injective _ (puColInj L (ZMod.val_lt _) (ZMod.val_lt _) e)))
  have q1 : y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t2.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t2.val + col N1 X t1.val)) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n21)
  have q2 : y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val) = 0 := by
    have k : (col N1 X t3.val - col N1 X t1.val) * (y 1 + y 2 * (col N1 X t3.val + col N1 X t1.val)) = 0 := by
      linear_combination e3 - e1
    exact (mul_eq_zero.1 k).resolve_left (cd n31)
  have y2 : y 2 = 0 := by
    have k : (col N1 X t3.val - col N1 X t2.val) * y 2 = 0 := by linear_combination q2 - q1
    exact (mul_eq_zero.1 k).resolve_left (cd n32)
  have y1 : y 1 = 0 := by rw [y2] at q1; linarith
  have E1 : y 0 + (j.val : ℝ) * y 3 + (j.val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e1; linear_combination e1
  have E4 : y 0 + ((j + 1).val : ℝ) * y 3 + ((j + 1).val : ℝ) ^ 2 * y 4 = 0 := by rw [y1, y2] at e4; linear_combination e4
  have hnj : j ≠ j + 1 := by
    intro e
    have one : (1 : ZMod (mm M1)) = 0 := by linear_combination -e
    exact nz1 (n := mm M1) (by simp only [mm]; omega) one
  have dr : (j.val : ℝ) - ((j + 1).val : ℝ) ≠ 0 := sub_ne_zero.2 (fun e => hnj (ZMod.val_injective _ (Nat.cast_injective e)))
  have hv := puValSucc (n := mm M1) (by simp only [mm]; omega) j
  by_cases hlt : j.val + 1 < mm M1
  · rw [if_pos hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) := by
      have k : ((j.val : ℝ) - ((j.val : ℝ) + 1)) * (y 3 + y 4 * ((j.val : ℝ) + ((j.val : ℝ) + 1))) = 0 := by
        linear_combination E1 - E4
      have := (mul_eq_zero.1 k).resolve_left dr
      linarith
    have f0 : y 0 = y 4 * ((j.val : ℝ) * ((j.val : ℝ) + 1)) := by linear_combination E1 - (j.val : ℝ) * f3
    refine ⟨y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f0
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]
  · rw [if_neg hlt] at hv
    rw [hv] at E4 dr
    push_cast at E4 dr
    have f3 : y 3 = -(y 4 * (j.val : ℝ)) := by
      have k : (j.val : ℝ) * (y 3 + y 4 * (j.val : ℝ)) = 0 := by linear_combination E1 - E4
      have dr' : (j.val : ℝ) ≠ 0 := by simpa using dr
      have := (mul_eq_zero.1 k).resolve_left dr'
      linarith
    have f0 : y 0 = 0 := by linear_combination E4
    refine ⟨-y 4, ?_⟩
    funext k
    fin_cases k
    · simp [vec, side, hlt, -ZMod.natCast_val, f0]
    · simp [vec, side, hlt, -ZMod.natCast_val, y1]
    · simp [vec, side, hlt, -ZMod.natCast_val, y2]
    · simp [vec, side, hlt, -ZMod.natCast_val]; linear_combination f3
    · simp [vec, side, hlt, -ZMod.natCast_val]

end

end PT4.Face
