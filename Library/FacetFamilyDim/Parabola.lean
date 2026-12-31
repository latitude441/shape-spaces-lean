/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Cap
public import Library.FacetEveryDimension.Parabola

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE NUMBERS OF THE REGULAR WINDOW EXIST, and the order of its columns is the same for all heights (`parEx`).

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* parEx : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The numbers of the regular window exist, and the order of its columns is the same for all heights: the statement `ParEx` (`parEx`).
-/

/-! # Facet family dim: parabola

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

open PT4.Red (T)

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp slp_sum lnk)

/-- the order of the six places -/
def key6 : Fin 6 → ℕ := ![3, 1, 5, 4, 0, 2]

theorem key6_ne {k k' : Fin 6} (h : k ≠ k') : key6 k ≠ key6 k' := by revert k k'; decide

theorem of6_lt {κ : ℝ} (h1 : 0 < rr κ) (h2 : rr κ < 1 / 5) {k k' : Fin 6} (h : key6 k < key6 k') : of6 κ k < of6 κ k' := by
  fin_cases k <;> fin_cases k' <;> first | exact absurd h (by decide) | (simp [of6] <;> linarith)

section

variable {r : ℕ} {J : Type} {d : Pd r J}

theorem cval_e {nb : ℕ} {ka ρ hh : ℕ} {M : Fin r × Bool → ℤ} (e e' : Fin nb ≃ Fin (2 * hh + 1) ⊕ (J × Fin (r + 2) × Fin 6)) (D : J → ℝ) (x) :
    cval d (⟨ka, ρ, M, hh, e⟩ : Dat r J nb) D x = cval d (⟨ka, ρ, M, hh, e'⟩ : Dat r J nb) D x := by rcases x with t | x <;> rfl

theorem cval_or {nb : ℕ} {A : Dat r J nb} {Δ : ℕ} {En : ℝ} (S : ∀ i : Fin (r + 2), Sz ((r : ℝ) + 3) En A.ρ A.ka ((i : ℝ) + 1)) (hE : (Δ : ℝ) + 1 ≤ En)
    (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (a b : Fin (2 * A.hh + 1) ⊕ (J × Fin (r + 2) × Fin 6)) (ne : a ≠ b) :
    (∀ D : J → ℝ, Hts Δ D → cval d A D a < cval d A D b) ∨ (∀ D : J → ℝ, Hts Δ D → cval d A D b < cval d A D a) := by
  have inn : ∀ (D : J → ℝ), Hts Δ D → ∀ j i k, (d.u j : ℝ) < mcol d A.ka A.ρ (D j) j i k ∧ mcol d A.ka A.ρ (D j) j i k < d.u j + 1 / 2 := fun D hD j i k =>
    mcol_bd' i (S i) (hD j).1 (by have := (hD j).2; linarith) (s01 j) k
  have mix : ∀ (t : Fin (2 * A.hh + 1)) (x : J × Fin (r + 2) × Fin 6), (∀ D : J → ℝ, Hts Δ D → cval d A D (.inl t) < cval d A D (.inr x)) ∨ (∀ D : J → ℝ, Hts Δ D → cval d A D (.inr x) < cval d A D (.inl t)) := by
    intro t x
    rcases le_or_gt (((t : ℕ) : ℤ) - (A.hh : ℤ)) (d.u x.1) with l | l
    · left; intro D hD
      have := (inn D hD x.1 x.2.1 x.2.2).1
      have l' : ((t : ℕ) : ℝ) - A.hh ≤ d.u x.1 := by exact_mod_cast l
      show ((t : ℕ) : ℝ) - A.hh < mcol d A.ka A.ρ (D x.1) x.1 x.2.1 x.2.2
      linarith
    · right; intro D hD
      have := (inn D hD x.1 x.2.1 x.2.2).2
      have l' : (d.u x.1 : ℝ) + 1 ≤ ((t : ℕ) : ℝ) - A.hh := by exact_mod_cast l
      show mcol d A.ka A.ρ (D x.1) x.1 x.2.1 x.2.2 < ((t : ℕ) : ℝ) - A.hh
      linarith
  rcases a with t | ⟨j, i, k⟩ <;> rcases b with t' | ⟨j', i', k'⟩
  · have : (t : ℕ) ≠ t' := fun e => ne (congrArg _ (Fin.ext e))
    rcases Nat.lt_or_gt_of_ne this with l | l
    · left; intro D _; have : ((t : ℕ) : ℝ) < (t' : ℕ) := by exact_mod_cast l
      show ((t : ℕ) : ℝ) - A.hh < ((t' : ℕ) : ℝ) - A.hh; linarith
    · right; intro D _; have : ((t' : ℕ) : ℝ) < (t : ℕ) := by exact_mod_cast l
      show ((t' : ℕ) : ℝ) - A.hh < ((t : ℕ) : ℝ) - A.hh; linarith
  · exact mix t _
  · exact (mix t' _).symm
  · by_cases hj : j = j'
    swap
    · have s := sep j j' hj
      rcases abs_cases (d.u j - d.u j') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at s
      · right; intro D hD
        have a := (inn D hD j i k).1; have b := (inn D hD j' i' k').2
        have s' : (3 : ℝ) ≤ d.u j - d.u j' := by exact_mod_cast s
        show mcol d A.ka A.ρ (D j') j' i' k' < mcol d A.ka A.ρ (D j) j i k
        linarith
      · left; intro D hD
        have a := (inn D hD j i k).2; have b := (inn D hD j' i' k').1
        have s' : (3 : ℝ) ≤ -((d.u j : ℝ) - d.u j') := by exact_mod_cast s
        show mcol d A.ka A.ρ (D j) j i k < mcol d A.ka A.ρ (D j') j' i' k'
        linarith
    subst hj
    have r1 := (S i).r1
    have ka0 : (0 : ℝ) < A.ka := by have := (S i).ka1; linarith [this.2.2.2.2.1]
    have ob : ∀ (D : J → ℝ), Hts Δ D → ∀ i k, -5 < of6 (kp d A.ρ (D j) j i) k ∧ of6 (kp d A.ρ (D j) j i) k < 5 := fun D hD i k => of6_bd' i (S i) (hD j).1 (by have := (hD j).2; linarith) (s01 j) k
    have cmp : ∀ (D : ℝ) (i i' : Fin (r + 2)) (k k' : Fin 6), ((i : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ D j i) k) < ((i' : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ D j i') k') → mcol d A.ka A.ρ D j i k < mcol d A.ka A.ρ D j i' k' := fun D i i' k k' h => by
      rw [mcol_eq, mcol_eq]; exact add_lt_add_right (div_lt_div_of_pos_right h ka0) _
    by_cases hi : i = i'
    swap
    · have : (i : ℕ) ≠ i' := fun e => hi (Fin.ext e)
      have far : ∀ i i' : Fin (r + 2), (i : ℕ) < i' → ∀ k k', ∀ D : J → ℝ, Hts Δ D → mcol d A.ka A.ρ (D j) j i k < mcol d A.ka A.ρ (D j) j i' k' := fun i i' l k k' D hD => by
        refine cmp _ _ _ _ _ ?_
        have a := (ob D hD i k).2; have b := (ob D hD i' k').1
        have l' : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast l
        have c0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        have T := S i'
        have nr : 4000 * ((r : ℝ) + 3) ≤ A.ρ := by have := T.rn; have := T.n3; nlinarith
        have c2 := T.C2
        have e1 : ((i : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ (D j) j i) k) ≤ ((i : ℝ) + 1) * (21 * A.ρ + 5) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e2 : ((i' : ℝ) + 1) * (21 * A.ρ - 5) ≤ ((i' : ℝ) + 1) * (21 * A.ρ + of6 (kp d A.ρ (D j) j i') k') := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e3 : (((i : ℝ) + 1) + 1) * (21 * A.ρ - 5) ≤ ((i' : ℝ) + 1) * (21 * A.ρ - 5) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      rcases Nat.lt_or_gt_of_ne this with l | l
      · left; exact fun D hD => far i i' l k k' D hD
      · right; exact fun D hD => far i' i l k' k D hD
    subst hi
    have hk : k ≠ k' := fun e => ne (by rw [e])
    have lt : ∀ k k', key6 k < key6 k' → ∀ D : J → ℝ, Hts Δ D → mcol d A.ka A.ρ (D j) j i k < mcol d A.ka A.ρ (D j) j i k' := fun k k' l D hD => by
      refine cmp _ _ _ _ _ ?_
      obtain ⟨k1, k2⟩ := kp_bd' (d := d) (j := j) i (S i) (hD j).1 (by have := (hD j).2; linarith) (s01 j)
      obtain ⟨-, -, -, -, a, b, -⟩ := al_bd r1 k1 k2
      have c0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      exact mul_lt_mul_of_pos_left (add_lt_add_right (of6_lt a b l) _) c0
    rcases lt_or_gt_of_ne (key6_ne hk) with l | l
    · left; exact fun D hD => lt k k' l D hD
    · right; exact fun D hD => lt k' k l D hD

end

theorem parEx (r : ℕ) : ParEx r := by
  intro J _ d sep s01 W Δ hW
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ∑ j, ((d.u j).natAbs + (d.v j).natAbs) := ⟨_, rfl⟩
  have hB' : ∀ j, (d.u j).natAbs + (d.v j).natAbs ≤ B := fun j => by
    rw [hB]; exact Finset.single_le_sum (f := fun j => (d.u j).natAbs + (d.v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 2000 * (r + 3) ^ 2 * (Δ + W + B + 1) := ⟨_, rfl⟩
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ, ka = 2000000 * (r + 3) ^ 4 * ρ ^ 4 := ⟨_, rfl⟩
  let ix : Fin r × Bool → ℕ := fun p => 2 * p.1 + if p.2 then 1 else 0
  have ixi : ∀ p p', p ≠ p' → ix p ≠ ix p' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ne e
    apply ne
    simp only [ix] at e
    have : b = b' := by cases b <;> cases b' <;> simp at e ⊢ <;> omega
    subst this
    have : (a : ℕ) = a' := by omega
    rw [Fin.ext this]
  have ixl : ∀ p, ix p ≤ 2 * r := fun p => by
    have := p.1.2; simp only [ix]; split_ifs <;> omega
  let M : Fin r × Bool → ℤ := fun p => ka + 5 * ix p
  let hh : ℕ := 10 * ka + 10 * r + 10
  let X := Fin (2 * hh + 1) ⊕ (J × Fin (r + 2) × Fin 6)
  have sz : ∀ i : Fin (r + 2), Sz ((r : ℝ) + 3) ((Δ : ℝ) + W + B + 1) ρ ka ((i : ℝ) + 1) := fun i =>
    { n3 := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
      E2 := by
        have : (1 : ℝ) ≤ W := by exact_mod_cast hW
        have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        linarith
      h1 := by rw [hρ]; push_cast; exact le_rfl
      h2 := by rw [hka]; push_cast; exact le_rfl
      C1 := by have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _; linarith
      C2 := by
        have : (i : ℕ) ≤ r + 1 := by omega
        have : ((i : ℕ) : ℝ) ≤ r + 1 := by exact_mod_cast this
        linarith }
  have hE : (Δ : ℝ) + 1 ≤ (Δ : ℝ) + W + B + 1 := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith
  -- the order for one choice of heights
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card X) ≃ X, ∀ D : J → ℝ, Hts Δ D → StrictMono fun t => cval d (⟨ka, ρ, M, hh, e⟩ : Dat r J (Fintype.card X)) D (e t) := by
    by_cases ex : ∃ D : J → ℝ, Hts Δ D
    · obtain ⟨D0, h0⟩ := ex
      let e0 : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
      let A0 : Dat r J (Fintype.card X) := ⟨ka, ρ, M, hh, e0⟩
      have or := cval_or (d := d) (A := A0) (Δ := Δ) sz hE sep s01
      obtain ⟨e, he⟩ := enum (fun x : X => cval d A0 D0 x) fun a b h => by
        by_contra ne
        rcases or a b ne with l | l
        · exact (l D0 h0).ne h
        · exact (l D0 h0).ne' h
      refine ⟨e, fun D hD a b hab => ?_⟩
      have l0 : cval d A0 D0 (e a) < cval d A0 D0 (e b) := he hab
      rcases or (e a) (e b) (fun h => hab.ne (e.injective h)) with l | l
      · have := l D hD
        rw [cval_e e0 e, cval_e e0 e] at this
        exact this
      · exact absurd (l D0 h0) l0.not_gt
    · exact ⟨(Fintype.equivFin X).symm, fun D hD => absurd ⟨D, hD⟩ ex⟩
  refine ⟨_, B, ⟨ka, ρ, M, hh, e⟩, ?_⟩
  exact
    { W1 := hW
      bu := fun j => by have := hB' j; rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (d.u j).natAbs ≤ B)
      bv := fun j => by have := hB' j; rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (d.v j).natAbs ≤ B)
      hρ := hρ.ge
      hka := hka.ge
      hM := fun p => by show (ka : ℤ) ≤ ka + 5 * ix p; omega
      sepM := fun p p' ne => by
        show 5 ≤ |((ka : ℤ) + 5 * ix p) - (ka + 5 * ix p')|
        have := ixi p p' ne
        rcases Nat.lt_or_gt_of_ne this with l | l
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      hh1 := by show 10 * ka ≤ 10 * ka + 10 * r + 10; omega
      hh2 := fun p => by
        have := ixl p
        show (ka : ℤ) + 5 * ix p + 10 ≤ ((10 * ka + 10 * r + 10 : ℕ) : ℤ)
        push_cast; omega
      mono := he }

end PT4.Fdm.W
