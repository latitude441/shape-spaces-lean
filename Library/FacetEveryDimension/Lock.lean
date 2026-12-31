/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Part 9, the lock with a set of unused facets (`lockSet : LockSet`).
By the Host Lemma (`PT4.Dim.K.host`) the cells of the base at all corners of the cube give one linear isomorphism Phi that is right on all vectors of the base. The other vectors and points are recovered in the order of `KnS`: a vector that is the only common zero of known forms, a point that is the only common annihilator of known vectors. The system y is used at the known forms only. A known form is a vertex of Q (`KnS_vtx`), and its zero set is not in ZZ: a cell has a side among its zeros, and the sets of ZZ have names of L only; for a pin this is the hypothesis of `KnS.pin`. The linking caps are known by their cells (`KnS.vec` with forms of cells).

Notes on the statements. For ZZ = the set of the one facet with the names Z it is `lockK`. No cited theorem.

=== STATEMENTS
* lockSet : The lock with a set of unused facets: the statement `LockSet`, for every dimension (`lockSet`).
* KnS_vtx : a known form is a vertex of Q, and its zero set is not one of the unused ones
-/

/-! # Facet every dimension: lock

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm

open PT4.Dim (Base F5 FF Ix Vtx TL TL_base)

open PT4.Dim.K (GoodK RigFor)

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r} {ZZ : Set (Set (Ix n m κ r Λ))}

/-- a known form is a vertex of Q, and its zero set is not one of the unused ones -/
theorem KnS_vtx (hB : GoodK B) (hZZ : ∀ Z ∈ ZZ, ∀ i ∈ Z, ∃ a, i = .l a) {T : Dual ℝ (FF r)} (h : KnS B L ZZ (.inr T)) : Vtx (B.vec L) T ∧ {i | T (B.vec L i) = 0} ∉ ZZ := by
  cases h with
  | cell t c S h =>
    refine ⟨PT4.Dim.K.cell_vtx hB h, fun q => ?_⟩
    have : (.v t : Ix n m κ r Λ) ∈ {i | TL (B.A t c) S (B.vec L i) = 0} := by
      show TL (B.A t c) S (B.vec L (.v t)) = 0
      rw [Base.vec, TL_base]; exact (hB.av _ _ _).2.2 (.inl rfl)
    obtain ⟨a, h⟩ := hZZ _ q _ this
    cases h
  | pin _ P h0 hT hZ h h' det => exact ⟨⟨h0, hT, fun H hH => det H fun i hi => hH i (h' i hi)⟩, hZ⟩

end

/-- THE LOCK WITH A SET OF UNUSED FACETS -/
theorem lockSet : LockSet := by
  intro n m r κ Λ B L ZZ hB c1 c2 hZZ kn E' _ _ _ hE y F h hr
  classical
  have sys : ∀ T, KnS B L ZZ (.inr T) → ∀ i, 0 ≤ F T (y i) ∧ (F T (y i) = 0 ↔ T (B.vec L i) = 0) := fun T hT => h T (KnS_vtx hB hZZ hT).1 (KnS_vtx hB hZZ hT).2
  obtain ⟨Φ, hΦ, hF⟩ := PT4.Dim.K.host hB c1 c2 (x := y) (F := fun t c S => F (TL (B.A t c) S)) ⟨hE, fun t c S o => sys _ (.cell t c S o)⟩ hr
  obtain ⟨c, o⟩ := PT4.Dim.K.ok_cell hB (0 : ZMod n)
  have all : ∀ p, KnS B L ZZ p → Sum.elim (fun i => ∃ l : ℝ, 0 < l ∧ Φ (B.vec L i) = l • y i) (fun T => ∃ l : ℝ, 0 < l ∧ ∀ e, F T (Φ e) = l * T e) p := by
    intro p hp
    induction hp with
    | base i hi => exact hΦ i hi
    | cell t c S o => exact hF t c S o
    | vec a P hP h' det ih =>
      obtain ⟨l, hl⟩ := det (Φ.symm (y (.l a))) fun T hT => by
        obtain ⟨k, k0, hk⟩ := ih T hT
        have := hk (Φ.symm (y (.l a)))
        rw [Φ.apply_symm_apply, ((sys T (hP T hT) (.l a)).2).2 (h' T hT)] at this
        exact (mul_eq_zero.1 this.symm).resolve_left k0.ne'
      have e1 : y (.l a) = l • Φ (L a) := by rw [← map_smul, ← hl, Φ.apply_symm_apply]
      have v := PT4.Dim.K.ok_valid hB c1 o ∅
      obtain ⟨k, k0, hk⟩ := hF 0 c ∅ v
      have p0 := c1 0 c o ∅ a
      have q := sys _ (.cell 0 c ∅ v) (.l a)
      have q1 : 0 < F (TL (B.A 0 c) ∅) (y (.l a)) := lt_of_le_of_ne q.1 fun e => p0.ne' (q.2.1 e.symm)
      rw [e1, map_smul, hk, smul_eq_mul] at q1
      have l0 : 0 < l := pos_of_mul_pos_left q1 (mul_pos k0 p0).le
      refine ⟨l⁻¹, inv_pos.2 l0, ?_⟩
      show Φ (L a) = _
      rw [e1, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
    | pin T P h0 hT hZ hP h' det ih =>
      have s := sys T (.pin T P h0 hT hZ hP h' det)
      obtain ⟨l, hl⟩ := det (F T ∘ₗ Φ.toLinearMap) fun i hi => by
        obtain ⟨k, k0, hk⟩ := ih i hi
        show F T (Φ _) = 0
        rw [hk, map_smul, (s i).2.2 (h' i hi), smul_zero]
      obtain ⟨i, hi, hn⟩ : ∃ i, (∀ a, i ≠ .l a) ∧ T (B.vec L i) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hT (PT4.Dim.K.base_span hB T hc)
      obtain ⟨k, k0, hk⟩ := hΦ i hi
      have e1 : l * T (B.vec L i) = k * F T (y i) := by
        have := LinearMap.congr_fun hl (B.vec L i)
        rw [LinearMap.smul_apply, smul_eq_mul] at this
        rw [← this]
        show F T (Φ _) = _
        rw [hk, map_smul, smul_eq_mul]
      have q1 : 0 < F T (y i) := lt_of_le_of_ne (s i).1 fun e => hn ((s i).2.1 e.symm)
      have q2 : 0 < l * T (B.vec L i) := by rw [e1]; exact mul_pos k0 q1
      exact ⟨l, pos_of_mul_pos_left q2 (h0 i), fun e => LinearMap.congr_fun hl e⟩
  refine ⟨Φ, fun i => ?_⟩
  rcases i with i | i | i | i | i | a
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact all _ (kn a)

end PT4.Dm
