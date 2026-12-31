/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.SmallFunctions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Sets over the real algebraic numbers are closed under the usual operations.

`sa_sec`: G is over the real algebraic numbers if and only if G is the section, at the real algebraic numbers as further coordinates, of a set over the rational numbers ("only if" is `lift_sa`; "if": put the numbers into the polynomials). So complement, intersection, preimage under a map of the coordinates, and projection come from `SemiAlg`.

Notes on the statements. No cited theorem.

=== STATEMENTS
* sAlg_pos, sAlg_nn : Sets over the real algebraic numbers are closed under the usual operations.
* sa_sec : **SAlg = a section of a set over ℚ**
* ex : **TARSKI-SEIDENBERG** over the real algebraic numbers
-/

/-! # Two polygons joint all: semialgebraic

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial

namespace PT4.Jx

open PT4.Jc PT4.Sa PT4.Jl

section

variable {k l : Type}

/-- put the real algebraic numbers into the coefficient coordinates -/
noncomputable def spc : MvPolynomial (k ⊕ Ralg) ℚ →ₐ[ℚ] MvPolynomial k Ralg := aeval (Sum.elim X C)

theorem spc_val (p : MvPolynomial (k ⊕ Ralg) ℚ) (y : k → ℝ) : aeval y (spc p) = aeval (Sum.elim y cf) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C, IsScalarTower.algebraMap_apply ℚ Ralg (MvPolynomial k Ralg), AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply ℚ Ralg ℝ a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X]
    congr 1
    rcases i with i | a
    · have : spc (X (.inl i) : MvPolynomial (k ⊕ Ralg) ℚ) = X i := by unfold spc; rw [aeval_X]; rfl
      rw [this, aeval_X]; rfl
    · have : spc (X (.inr a) : MvPolynomial (k ⊕ Ralg) ℚ) = C a := by unfold spc; rw [aeval_X]; rfl
      rw [this, aeval_C]; rfl

/-- **SAlg = a section of a set over ℚ** -/
theorem sa_sec {G : Set (k → ℝ)} : SAlg G ↔ ∃ T : Set (k ⊕ Ralg → ℝ), SemiAlg T ∧ ∀ y, y ∈ G ↔ Sum.elim y cf ∈ T := by
  classical
  refine ⟨lift_sa, ?_⟩
  rintro ⟨T, ⟨F, hF, hB, rfl⟩, h⟩
  have := hF.fintype
  have hB' : ∀ B : F, ∃ E P : Finset (MvPolynomial (k ⊕ Ralg) ℚ), B.1 = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f} := fun B => hB B.1 B.2
  choose E P e using hB'
  let σ := Fintype.equivFin F
  refine ⟨Fintype.card F, fun i => (E (σ.symm i)).image spc, fun i => (P (σ.symm i)).image spc, ?_⟩
  ext y
  rw [h y, Set.mem_sUnion]
  constructor
  · rintro ⟨B, hB1, hy⟩
    refine ⟨σ ⟨B, hB1⟩, ?_⟩
    rw [show B = (⟨B, hB1⟩ : F).1 from rfl, e] at hy
    simpa [spc_val] using hy
  · rintro ⟨i, hy⟩
    refine ⟨(σ.symm i).1, (σ.symm i).2, ?_⟩
    rw [e]
    simpa [spc_val] using hy

theorem SAlg.compl {G : Set (k → ℝ)} (h : SAlg G) : SAlg Gᶜ := by
  obtain ⟨T, h1, h2⟩ := sa_sec.1 h
  exact sa_sec.2 ⟨Tᶜ, h1.compl, fun y => not_congr (h2 y)⟩

theorem SAlg.inter {G G' : Set (k → ℝ)} (h : SAlg G) (h' : SAlg G') : SAlg (G ∩ G') := by
  obtain ⟨T, h1, h2⟩ := sa_sec.1 h; obtain ⟨T', h1', h2'⟩ := sa_sec.1 h'
  exact sa_sec.2 ⟨T ∩ T', h1.inter h1', fun y => and_congr (h2 y) (h2' y)⟩

theorem SAlg.iInter {κ : Type} [Finite κ] {G : κ → Set (k → ℝ)} (h : ∀ j, SAlg (G j)) : SAlg (⋂ j, G j) := by
  choose T h1 h2 using fun j => sa_sec.1 (h j)
  exact sa_sec.2 ⟨⋂ j, T j, SemiAlg.iInter h1, fun y => by simp only [Set.mem_iInter, h2]⟩

theorem SAlg.iUnion {κ : Type} [Finite κ] {G : κ → Set (k → ℝ)} (h : ∀ j, SAlg (G j)) : SAlg (⋃ j, G j) := by
  have := SAlg.compl (SAlg.iInter fun j => SAlg.compl (h j))
  rwa [Set.compl_iInter, show (fun j => (G j)ᶜᶜ) = G from funext fun j => compl_compl _] at this

/-- a map of the coordinates -/
theorem SAlg.pre {G : Set (k → ℝ)} (h : SAlg G) (f : k → l) : SAlg {x : l → ℝ | (fun i => x (f i)) ∈ G} := by
  obtain ⟨T, h1, h2⟩ := sa_sec.1 h
  refine sa_sec.2 ⟨_, h1.preimX (Sum.map f id), fun y => ?_⟩
  show (fun i => y (f i)) ∈ G ↔ _
  rw [h2]
  have : (Sum.elim (fun i => y (f i)) cf : k ⊕ Ralg → ℝ) = fun i => (Sum.elim y cf : l ⊕ Ralg → ℝ) (Sum.map f id i) := by funext i; rcases i with i | i <;> rfl
  rw [this]; rfl

/-- **TARSKI-SEIDENBERG** over the real algebraic numbers -/
theorem SAlg.ex {κ : Type} [Finite κ] {G : Set (k ⊕ κ → ℝ)} (h : SAlg G) : SAlg {y : k → ℝ | ∃ z : κ → ℝ, Sum.elim y z ∈ G} := by
  obtain ⟨T, h1, h2⟩ := sa_sec.1 h
  let f : (k ⊕ κ) ⊕ Ralg → (k ⊕ Ralg) ⊕ κ := Sum.elim (Sum.elim (fun i => .inl (.inl i)) .inr) fun a => .inl (.inr a)
  refine sa_sec.2 ⟨_, exists_sum κ (h1.preimX f), fun y => ?_⟩
  refine exists_congr fun z => ?_
  rw [h2]
  have : (Sum.elim (Sum.elim y z) cf : (k ⊕ κ) ⊕ Ralg → ℝ) = fun i => (Sum.elim (Sum.elim y cf) z : (k ⊕ Ralg) ⊕ κ → ℝ) (f i) := by funext i; rcases i with (i | i) | i <;> rfl
  rw [this]; rfl

theorem sAlg_pos (p : MvPolynomial k Ralg) : SAlg {y : k → ℝ | (0 : ℝ) < aeval y p} := ⟨1, fun _ => ∅, fun _ => {p}, by ext; simp⟩

theorem sAlg_nn (p : MvPolynomial k Ralg) : SAlg {y : k → ℝ | (0 : ℝ) ≤ aeval y p} := by
  have := SAlg.compl (sAlg_pos (-p))
  convert this using 1
  ext y; simp

end

end PT4.Jx
