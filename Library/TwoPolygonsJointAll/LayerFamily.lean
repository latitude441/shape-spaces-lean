/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.FrameChoice
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoPolygonsJoint.Truncation
public import Library.TwoPolygonsJoint.Layerparts
public import Library.TwoPolygonsJoint.Defs
public import Library.Restrict.Main
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points
public import Library.TwoPolygonsJoint.PolygonPath
public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The half "if" for every S.
(1) A closed model of S (ModelEx with no functions). (2) On it explicit frame data; the frame map M has a semialgebraic null-homotopy. (3) Finitely many explicit steps in U from 1 to a constant c (`one_steps`: CompactSteps at a point, then algebraic matrices near the steps) and from c to M (SmallStepsS).
(4) The family X_y of layered polytopes for the class of explicit functions (`vfam_of` with `layersE`, `polyPath`, `tetraT`, `stability`). (5) A second model on which its finitely many coordinates are regular (ModelEx), regular forms. (6) Truncation and the glue.

Notes on the statements. `JointIfS` is `JointIf` with NullFrameS in the place of NullFrame; S is any non-empty basic set over Q, not only compact or closed. No published theorem is used.

=== STATEMENTS
* one_steps, sm_of : The half "if" for every S.
-/

/-! # Two polygons joint all: layer family

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

theorem one_steps (hU0 : StepU) (hX : ExplSO) (hC : CompactSteps) (c : SO3) (hc : ∀ i j, IsAlgebraic ℚ (c.1 i j)) {U : Set SO3} (hU : U ∈ 𝓝 1) :
    ∃ (m : ℕ) (R : ℕ → SO3), (∀ k i j, IsAlgebraic ℚ ((R k).1 i j)) ∧ R 0 = 1 ∧ R m = c ∧ ∀ k < m, (R k)⁻¹ * R (k + 1) ∈ U := by
  classical
  obtain ⟨e, e0, hstep⟩ := hU0 U hU
  let y : (Set.univ : Set (Empty → ℝ)) := ⟨fun i => i.elim, trivial⟩
  obtain ⟨m, R, -, r0, rm, rs, -⟩ := hC Empty Set.univ isCompact_univ (ContinuousMap.const _ c) ⟨c, ContinuousMap.Homotopic.refl _⟩ (e / 4) (by linarith)
  choose A a1 a2 using fun k => alg_near hX (R k y) (show (0 : ℝ) < e / 4 by linarith)
  have rm' : R m y = c := rm y
  let B : ℕ → SO3 := fun k => if k = 0 then 1 else if k = m then c else A k
  have B0 : B 0 = 1 := ite_eq_left rfl
  have Bm : B m = c := by
    by_cases h : m = 0
    · rw [h, B0, ← rm', h]; exact (r0 y).symm
    · simp [B, h]
  have o : ∀ i j, IsAlgebraic ℚ ((1 : SO3).1 i j) := fun i j => by
    show IsAlgebraic ℚ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]
  have Ba : ∀ k, (B k = 1 ∨ B k = c ∨ B k = A k) ∧ NearM (e / 4) (B k).1 (R k y).1 := fun k => by
    have z : ∀ M : SO3, NearM (e / 4) M.1 M.1 := fun M i j => by rw [sub_self, abs_zero]; linarith
    by_cases h : k = 0
    · subst h; rw [B0, r0]; exact ⟨.inl rfl, z _⟩
    · by_cases h' : k = m
      · subst h'; rw [Bm, rm']; exact ⟨.inr (.inl rfl), z _⟩
      · have : B k = A k := by simp [B, h, h']
        rw [this]; exact ⟨.inr (.inr rfl), a2 k⟩
  refine ⟨m, B, fun k i j => ?_, B0, Bm, fun k hk => hstep _ _ fun i j => ?_⟩
  · rcases (Ba k).1 with h | h | h <;> rw [h]
    exacts [o i j, hc i j, a1 k i j]
  · have q1 := (Ba k).2 i j
    have q2 := rs k hk y i j
    have q3 := (Ba (k + 1)).2 i j
    rw [abs_sub_comm] at q3
    have := near_tri (near_tri q1 q2) q3
    linarith

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

/-- the steps in the form of the layer road -/
theorem sm_of (hU0 : StepU) (hX : ExplSO) (hC : CompactSteps) (hA : Approx) [Fintype s] (cl : IsClosed (Basic E H)) (M : C(Basic E H, SO3)) (hM : ∀ i j, Expl E H fun y => (M y).1 i j) (hN : NullS M) : Sm {f | Expl E H f} M := by
  classical
  intro U hU
  obtain ⟨c, m, R, r0, r1, r2, r3, r4⟩ := smallStepsS_of hU0 hX hA s E H cl M hM hN U hU
  obtain ⟨n, B, b1, b2, b3, b4⟩ := one_steps hU0 hX hC c r0 hU
  let R' : ℕ → Basic E H → SO3 := fun k => R ⟨min k m, by omega⟩
  have R'v : ∀ k (h : k < m + 1), R' k = R ⟨k, h⟩ := fun k h => congrArg R (Fin.ext (min_eq_left (by omega : k ≤ m)))
  let T : ℕ → Basic E H → SO3 := fun k => if k ≤ n then fun _ => B k else R' (k - n)
  have T1 : ∀ k ≤ n, ∀ y, T k y = B k := fun k h y => by simp only [T]; rw [ite_eq_left h]
  have T2 : ∀ k, ∀ y, T (n + k) y = R' k y := fun k y => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [add_zero, T1 n le_rfl, b3, R'v 0 (by omega)]; exact (r2 y).symm
    · simp only [T]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨n + m, T, fun k _ i j => ?_, fun y => (T1 0 (Nat.zero_le _) y).trans b2, fun y => ?_, fun k hk y => ?_⟩
  · show Expl E H fun y => (T k y).1 i j
    rcases le_total k n with h | h
    · simp only [T1 k h]; exact .con (b1 k i j)
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [T2]; exact r1 _ i j
  · rw [T2, R'v m (by omega)]; exact r3 y
  · rcases Nat.lt_or_ge k n with h | h
    · rw [T1 k h.le, T1 (k + 1) h]; exact b4 k h
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [T2, add_assoc, T2, R'v a (by omega), R'v (a + 1) (by omega)]
      exact r4 ⟨a, by omega⟩ y

end PT4.Jc
