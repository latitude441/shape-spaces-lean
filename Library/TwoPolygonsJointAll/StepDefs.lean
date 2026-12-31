/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Parts of lemma 13 (SmallSteps), statements only.

The file has definitions only: the statements of three parts of the end proof. There is nothing to prove in it.

=== STATEMENTS
* StepU, ExplSO, CompactSteps : Parts of lemma 13 (SmallSteps), statements only.
-/

/-! # Two polygons joint all: step defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Filter Topology PT4.Ari

namespace PT4.Jc

/-- entries nearer than e -/
def NearM (e : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ i j, |A i j - B i j| < e

/-- T1: a neighbourhood of 1 contains A^-1 B for near A, B -/
def StepU : Prop := ∀ U ∈ 𝓝 (1 : SO3), ∃ e : ℝ, 0 < e ∧ ∀ A B : SO3, NearM e A.1 B.1 → A⁻¹ * B ∈ U

/-- T2: the Gram-Schmidt process on an explicit matrix near a map to SO(3) (Q need not be explicit or continuous) -/
def ExplSO : Prop := ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (A : Basic E H → Matrix (Fin 3) (Fin 3) ℝ) (Q : Basic E H → SO3),
  (∀ i j, Expl E H fun y => A y i j) → (∀ y, NearM d (A y) (Q y).1) → ∃ Q' : Basic E H → SO3, (∀ i j, Expl E H fun y => (Q' y).1 i j) ∧ ∀ y, NearM e (Q' y).1 (Q y).1

/-- T3: on a compact set a null-homotopic map to SO(3) is joined to 1 by finitely many small steps, each near a matrix of polynomials over Q -/
def CompactSteps : Prop := ∀ (s : Type) [Fintype s] (C : Set (s → ℝ)), IsCompact C → ∀ M : C(C, SO3), M.Nullhomotopic → ∀ e : ℝ, 0 < e →
  ∃ (m : ℕ) (R : ℕ → C → SO3) (p : ℕ → Fin 3 → Fin 3 → MvPolynomial s ℚ), (∀ y, R 0 y = 1) ∧ (∀ y, R m y = M y) ∧ (∀ k < m, ∀ y, NearM e (R k y).1 (R (k + 1) y).1) ∧
    ∀ k y, NearM e (fun i j => MvPolynomial.aeval y.1 (p k i j)) (R k y).1

end PT4.Jc
