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
The file holds a part of the argument that follows: only the facts that are used in this repository.

`NullS M`: M : S -> SO(3) is joined to a constant c by a continuous homotopy H on [0,1] x S whose nine entries have semialgebraic graphs over the real algebraic numbers. `NullFrameS g h`: `NullFrame g h`, with semialgebraic frame data and with `NullS M`.

Null-homotopic by a semialgebraic homotopy, definitions.

The file has definitions and one lemma. `nullFrameS_nullFrame`: the frame data and the homotopy of NullFrameS are frame data and a homotopy as NullFrame asks; the homotopy on [0,1] x S is one between M and the constant map.

Notes on the statements. `NullFrameS g h` implies `NullFrame g h`. The constant c is any matrix of SO(3); its entries are algebraic because the graph of H is semialgebraic.

=== STATEMENTS
* GrfT, NullS : The words semialgebraic null-homotopy and the statement `JointIfS`.
* SmallStepsS : Approx and `NullS M` give finitely many explicit steps in U from the constant c to M.
-/

/-! # Two polygons joint all: null defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Jc

open PT4.Dm PT4.Fp

/-- the graph of a function of (t, y), t in [0,1] -/
def GrfT {k : Type} {S : Set (k → ℝ)} (f : ℝ → S → ℝ) : Set ((k ⊕ Unit) ⊕ Unit → ℝ) :=
  {z | ∃ y : S, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = Sum.elim (Sum.elim y.1 fun _ => t) fun _ => f t y}

/-- (SN) for one map: a semialgebraic null-homotopy -/
def NullS {k : Type} {S : Set (k → ℝ)} (M : C(S, SO3)) : Prop :=
  ∃ (c : SO3) (H : ℝ → S → SO3), ContinuousOn (fun p : ℝ × S => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ) ∧ (∀ i j, SAlg (GrfT fun t y => (H t y).1 i j)) ∧ (∀ y, H 0 y = c) ∧ ∀ y, H 1 y = M y

/-- Lemma 13, steps (2) and (3) -/
def SmallStepsS : Prop := Approx → ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), IsClosed (Basic E H) → ∀ M : C(Basic E H, SO3), (∀ i j, Expl E H fun y => (M y).1 i j) → NullS M → ∀ U ∈ 𝓝 (1 : SO3),
  ∃ (c : SO3) (m : ℕ) (R : Fin (m + 1) → Basic E H → SO3), (∀ i j, IsAlgebraic ℚ (c.1 i j)) ∧ (∀ k i j, Expl E H fun y => (R k y).1 i j) ∧ (∀ y, R 0 y = c) ∧ (∀ y, R (Fin.last m) y = M y) ∧ ∀ (k : Fin m) y, (R k.castSucc y)⁻¹ * R k.succ y ∈ U

end PT4.Jc
