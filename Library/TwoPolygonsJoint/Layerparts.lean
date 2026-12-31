/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The parts of lemma 15, in the form that the end proof needs.

The file has definitions only: the statement JointIfC, the class of functions (FunCls), the statements of the parts of the end proof, and the structure of a family with one table. There is nothing to prove in it.

Notes on the statements. The class F is a set of functions on a bare type S, closed under the operations of the text ("explicit functions"): constants that are real algebraic, sum, product, inverse of a function without a zero, square root of a positive function. Two uses: the explicit functions on a closed basic set, and the continuous functions on a compact one. `Tri`: a 3-dimensional polytope with 0 inside, all proper faces simplices, edge graph connected. `Pth`: a finite path of bodies, consecutive ones transversal with a list that does not depend on y.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: layerparts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

/-- a class of functions on S with the operations of the text -/
structure FunCls {S : Type} (F : Set (S → ℝ)) : Prop where
  con : ∀ a : ℝ, IsAlgebraic ℚ a → (fun _ => a) ∈ F
  add : ∀ f ∈ F, ∀ g ∈ F, (fun y => f y + g y) ∈ F
  mul : ∀ f ∈ F, ∀ g ∈ F, (fun y => f y * g y) ∈ F
  inv : ∀ f ∈ F, (∀ y, f y ≠ 0) → (fun y => (f y)⁻¹) ∈ F
  sqrt : ∀ f ∈ F, (∀ y, 0 < f y) → (fun y => Real.sqrt (f y)) ∈ F

variable {S : Type}

/-- the entries of a family of turns are in the class -/
def EntM (F : Set (S → ℝ)) (M : S → SO3) : Prop := ∀ i j, (fun y => (M y).1 i j) ∈ F

/-- M is a product of finitely many steps in the class, as small as we like -/
def Sm (F : Set (S → ℝ)) (M : S → SO3) : Prop := ∀ U ∈ 𝓝 (1 : SO3), ∃ (m : ℕ) (R : ℕ → S → SO3), (∀ k, k ≤ m → EntM F (R k)) ∧ (∀ y, R 0 y = 1) ∧ (∀ y, R m y = M y) ∧ ∀ k, k < m → ∀ y, (R k y)⁻¹ * R (k + 1) y ∈ U

variable {s : Type}

end PT4.Jc
