/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.EveryDimension
public import Library.SymmetryExactAnyDim.Witness
public import Mathlib
public import Library.DimSix.Main
public import Library.SymmetryNoMirror.Defs
public import Library.Classes.Model
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Lattice
public import Library.Polar.SpaceDc
public import Library.PerClass.Core
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Library.Universal.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp
public import Library.Restrict.Main
public import Library.RestrictNoNames.Wide
public import Library.RestrictNoNames.Same
public import Library.RestrictNoNames.Sym
public import Library.RestrictNoNames.Free
public import Library.SymmetryNoMirror.DoubleCells
public import Library.PerClass.Ext
public import Library.SymmetryNoMirror.Trivial
public import Library.BasicSys.Any

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem D without marked faces, and the sentence that condition (1.1) is needed, for d = 4.

The theorem is the conjunction of three theorems. The first one is the construction with cuts and hosts. The second one and the third one are examples with a group of two elements.

=== STATEMENTS
* exact_any_dim : (1) For each d >= 4, each finite group G of linear isometries of R^d that acts by basic maps on a non-empty basic set S such that no reflection in G fixes a point of S, and each N there are a d-polytope v with more than N vertices, an isomorphism s from G to the group of all its automorphisms, a homeomorphism from the space of its classes with names to S that commutes with G, and realizations W(y) in the class of y, continuous in y, such that g takes the vertex a of W(y) to the vertex s(g)(a) of W(gy). (2) For each d >= 1 there are G and S that satisfy all hypotheses such that G has a reflection. (3) For d = 4 there are G and S that satisfy all hypotheses but the one on the reflections, for which the conclusion of (1) is false with N = 9.
-/

/-! # Symmetry exact any dim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G

namespace PT4.SyeE

open PT4.Syd

/-- (1) EVERY DIMENSION d >= 4: G is a finite group, rho an injective homomorphism into the linear isometries of R^d, S a non-empty basic set over Q with an action of G by basic maps, and no g for which rho g is a reflection fixes a point of S. Then for each N there are (`SymPoly`) a d-polytope v with more than N vertices, an isomorphism s of G onto the group of ALL automorphisms of the face lattice of v, a homeomorphism Th from the space of the classes of ALL realizations of v onto S that commutes with G, and realizations W y in the class of y, continuous in y, such that the isometry rho g carries the vertex a of W y to the vertex s g a of W (g y) -/
def ExactGroup : Prop :=
    ∀ (d : ℕ), 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)), Function.Injective ρ → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty →
      (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → NoFix ρ S → ∀ N : ℕ, SymPoly ρ S N

/-- (2) THE HYPOTHESES CAN BE MET, for each d >= 1, by a group that has a reflection -/
def HypothesesMet : Prop :=
    ∀ (d : ℕ), 1 ≤ d → ∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (S : Set (Unit → ℝ)) (_ : MulAction G S),
      Function.Injective ρ ∧ Basic S ∧ S.Nonempty ∧ (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : Unit → ℝ)) ∧ NoFix ρ S ∧ ∃ g, IsMirror (ρ g)

/-- (3) THE CONDITION ON THE REFLECTIONS CANNOT BE LEFT OUT at d = 4: some G and S as in (1), without that condition, for which the conclusion is false with N = 9 -/
def ConditionNeeded : Prop :=
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (Ed 4 ≃ₗᵢ[ℝ] Ed 4)) (S : Set (Unit → ℝ)) (_ : MulAction G S),
      Function.Injective ρ ∧ Basic S ∧ S.Nonempty ∧ (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : Unit → ℝ)) ∧ ¬ SymPoly ρ S 9

/-- THE MAIN THEOREM OF THIS FILE: prescribed symmetry group and class space in every dimension d >= 4, with the exact group; the three statements in one conjunction -/
theorem exact_any_dim : ExactGroup ∧ HypothesesMet ∧ ConditionNeeded :=
  ⟨fun d hd G _ _ ρ hρ ν _ S _ a b c e N => sym_all d hd G ρ hρ ν S a b c e N,
   met,
   needed⟩

end PT4.SyeE
