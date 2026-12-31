/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Polytopes, facets, basic sets and regular functions

The definitions that the files of this folder use. They are the definitions of the paper "Universality for projective realization spaces of polytopes and the joint position of marked facets", which this paper cites as [MF].

HAND PROOF. There is no argument in this file. It has six definitions: a polytope as the list of its vertices, a face as the zero set of an affine function that is `≥ 0` at the vertices, a facet as a maximal proper face, a basic set as the solutions of finitely many polynomial equations `f = 0` and
inequalities `f > 0` with rational coefficients, a regular function as one quotient of two polynomials with rational coefficients whose denominator has no zero on the domain, and the same for a function on a set of points.

FIDELITY. This is a support file and it states no printed result. The definitions are those of the paper on marked facets, in this form: a facet is `≠` the whole polytope and is maximal with this property, and a regular function has one quotient on the whole
domain, not one quotient near each point.
-/

namespace MarkedFacets.LargeLayouts.Notions

open MvPolynomial Module Matrix

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
The empty face and the whole polytope are faces. -/
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- `Z` is the set of the vertices of a facet: a maximal proper face. -/
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational
coefficients. -/
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

/-- The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no
zero on `X`. -/
def IsRegular {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) : Prop := ∃ p q : MvPolynomial ν ℚ, ∀ x, aeval (co x) q ≠ 0 ∧ f x = aeval (co x) p / aeval (co x) q

/-- A function on a set `S` of points of `ℝ^ν` is regular. -/
def IsRegularOn {ν : Type} (S : Set (ν → ℝ)) (f : S → ℝ) : Prop := IsRegular (Subtype.val : S → ν → ℝ) f

end MarkedFacets.LargeLayouts.Notions
