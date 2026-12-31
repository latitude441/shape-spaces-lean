/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs
public import Library.Group.Aut
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Only two elementary facts are proved: a renamed realization exists, and it is unique, so the clause (b) of `SymPoly` is an action.

Notes on the statements. Rho : G -> the linear isometries of E4 = EuclideanSpace R (Fin 4), injective, G finite: "G is a finite group of linear isometries of R^4". `NoFix rho S`: no g such that rho g is the orthogonal reflection in a hyperplane through 0 fixes a point of S. S is a topological space with an action of G; in `Second` and `Third` it is a non-empty basic set over Q (`PT4.G.Basic`) with a basic action (`BasicMap`: (1.5)); in `First` it is a finite non-empty set (discrete). Marks: J a finite set with a free action of G; the polygon number j has n j ordered vertices, p j y i is the vertex number i < n j over the point y; `Marks`: each family has one type, basic coordinates, n (g j) = n j, and p (g j) (g y) is projectively p j y, vertex by vertex. (The text asks for equality of normal forms; projective equivalence with names is the same condition for normal forms and is more general for representatives.) The conclusion `SymPoly rho n p N`: there are a 4-polytope v with more than N vertices and (a) s : G -> combAut v, an isomorphism onto the group of ALL permutations of the vertices that carry faces to faces in both directions; (b) a homeomorphism Th : Cls v -> S with Th (class of w' ) = g Th (class of w) if w' is w with the names changed by s g (w' (s g a) = w a); (c) lists e j of vertices that are a face, projectively p j (Th (class of w)), in EVERY realization w; e (g j) = s g (e j); the lists are pairwise disjoint; (d) realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a): the given isometry g carries W y to W (g y). The clause (d) is the only one that sees the isometries: (a), (b), (c) depend on the abstract group G and its actions only. `SymPolyAbs` is the conclusion without (d). `PU6.IsPolytope`, `IsCombIso`, `IsProjIso` are the predicates; Rho : G -> the linear isometries of E4 = EuclideanSpace R (Fin 4), injective, G finite: "G is a finite group of linear isometries of R^4". `NoFix rho S`: no g such that rho g is the orthogonal reflection in a hyperplane through 0 fixes a point of S. S is a topological space with an action of G; in `Second` and `Third` it is a non-empty basic set over Q (`PT4.G.Basic`) with a basic action (`BasicMap`: (1.5)); in `First` it is a finite non-empty set (discrete). Marks: J a finite set with a free action of G; the polygon number j has n j ordered vertices, p j y i is the vertex number i < n j over the point y; `Marks`: each family has one type, basic coordinates, n (g j) = n j, and p (g j) (g y) is projectively p j y, vertex by vertex. (The text asks for equality of normal forms; projective equivalence with names is the same condition for normal forms and is more general for representatives.) The conclusion `SymPoly rho n p N`: there are a 4-polytope v with more than N vertices and (a) s : G -> combAut v, an isomorphism onto the group of ALL permutations of the vertices that carry faces to faces in both directions; (b) a homeomorphism Th : Cls v -> S with Th (class of w' ) = g Th (class of w) if w' is w with the names changed by s g (w' (s g a) = w a); (c) lists e j of vertices that are a face, projectively p j (Th (class of w)), in EVERY realization w; e (g j) = s g (e j); the lists are pairwise disjoint; (d) realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a): the given isometry g carries W y to W (g y). The clause (d) is the only one that sees the isometries: (a), (b), (c) depend on the abstract group G and its actions only. `SymPolyAbs` is the conclusion without (d). `PU6.IsPolytope`, `IsCombIso`, `IsProjIso` are the predicates;

=== STATEMENTS
* BasicMap : Definitions of the words of the theorem: `IsMirror` (the reflection in a hyperplane through 0), `BasicMap`, `pol`, `SymPolyAbs`, `Geo`, `SymPoly` (the conclusion for one number N), `nM`, `pM` (no marks).
-/

/-! # Symmetry no mirror: defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Equi

export PT4.G (Real)

end PT4.Equi

open Module PT4.G

namespace PT4.Equi

open PU6 (IsPolytope IsCombIso IsProjIso)

/-- (1.5): a continuous map f on S is basic if, with further continuous coordinates e, its graph is a basic set over Q -/
def BasicMap {ν μ : Type} {S : Set (ν → ℝ)} (f : S → μ → ℝ) : Prop :=
  Continuous f ∧ ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ), Continuous e ∧ Basic (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ))

end PT4.Equi
