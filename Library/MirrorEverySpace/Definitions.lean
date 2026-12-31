/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryNoMirror.Defs
public import Library.Group.AbsLift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Only bookkeeping is proved here. `symDim4`: at d = 4 the statement `SymDim 4` is the text `PT4.Equi.Second`: the words for mirrors, for "no reflection fixes a point" and for the clause (d) agree by definition; the conclusion has, for no marked faces, an empty clause (c) and an empty list e, which are added or left out.

Notes on the statements. Ed d = EuclideanSpace R (Fin d); rho : G -> the linear isometries of Ed d; G finite, rho injective: "G is a finite group of linear isometries of R^d". `IsMirror r`: r is the orthogonal reflection in a hyperplane through 0. `NoFix rho S`: no g with rho g a mirror fixes a point of S. `SymPoly rho S N`: there are a d-polytope v with more than N vertices, s : G -> combAut v an isomorphism onto the group of ALL automorphisms of the face lattice (a), a homeomorphism Th : Cls v -> S with Th (g c) = g Th c (b), and realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a) (d). `Cls v` is the space of the classes of ALL realizations of v. `SymDim d`: this for all finite G, injective rho, non-empty basic S over Q with a basic action, NoFix, all N. `MirDim d` (Theorem B): for every non-empty basic S and every N there are a d-polytope v with more than N vertices, a homeomorphism Th : Cls v -> S, an automorphism s /= 1 such that 1 and s are ALL automorphisms, a mirror r of R^d and realizations W y in the class y, continuous in y, with r (W y a) = W y (s a) for all y and a: the mirror r carries W y to itself and acts on the names as s; so s fixes every class. For d = 4 it is false (S one point, N = 9): `PT4.Equi.break_mirror`. Ed d = EuclideanSpace R (Fin d); rho : G -> the linear isometries of Ed d; G finite, rho injective: "G is a finite group of linear isometries of R^d". `IsMirror r`: r is the orthogonal reflection in a hyperplane through 0. `NoFix rho S`: no g with rho g a mirror fixes a point of S. `SymPoly rho S N`: there are a d-polytope v with more than N vertices, s : G -> combAut v an isomorphism onto the group of ALL automorphisms of the face lattice (a), a homeomorphism Th : Cls v -> S with Th (g c) = g Th c (b), and realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a) (d). `Cls v` is the space of the classes of ALL realizations of v. `SymDim d`: this for all finite G, injective rho, non-empty basic S over Q with a basic action, NoFix, all N. `MirDim d` (Theorem B): for every non-empty basic S and every N there are a d-polytope v with more than N vertices, a homeomorphism Th : Cls v -> S, an automorphism s /= 1 such that 1 and s are ALL automorphisms, a mirror r of R^d and realizations W y in the class y, continuous in y, with r (W y a) = W y (s a) for all y and a: the mirror r carries W y to itself and acts on the names as s; so s fixes every class. For d = 4 it is false (S one point, N = 9): `PT4.Equi.break_mirror`.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Mirror every space: definitions

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Syd

export PT4.G (Real)

end PT4.Syd

open Module PT4.G

namespace PT4.Syd

open PU6 (IsPolytope IsCombIso IsProjIso)

export PT4.Abs (Ed)

/-- the point of EuclideanSpace with the coordinates x -/
noncomputable abbrev pE {d : ℕ} (x : Fin d → ℝ) : Ed d := WithLp.toLp 2 x

/-- the orthogonal reflection in a hyperplane through 0 -/
def IsMirror {d : ℕ} (r : Ed d ≃ₗᵢ[ℝ] Ed d) : Prop := ∃ v : Ed d, v ≠ 0 ∧ r = (Submodule.span ℝ {v})ᗮ.reflection

end PT4.Syd
