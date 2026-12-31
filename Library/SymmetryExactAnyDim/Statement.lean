/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorEverySpace.Definitions
public import Library.SymmetryNoMirror.Defs
public import Library.Classes.Model
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Lattice
public import Mathlib
public import Library.Polar.SpaceDc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Only bookkeeping is proved here. `symDim4`: at d = 4 the statement `SymDim 4` is the text `PT4.Equi.Second`: the words for mirrors, for "no reflection fixes a point" and for the clause (d) agree by definition; the conclusion has, for no marked faces, an empty clause (c) and an empty list e, which are added or left out.

Notes on the statements. Ed d = EuclideanSpace R (Fin d); rho : G -> the linear isometries of Ed d; G finite, rho injective: "G is a finite group of linear isometries of R^d". `IsMirror r`: r is the orthogonal reflection in a hyperplane through 0. `NoFix rho S`: no g with rho g a mirror fixes a point of S. `SymPoly rho S N`: there are a d-polytope v with more than N vertices, s : G -> combAut v an isomorphism onto the group of ALL automorphisms of the face lattice (a), a homeomorphism Th : Cls v -> S with Th (g c) = g Th c (b), and realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a) (d). `Cls v` is the space of the classes of ALL realizations of v. `SymDim d`: this for all finite G, injective rho, non-empty basic S over Q with a basic action, NoFix, all N. `MirDim d` (Theorem B): for every non-empty basic S and every N there are a d-polytope v with more than N vertices, a homeomorphism Th : Cls v -> S, an automorphism s /= 1 such that 1 and s are ALL automorphisms, a mirror r of R^d and realizations W y in the class y, continuous in y, with r (W y a) = W y (s a) for all y and a: the mirror r carries W y to itself and acts on the names as s; so s fixes every class. For d = 4 it is false (S one point, N = 9): `PT4.Equi.break_mirror`. Ed d = EuclideanSpace R (Fin d); rho : G -> the linear isometries of Ed d; G finite, rho injective: "G is a finite group of linear isometries of R^d". `IsMirror r`: r is the orthogonal reflection in a hyperplane through 0. `NoFix rho S`: no g with rho g a mirror fixes a point of S. `SymPoly rho S N`: there are a d-polytope v with more than N vertices, s : G -> combAut v an isomorphism onto the group of ALL automorphisms of the face lattice (a), a homeomorphism Th : Cls v -> S with Th (g c) = g Th c (b), and realizations W y in the class y, continuous in y, with rho g (W y a) = W (g y) (s g a) (d). `Cls v` is the space of the classes of ALL realizations of v. `SymDim d`: this for all finite G, injective rho, non-empty basic S over Q with a basic action, NoFix, all N. `MirDim d` (Theorem B): for every non-empty basic S and every N there are a d-polytope v with more than N vertices, a homeomorphism Th : Cls v -> S, an automorphism s /= 1 such that 1 and s are ALL automorphisms, a mirror r of R^d and realizations W y in the class y, continuous in y, with r (W y a) = W y (s a) for all y and a: the mirror r carries W y to itself and acts on the names as s; so s fixes every class. For d = 4 it is false (S one point, N = 9): `PT4.Equi.break_mirror`.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Symmetry exact any dim: statement

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G

namespace PT4.Syd

open PU6 (IsPolytope IsCombIso IsProjIso)

section

variable {G : Type} [Group G] {d : ℕ}

/-- no reflection in G fixes a point of S -/
def NoFix (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (S : Type) [MulAction G S] : Prop := ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y

/-- (d): realizations in all classes that the given isometries permute -/
def Geo (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (S : Type) [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ) (s : G → Equiv.Perm V) (Θ : Cls v ≃ₜ S) : Prop :=
  ∃ W : S → Real v, Continuous W ∧ (∀ y, Θ (cl (W y)) = y) ∧ ∀ g y a, ρ g (pE ((W y).1 a)) = pE ((W (g • y)).1 (s g a))

/-- THE CONCLUSION OF THEOREM A for one number N: (a), (b), (d) -/
def SymPoly (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (S : Type) [TopologicalSpace S] [MulAction G S] (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* PT4.Grp.combAut v) (Θ : Cls v ≃ₜ S),
    N < Fintype.card V ∧ IsPolytope v ∧
    (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧ Geo ρ S v (fun g => (s g : Equiv.Perm V)) Θ

end

/-- THEOREM A in the dimension d -/
def SymDim (d : ℕ) : Prop := ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)), Function.Injective ρ → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty →
  (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → NoFix ρ S → ∀ N : ℕ, SymPoly ρ S N

/-- the statement in each dimension `d ≥ 4` -/
def SymAll : Prop := ∀ d, 4 ≤ d → SymDim d

end PT4.Syd
