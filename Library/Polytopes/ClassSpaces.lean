/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Main
public import Library.Universal.Normal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

WHICH SPACES ARE SPACES OF CLASSES OF 4-POLYTOPES: products, finite disjoint unions, spheres, tori, exactly k prescribed components.
(0) By `basic_is_space` and `G2_all`: a space X is homeomorphic to some M(v), v a 4-polytope, exactly if X is not empty and homeomorphic to a basic set over ℚ. So it is enough to work with basic sets.
(1) Substitution of polynomials, finite intersection and product keep basic sets: put the conditions together.
(2) S ⊂ ℝ^ν, T ⊂ ℝ^μ: in ℝ^(ν+μ+1) take t(1-t) = 0, (1-t)f(x) = 0 and (1-t)p(x)+t > 0 for the conditions f = 0, p > 0 of S, the same with t and 1-t exchanged for T, and t x_i = 0, (1-t) y_j = 0. The part t = 0 is S × {0} and the part t = 1 is {0} × T; both are open and closed. So this is the disjoint union. Induction on the number of parts.
(3) The sphere is the basic set Σ x_i^2 = 1; a torus is a product of circles.
(4) For connected X_i the map to the index is locally constant with connected fibres, so its fibres are the connected components.
(5) The class map Real v → M(v) is continuous; so realizations in different components of M(v) are in different components of the space of all realizations.

Notes on the statements. `Cls v` = ALL realizations with names of the face lattice of v modulo projective maps, with the quotient topology. `Shape X`: for EACH N there is a 4-polytope with more than N vertices whose space of classes is homeomorphic to X. `components_exact`: the number of connected components is exactly k, and the component number i is homeomorphic to the prescribed X i.

=== STATEMENTS
* BS, bs_cls : Words. A d-polytope is given by the finite list of its vertices in R^d: points in convex position, affine span R^d, each vertex listed once; the vertices have names. A face is the set of the vertices at which an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope with the same names and the same faces (sets of names). Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology of the space of ALL realizations. A basic set over Q in R^s (s a finite index set) is the set of the real points at which finitely many polynomials with rational coefficients are 0 and finitely many are > 0. A topological space X OCCURS if for each number N there is a 4-polytope v with more than N vertices such that M(v) is homeomorphic to X. (1) (`shape_iff`, this file) A topological space X occurs if and only if X is not empty and X is homeomorphic to a basic set over Q. (2) (`sigma_shape`, this file) A disjoint union of finitely many, and at least one, spaces that occur is a space that occurs. (3) (`torus_shape`, this file) Each finite product of spheres S^(n_i), n_i >= 0, occurs, where S^(n_i) is the unit sphere in R^(n_i + 1). So S^0 (two points), the spheres of all dimensions and the tori occur. The empty product is one point, and it is included. (4) (`components_exact`, this file) For k >= 1 connected spaces X_1, .., X_k, each homeomorphic to a basic set over Q, and each N there is a 4-polytope v with more than N vertices such that M(v) has exactly k connected components, and there is a bijection of the indices 1, .., k with the components such that the component of the index i is homeomorphic to X_i. (5) Let K be a finite simplicial complex, given by a set of faces (sets of vertices out of 1, .., n), and let Gr K be its geometric realization: the points x of the standard simplex in R^n for which the set of the i with x_i not 0 is contained in a member of K. If Gr K is not empty, then for each N there is a 4-polytope v with more than N vertices such that M(v) is homotopy equivalent to Gr K. Also in this file.
-/

/-! # Polytopes: class spaces

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Spc

export PT4.G (Real)

end PT4.Spc

open MvPolynomial

namespace PT4.Spc

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-- X is homeomorphic to a basic set over ℚ (it can be empty) -/
def BS (X : Type) [TopologicalSpace X] : Prop := ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), Basic S ∧ Nonempty (S ≃ₜ X)

/-- the space of classes of a polytope of any dimension is a basic set -/
theorem bs_cls {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : BS (Cls v) := by
  obtain ⟨ν, S, G, Θ, hI, -, ⟨h1, h2⟩, -⟩ := G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  exact ⟨ν, hI.finν, S, hI.basic, ⟨(⟨Θ, h1, h2⟩ : Cls v ≃ₜ S).symm⟩⟩

/-! ## 1. Basic sets: substitution, intersection -/
theorem basic_eq {ν : Type} (f : MvPolynomial ν ℚ) : Basic {x : ν → ℝ | aeval x f = 0} := ⟨{f}, ∅, by ext; simp⟩

theorem basic_lt {ν : Type} (f : MvPolynomial ν ℚ) : Basic {x : ν → ℝ | 0 < aeval x f} := ⟨∅, {f}, by ext; simp⟩

theorem basic_univ {ν : Type} : Basic (Set.univ : Set (ν → ℝ)) := ⟨∅, ∅, by ext; simp⟩

theorem basic_inter {ν : Type} {S T : Set (ν → ℝ)} (hS : Basic S) (hT : Basic T) : Basic (S ∩ T) := by
  classical
  obtain ⟨E, P, rfl⟩ := hS
  obtain ⟨E', P', rfl⟩ := hT
  refine ⟨E ∪ E', P ∪ P', ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨fun f h => h.elim (a f) (c f), fun f h => h.elim (b f) (d f)⟩
  · rintro ⟨a, b⟩; exact ⟨⟨fun f h => a f (.inl h), fun f h => b f (.inl h)⟩, fun f h => a f (.inr h), fun f h => b f (.inr h)⟩

theorem basic_iInter {ν ι : Type} [Finite ι] {S : ι → Set (ν → ℝ)} (h : ∀ i, Basic (S i)) : Basic (⋂ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, Basic (⋂ i ∈ s, S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using basic_univ
    | insert a s ha ih => rw [Finset.set_biInter_insert]; exact basic_inter (h a) ih
  simpa using key Finset.univ

end PT4.Spc
