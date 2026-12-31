/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Bridge
public import Library.BasicSys.Any

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

EXACTLY k CLASSES WITH PRESCRIBED FIELDS. `basic_classes`: each basic set S over Q in R^s is the set of the classes (with names) of the realizations of one 4-polytope, and the class of y has a member over a subfield L of R exactly if all y_i are in L. `k_numbers`: for different real algebraic numbers t_1, .., t_k there is one combinatorial type of 4-polytopes with exactly k classes, and the class i has a member over L exactly if t_i is in L. `k_fields`: for subfields K_1, .., K_k of R of finite degree over Q (not all different) the same with K_i <= L.
Finite sets: let F be a finite set of real algebraic numbers and p the product of their minimal polynomials. For each root z of p that is not in F take rational numbers c, r with |z - c| < r and |t - c| > r for all t in F. Then F is the set of the x with p(x) = 0 and (x - c_z)^2 - r_z^2 > 0 for these finitely many z. So F is a basic set in R^1, and `basic_classes` applies. Fields: K_i = Q(a_i). Take a natural number r with r > |a_i - a_j| for all i, j and t_i = a_i + r i. The numbers t_i are different, and t_i is in L iff a_i is in L iff K_i <= L.

Notes on the statements. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso are the definitions. "Class with names" = realizations (w, sigma) up to projective transformations that carry named vertices to named vertices. L runs over all subfields of R. `FiniteDimensional Q (K i)` says that K_i is a number field.

=== STATEMENTS
* prim : Words. A 4-polytope is given by the finite list of its vertices in R^4: points in convex position, affine span R^4, each vertex listed once; the vertices have names. A face is the set of the vertices at which an affine form that is >= 0 on all of them is 0. Two polytopes have the same face lattice by a bijection s of the names if s carries the faces of the one to those of the other. They are projectively equivalent by s if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the name that s gives. A CLASS is a class of the polytopes with one face lattice under projective equivalence that respects the names. A class HAS A MEMBER OVER a subfield L of R if some polytope in it has all coordinates in L. A basic set over Q in R^s (s a finite index set) is the set of the real points at which finitely many polynomials with rational coefficients are 0 and finitely many are > 0. (1) For each basic set S over Q (S may be empty) and each N there are a set V of more than N names and for each y in S a 4-polytope Q_y with the names V, such that: all Q_y have the same faces; Q_y and Q_y' are projectively equivalent with names only if y = y'; every polytope with the face lattice of one Q_y is projectively equivalent with names to exactly one Q_y'; and for each subfield L of R the class of Q_y has a member over L if and only if all coordinates of y are in L. (2) For k >= 1, different real algebraic numbers t_1, .., t_k and each N there is a type of 4-polytopes with more than N vertices and exactly k classes, such that the class number i has a member over L if and only if t_i is in L. (3) For k >= 1, subfields K_1, .., K_k of R of finite degree over Q, which may be equal, and each N there is a type of 4-polytopes with more than N vertices and exactly k classes, such that the class number i has a member over L if and only if K_i is contained in L. Auxiliary: `fin_basic`: each finite set of real algebraic numbers is a basic set over Q in R^1.
-/

/-! # K fields: fin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module MvPolynomial PT4.Ari

namespace PT4.Gf

/-- the least subfield with one number of a subfield of finite degree -/
theorem prim (K : Subfield ℝ) [FiniteDimensional ℚ K] : ∃ a : ℝ, IsAlgebraic ℚ a ∧ ∀ L : Subfield ℝ, a ∈ L ↔ K ≤ L := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  refine ⟨α, ?_, fun L => ⟨fun h x hx => ?_, fun h => h α.2⟩⟩
  · have := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).algHom (K.subtype.toRatAlgHom)
    exact this
  · let S : IntermediateField ℚ K := (L.comap K.subtype).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℝ) ∈ L
      have : ((algebraMap ℚ K q : K) : ℝ) = (q : ℝ) := by simp
      rw [this]; exact SubfieldClass.ratCast_mem L q
    have le : IntermediateField.adjoin ℚ {α} ≤ S := IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact h)
    rw [hα] at le
    exact le (IntermediateField.mem_top : (⟨x, hx⟩ : K) ∈ ⊤)

end PT4.Gf
