/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Fields.OnePoint
public import NamelessShapes.Fields.RationalMatrices
public import NamelessShapes.RankBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
corollary_F2. By `small_group` the group G is isomorphic to a group of d x d matrices with rational entries in which no element fixes a hyperplane, except 1. Rational numbers are in K. Use `corollary_F1`.
corollary_F3. The group {1,-1}^r is isomorphic to the group of the diagonal matrices diag(q_1, .., q_r, q_1 .. q_r) of size r + 1 (`sign_group`), and `corollary_F1` gives the polytope. The lower bound is the theorem `least_dimension` (RankBound.lean): if all realizations of a d-polytope are projectively equivalent with their names and its group of automorphisms contains {1,-1}^r, r >= 3, then d >= r + 1.

=== STATEMENTS
"The least field K" means: for each subfield L of R, the polytope has a realization with all coordinates in L if and only if K is contained in L.
* corollary_F2 (Corollary 4.5 of the paper) : Let G be a finite group, K a subfield of R of finite degree over Q and d >= 4, |G| <= d + 1. For each N there is a d-polytope with more than N vertices whose realizations are all projectively equivalent with their names, whose group of automorphisms is isomorphic to G and whose least field is K.
* corollary_F3 (Corollary 4.6 of the paper) : Let r >= 3 and let K be a subfield of R of finite degree over Q. The number r + 1 is the least d for which there is a d-polytope whose realizations are all projectively equivalent with their names, whose group of automorphisms contains a group isomorphic to {1,-1}^r and whose least field is K. For each N there is such an (r+1)-polytope with more than N vertices whose group of automorphisms is isomorphic to {1,-1}^r.
Reader verdict: `corollary_F2` SAME as Corollary 4.5. `corollary_F3` STRONGER than the first sentence of Corollary 4.6; its second part is the second sentence.
-/

/-! # Fields of realization with a group: every group and every number field -/

open Module Set

namespace NamelessShapes.Fields

open NamelessShapes.Challenge

/-- **Corollary 4.5.** Let `G` be a finite group, let `K` be a subfield of `ℝ` of finite degree over `ℚ`, and let `d ≥ 4` and `d ≥ |G| - 1`. For each `N` there is a `d`-polytope with more than `N` vertices, with exactly one class with names and with a group of automorphisms isomorphic to `G`, that has a realization over a subfield `L` of `ℝ` if and only if `K ⊆ L`.
Hand proof: `corollary_F1` for the matrices of `small_group`, whose entries are rational. -/
theorem corollary_F2 (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ) (hd : 4 ≤ d) (hG : Nat.card G ≤ d + 1) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L := by
  obtain ⟨A, hA, hK, hr⟩ := small_group G hd hG
  obtain ⟨V, fV, v, s, h1, h2, h3, h4, -⟩ := corollary_F1 d hd G K A hA (hK K) hr N
  exact ⟨V, fV, v, h1, h2, h3, ⟨s⟩, h4⟩

/-- **Corollary 4.6.** Let `r ≥ 3` and let `K` be a subfield of `ℝ` of finite degree over `ℚ`. The least dimension of a polytope with exactly one class with names, with a subgroup isomorphic to `(C_2)^r` in its group of automorphisms and with the least field of realization `K` is `r + 1`. For each `N` there is such an `(r+1)`-polytope with more than `N` vertices whose group of automorphisms is isomorphic to `(C_2)^r`.
Hand proof: `corollary_F1` for the diagonal matrices of `sign_group`; the lower bound is `least_dimension`. -/
theorem corollary_F3 (r : ℕ) (hr : 3 ≤ r) (K : Subfield ℝ) [FiniteDimensional ℚ K] :
    IsLeast {d : ℕ | ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ (∃ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L} (r + 1) ∧
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L := by
  have ex : ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L := fun N => by
    obtain ⟨A, hA, hK, h⟩ := sign_group r
    obtain ⟨V, fV, v, s, h1, h2, h3, h4, -⟩ := corollary_F1 (r + 1) (by omega) (Fin r → ℤˣ) K A hA (hK K) h N
    exact ⟨V, fV, v, h1, h2, h3, ⟨s⟩, h4⟩
  refine ⟨⟨?_, ?_⟩, ex⟩
  · obtain ⟨V, fV, v, -, h2, h3, ⟨s⟩, h4⟩ := ex 0
    exact ⟨V, fV, v, h2, h3, ⟨s.toMonoidHom, s.injective⟩, h4⟩
  · rintro d ⟨V, fV, v, h2, h3, ⟨φ, hφ⟩, -⟩
    exact (Reflections.least_dimension r hr).1 d V v h2 h3 φ hφ

end NamelessShapes.Fields
