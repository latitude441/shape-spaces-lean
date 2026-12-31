/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge
public import Library.Polytopes.EveryRegularMapIsAFacetMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Every regular map is the map from the shapes of a polytope to the shapes of a facet, with and without names, exactly in the dimensions d >= 5

=== HAND PROOF
Let d >= 5 and let f : S -> T be regular. Theorem A in dimension d - 1 >= 4 for the trivial group, the set T and no marked face gives a (d-1)-polytope Q without an automorphism other than 1, whose shape space has coordinates Psi onto T that are regular in both directions. So there are realizations W(z), z in T, with regular coordinates, and the family W(f(y)), y in S, is regular.
Theorem A in dimension d for the trivial group, the set S and this family at one marked face gives a d-polytope P without an automorphism other than 1 with coordinates Theta onto S, whose marked face has the shape W(f(y)) over y. So in every realization w the shape of this face is the point Psi^(-1)(f(Theta[w])). The face has dimension d - 1, so it is a facet.
If the only automorphism is 1, a projective map between two realizations that takes vertices to vertices by a bijection of the names makes this bijection an automorphism, so it is 1. So the classes without names are the classes with names, with the same topology, for P and for Q.
Let d <= 4. Take the identity of a set with two points. Its facet Q would be a (d-1)-polytope with exactly two classes, and a polytope of dimension at most 3 never has exactly two classes. So the statement is false.
The proof in Lean is the library theorem `PT4.Mp.every_map`, part (3); here its words are changed to those of `Challenge.lean`.

=== FIDELITY
* `regular_maps_without_names`: the words polytope, realization, class with and without names, facet, marked face, automorphism, basic set and regular function are those of `Challenge.lean`. `N` is one number for P and for Q.
* `IsRegularMap f`: each coordinate of f is one quotient of two polynomials with rational coefficients whose denominator has no zero on S.
* `IsRegularBothWays Theta`: each coordinate of Theta([w]) is one quotient of two polynomials with rational coefficients in the coordinates of the realization w, whose denominator has no zero on the realizations; and there is a choice of one realization in each class whose coordinates are regular functions on S.
* `HasFaceShape Q w e c`: the list e is a marked face of w with the shape of a realization of Q, and each realization of Q with this shape is in the class c. "The shape of the facet e is the point c of M(Q)". The clause on `IsFacet` says that the names in e are the vertices of a facet of P, and a face is a facet in all realizations or in none.
* "M_0(P) = M(P)": the homeomorphisms Theta_0 and Psi_0 on the spaces without names have the same value as Theta and Psi at the class of each realization.
* "For d <= 4 the statement is false" is the direction from left to right of the equivalence, with the clauses of the statement as they stand here.
* No cited theorem is a hypothesis: Theorem B of the companion paper is not used.
* The Lean statement was read alone, without comments, proofs and the printed text, and then compared with the print, by AI readers: SAME.

=== STATEMENTS
`regular_maps_without_names`
-/

open MvPolynomial

namespace NamelessShapes.RegularMaps

open NamelessShapes.Challenge

/-- A map between two sets of points is regular: each coordinate is a regular function. -/
def IsRegularMap {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : S → T) : Prop := ∀ k, Challenge.IsRegular fun y => (f y).1 k

/-- The homeomorphism `Θ` from the shape space with names to `S` is regular in both directions: the point `Θ [w]` is a regular function of the coordinates of the realization `w`, and some choice `W` of one realization in each class has coordinates that are regular functions on `S`. -/
def IsRegularBothWays {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ k, ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
      (Θ (cls w)).1 k = aeval (fun a : V × Fin d => w.1 a.1 a.2) p / aeval (fun a : V × Fin d => w.1 a.1 a.2) q) ∧
    ∃ W : S → Realization v, (∀ y, cls (W y) = Θ.symm y) ∧ ∀ a k, Challenge.IsRegular fun y => (W y).1 a k

/-- The list `e` is a marked face of `w` with the shape of a realization of `Q`, and each realization of `Q` with this shape is in the class `c`. -/
def HasFaceShape {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) (c : ShapeSpace Q) : Prop :=
  (∃ F : Realization Q, IsMarkedFace F.1 w e) ∧ ∀ F : Realization Q, IsMarkedFace F.1 w e → cls F = c

/-- The same for the classes without names. -/
def HasFaceShape₀ {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) (c : ShapeSpace₀ Q) : Prop :=
  (∃ F : Realization Q, IsMarkedFace F.1 w e) ∧ ∀ F : Realization Q, IsMarkedFace F.1 w e → cls₀ F = c

/-- The statement for one dimension `d`. For each regular map `f : S → T` between non-empty basic sets and each `N` there are a `d`-polytope `P` and a `(d-1)`-polytope `Q`, each with more than `N` vertices and with no automorphism other than `1`, a marked facet `e` of `P` of the type of `Q`, and homeomorphisms
`Θ : M(P) → S` and `Ψ : M(Q) → T`, regular in both directions, such that in every realization `w` of `P` the shape of the facet `e` is the point `Ψ⁻¹(f(Θ[w]))`. The maps `Θ₀` and `Ψ₀` are the same homeomorphisms on the spaces without names, and there too the shape of the facet `e` is `Ψ₀⁻¹(f(Θ₀[w]))`. -/
def EveryRegularMap (d : ℕ) : Prop :=
  ∀ (ν μ : Type) [Finite ν] [Finite μ] (S : Set (ν → ℝ)) (T : Set (μ → ℝ)), IsBasic S → S.Nonempty → IsBasic T → T.Nonempty → ∀ f : S → T, IsRegularMap f → ∀ N : ℕ,
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (Q : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace Q ≃ₜ T) (Θ₀ : ShapeSpace₀ P ≃ₜ S) (Ψ₀ : ShapeSpace₀ Q ≃ₜ T),
      (r + 1 = d ∧ IsPolytope P ∧ IsPolytope Q ∧ N < Fintype.card V ∧ N < Fintype.card I) ∧ (Aut P = ⊥ ∧ Aut Q = ⊥) ∧ IsFacet P (Set.range e) ∧
      (IsRegularBothWays Θ ∧ IsRegularBothWays Ψ) ∧ (∀ w : Realization P, HasFaceShape Q w.1 e (Ψ.symm (f (Θ (cls w))))) ∧
      (∀ w, Θ₀ (cls₀ w) = Θ (cls w)) ∧ (∀ w, Ψ₀ (cls₀ w) = Ψ (cls w)) ∧ ∀ w : Realization P, HasFaceShape₀ Q w.1 e (Ψ₀.symm (f (Θ₀ (cls₀ w))))

/-- A polytope whose only automorphism is `1`, in the two ways to say it. -/
theorem aut_bot {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (h : ∀ σ : V ≃ V, IsCombIso v v σ → σ = Equiv.refl V) : Aut v = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => h σ hσ

/-- **Regular maps without names.** Words: "Let `d ≥ 5`, let `f : S → T` be a regular map between non-empty basic sets, and let `N` be a natural number. There are a `d`-polytope `P` and a `(d-1)`-polytope `Q`, each with more than `N` vertices and with no automorphism other than `1`, a marked facet `e` of `P` of the type of `Q`, and homeomorphisms
`Θ : M(P) → S` and `Ψ : M(Q) → T`, regular in both directions, such that in every realization `w` of `P` the shape of the facet `e` is the point `Ψ⁻¹(f(Θ([w])))` of `M(Q)`. Since `M₀(P) = M(P)` and `M₀(Q) = M(Q)`, the same holds for the shapes without names. For `d ≤ 4` the statement is false."
Hand proof and fidelity: see the header. -/
theorem regular_maps_without_names (d : ℕ) : EveryRegularMap d ↔ 5 ≤ d := by
  constructor
  · intro h
    obtain ⟨I, -, fI, -, r, Q, -, -, -, Ψ, -, -, ⟨rfl, -, a, -⟩, -⟩ := h _ _ _ _ PT4.Hd.two_basic PT4.Hd.two_ne PT4.Hd.two_basic PT4.Hd.two_ne id (fun k => PT4.G.reg_coord _ k) 0
    have := (PT4.G.k_occurs_iff r 2 le_rfl).1 ⟨I, fI, Q, a, (Nat.card_congr Ψ.toEquiv).trans PT4.Hd.two_card⟩
    omega
  · intro hd ν μ _ _ S T hS neS hT neT f hf N
    obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    obtain ⟨I, V, fI, fV, Q, P, e, Θ, Ψ, c1, c2, ⟨a1, a2, a3, a4, a5, ρ, a6, a7⟩, b1, b2, Θ₀, Ψ₀, ρ₀, b3, b4, b5, b6⟩ :=
      (PT4.Mp.every_map.2.2.1 D).2 hd ν μ S T hS neS hT f hf N
    refine ⟨I, V, fI, fV, D, Q, P, e, Θ, Ψ, Θ₀, Ψ₀, ⟨rfl, a2, a1, c2, c1⟩, ⟨aut_bot b1, aut_bot b2⟩, (PT4.Hd.face_facet_dim a1 a2 a3).2.1, ⟨a4.1, a5.1⟩, fun w => ⟨(a6 w).1, fun F hF => ?_⟩, b3, b4, fun w => ⟨(b5 w).1, fun F hF => ?_⟩⟩
    · have h1 : ρ (cls w) = cls F := (a6 w).2 F hF
      have h2 : Ψ (ρ (cls w)) = f (Θ (cls w)) := a7 (cls w)
      rw [h1] at h2
      exact Ψ.injective (h2.trans (Ψ.apply_symm_apply _).symm)
    · have h1 : ρ₀ (cls₀ w) = cls₀ F := (b5 w).2 F hF
      have h2 : Ψ₀ (ρ₀ (cls₀ w)) = f (Θ₀ (cls₀ w)) := b6 (cls₀ w)
      rw [h1] at h2
      exact Ψ₀.injective (h2.trans (Ψ₀.apply_symm_apply _).symm)

end NamelessShapes.RegularMaps
