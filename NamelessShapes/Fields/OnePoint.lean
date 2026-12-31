/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Fields.FieldsWithGroup
public import Library.KFields.Fin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
one_point. Let S be the point kappa of the line, with the trivial action. S is basic, because one polynomial equation and two strict inequalities over Q isolate kappa. Each element of G fixes the point, so the hypothesis of `fields_with_group` says that no element of G fixes a hyperplane. The shape space is homeomorphic to S, so it has one point. If the realization w has coordinates in L, then so has Theta(class of w) = kappa, because it is a quotient of two polynomials with rational coefficients in the coordinates of w. If kappa is in L, then the coordinates of W(kappa) are in L, because they are quotients of such polynomials in kappa. An element g fixes the point, so it takes W(kappa)_a to W(kappa)_(s(g)a).
corollary_F1. A subfield K of R of finite degree over Q is Q(kappa) for some kappa in K (theorem on the primitive element), and kappa is in L if and only if K is contained in L.

=== STATEMENTS
* one_point : Let d >= 4, let kappa be a real algebraic number and let the finite group G act on R^d faithfully by linear maps whose matrices have entries in Q(kappa), such that no element of G fixes each point of a hyperplane (the identity is not counted). For each N there are a d-polytope v with more than N vertices, an isomorphism s from G to Aut(v) and a realization w such that: all realizations of v are projectively equivalent with their names; for each subfield L of R, v has a realization with all coordinates in L if and only if kappa is in L; the coordinates of w are in each subfield that contains kappa; and the linear map g takes the vertex a of w to the vertex s(g)a of w.
* fields_one_point : The first conclusions of `one_point`, without the realization that the group keeps.
* corollary_F1 : The statement one_point for a subfield K of R of finite degree over Q in the place of kappa: "kappa is in L" becomes "K is contained in L", and the realization w has all coordinates in K. This is Corollary 4.4 of the paper.
Reader verdict: `corollary_F1` SAME as Corollary 4.4, `one_point` SAME for K = Q(kappa).
-/

/-! # Fields of realization with a group: one class -/

open Module Set

namespace NamelessShapes.Fields

open NamelessShapes.Challenge NamelessShapes.RegularMaps

/-- **One class, with the realization that `G` keeps.** Let `d ≥ 4`, let `κ` be a real algebraic number, and let the finite group `G` act faithfully on `ℝ^d` by matrices with entries in `ℚ(κ)` such that no element of `G` other than `1` fixes each point of a hyperplane. For each `N` there is a `d`-polytope with more than `N` vertices, with exactly one class with names, with a group of automorphisms isomorphic to `G` by `s`, that has a realization over a subfield `L` of `ℝ` if and only if `κ ∈ L`. Some realization has its coordinates in each `L` that contains `κ`, and the matrices of `G` permute its vertices by `s`.
Hand proof: `fields_with_group` for the basic set with the one point `κ` and the trivial action; the details are at the top of the file. -/
theorem one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧
      (∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L) ∧
      ∃ w : Realization v, (∀ L : Subfield ℝ, κ ∈ L → ∀ a k, w.1 a k ∈ L) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a) := by
  let S : Set (Unit → ℝ) := {z | z () = κ}
  let _ : MulAction G S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hS : IsBasic S := PT4.Syd.pt_basic hκ
  let o : S := ⟨fun _ => κ, rfl⟩
  have kS : Challenge.IsRegular fun _ : S => κ := by
    have e : (fun _ : S => κ) = fun y : S => y.1 () := funext fun y => y.2.symm
    rw [e]; exact PT4.G.reg_coord (Subtype.val : S → Unit → ℝ) ()
  have SS : Subsingleton S := ⟨fun a b => Subtype.ext (funext fun _ => a.2.trans b.2.symm)⟩
  obtain ⟨V, fV, v, s, Θ, W, h1, h2, h3, h4, h5, h6, h7⟩ := fields_with_group d hd G κ A hA hK Unit S hS ⟨o.1, o.2⟩
    (fun g k => PT4.G.reg_coord (Subtype.val : S → Unit → ℝ) k) kS (fun g h => (hr g h).elim) N
  have wL : ∀ L : Subfield ℝ, κ ∈ L → ∀ a k, (W o).1 a k ∈ L := fun L h a k => PT4.G.Reg.mem (h5 a k) L (x := o) fun _ => h
  refine ⟨V, fV, v, s, h1, h2, Θ.injective.subsingleton, fun L => ⟨?_, fun h => ⟨W o, wL L h⟩⟩, W o, wL, fun g a => h6 g o a⟩
  rintro ⟨w, hw⟩
  have h8 : (Θ (cls w)).1 () ∈ L := PT4.G.Reg.mem (h3.1 ()) L (x := w) fun p => hw p.1 p.2
  rwa [show (Θ (cls w)).1 () = κ from (Θ (cls w)).2] at h8

/-- **One class.** Let `d ≥ 4`, let `κ` be a real algebraic number, and let the finite group `G` act faithfully on `ℝ^d` by matrices with entries in `ℚ(κ)` such that no element of `G` other than `1` fixes each point of a hyperplane. For each `N` there is a `d`-polytope with more than `N` vertices, with exactly one class with names and with a group of automorphisms isomorphic to `G`, that has a realization over a subfield `L` of `ℝ` if and only if `κ ∈ L`. Hand proof: a part of `one_point`. -/
theorem fields_one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L := by
  obtain ⟨V, fV, v, s, h1, h2, h3, h4, -⟩ := one_point d hd G κ hκ A hA hK hr N
  exact ⟨V, fV, v, h1, h2, h3, ⟨s⟩, h4⟩

/-- **Corollary 4.4.** Let `d ≥ 4`, let `K` be a subfield of `ℝ` of finite degree over `ℚ`, and let `G` be a finite group of `d × d` matrices with entries in `K` that contains no element that fixes each point of a hyperplane, other than `1`. For each `N` there is a `d`-polytope with more than `N` vertices, with exactly one class with names and with a group of automorphisms isomorphic to `G` by `s`, that has a realization over a subfield `L` of `ℝ` if and only if `K ⊆ L`. One realization has all its coordinates in `K`, and the matrices of `G` permute its vertices by `s`.
Hand proof: `one_point` for a primitive element `κ` of `K`. -/
theorem corollary_F1 (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K]
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ K) (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧
      (∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L) ∧
      ∃ w : Realization v, (∀ a k, w.1 a k ∈ K) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a) := by
  obtain ⟨κ, hκ, h⟩ := PT4.Gf.prim K
  have h0 : K ≤ (IntermediateField.adjoin ℚ {κ}).toSubfield := (h _).1 (IntermediateField.mem_adjoin_simple_self ℚ κ)
  obtain ⟨V, fV, v, s, h1, h2, h3, h4, w, h5, h6⟩ := one_point d hd G κ hκ A hA (fun g k i => h0 (hK g k i)) hr N
  exact ⟨V, fV, v, s, h1, h2, h3, fun L => (h4 L).trans (h L), w, h5 K ((h K).2 le_rfl), h6⟩

end NamelessShapes.Fields
