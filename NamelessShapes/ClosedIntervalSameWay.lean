/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.CircleExample

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 7.1, second paragraph: the closed interval occurs "in the same way"

The theorem `closed_interval_in_the_same_way` adds to `closed_interval` (CircleExample.lean) the
clauses of the first paragraph at **every** point of the circle. Its doc comment has the printed
words, the hand proof and the fidelity statement.

Reader verdict (the statement was read without its comment and without its proof, and then compared with the printed
text): `closed_interval_in_the_same_way` SAME as the second paragraph from "The closed interval occurs in the same way" to "both end
points are classes of symmetric polytopes", with the two automorphisms and the matrix `ρ`. It has more than `N` vertices for each `N`, which the
print does not say. It does not have the other sentences of the example; those are in `example_7_1` and `antipodal_circle`.
-/

open Set Topology

namespace NamelessShapes.Examples

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **Example 7.1, the closed interval, at every point of the circle.**

PRINTED WORDS. "For `d = 4` the matrix `ρ = diag(-1,-1,1,1)`, by which this proof represents the group, takes the chosen realization `W(x,z)` to
`W(x,-z)`, and the vertices are permuted by the second automorphism. For `z ≠ 0` these are two classes
with names and one class without names. For `z = 0` the realization `W(0,0)` has the symmetry `ρ`. [...]
The closed interval occurs in the same way [...]. Write `[-1,1]` as `{x : 1 - x² ≥ 0}`. The space with names
is the circle `x² + z² = 1`, and both end points are classes of symmetric polytopes."

HAND PROOF. Apply Theorem D to the group `{1,-1}`, which acts on the circle by `(x,z) ↦ (x,-z)`, with
the matrix `ρ` (not a reflection) and no marked faces (`two_elements`). It gives a 4-polytope with more
than `N` vertices, automorphisms `1` and `σ`, `M(P)` homeomorphic to the circle by `Θ`, continuous
realizations `W(y)` in the class `Θ⁻¹(y)`, and `ρ W(y)_a = W(x,-z)_{σ a}` for every point `y = (x,z)`
of the circle and every vertex `a`. This is the matrix clause. The quotient of the circle by the action
is `[-1,1]` by `(x,z) ↦ x` (`halves`), so to forget the names is `(x,z) ↦ x`. If `z ≠ 0`, then `(x,z)`
and `(x,-z)` are different points, so `W(x,z)` and `W(x,-z)` are in different classes with names; they
have the same `x`, so they are in one class without names. A realization `w` in that class without names
has `Θ[w] = (x,z')` with `z'² = 1 - x² = z²`, so `z' = z` or `z' = -z`. At the two points `(±1,0)` the
action fixes the point, so the matrix clause says that `ρ` is a symmetry of `W(±1,0)`, and the class of
`W(±1,0)` without names is the end point `±1`.

FIDELITY. The point `y` of the circle has `x = y 0`, `z = y 1`; `upsideDown y` is `(x,-z)`;
`endPoint u` is `(u,0)` for `u = ±1`. "`ρ` takes `W(x,z)` to `W(x,-z)`" is written coordinate by
coordinate: `ρ_k W(y)_{a,k} = W(x,-z)_{σ a,k}`, so the vertices are permuted by `σ`. The paragraph on
the closed interval does not list the clauses again; "in the same way" is read as: all clauses of the
first paragraph about the polytope, with the circle in place of the parabola arc and `[-1,1]` in place of
`[0,1)`. The space with names is the circle of the print (not an arc of a parabola). Dimension 4; for
each `N` there is a polytope with more than `N` vertices. The equality `[-1,1] = {x : 1 - x² ≥ 0}` and
the statements about projective symmetries are in `closed_interval` and are not repeated here. No published theorem
is assumed. -/
theorem closed_interval_in_the_same_way (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle)
    (Θ₀ : ShapeSpace₀ v ≃ₜ Icc (-1 : ℝ) 1) (W : circle → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Continuous W ∧ (∀ y, Θ (cls (W y)) = y) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = upsideDown (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0) ∧
    (∀ (y : circle) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (upsideDown y)).1 (σ a) k) ∧
    (∀ y : circle, y.1 1 ≠ 0 → cls (W y) ≠ cls (W (upsideDown y)) ∧ cls₀ (W y) = cls₀ (W (upsideDown y)) ∧
      ∀ w : Realization v, cls₀ w = cls₀ (W y) ↔ cls w = cls (W y) ∨ cls w = cls (W (upsideDown y))) ∧
    ∀ u : ℤˣ, (Θ₀ (cls₀ (W (endPoint u))) : ℝ) = ((u : ℤ) : ℝ) ∧
      ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W (endPoint u)).1 a k = (W (endPoint u)).1 (σ a) k := by
  obtain ⟨V, fV, v, σ, Θ, Θ₀, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := two_elements le_rfl signRep signRep_injective signRep_not_reflection upsideDown upsideDown_two
    ![MvPolynomial.X 0, -MvPolynomial.X 1] (fun y j => by fin_cases j <;> simp [upsideDown]) N
  obtain ⟨H, hH⟩ := halves
  have fg : ∀ w : Realization v, ((Θ₀.trans H) (cls₀ w) : ℝ) = (Θ (cls w)).1 0 := fun w => (congrArg (fun q => (H q : ℝ)) (h8 w)).trans (hH _)
  have mat : ∀ (y : circle) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (upsideDown y)).1 (σ a) k := fun y a k => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x k) (h9 y a)
    refine Eq.trans ?_ h
    show _ = (((![-1, -1, 1, 1] : Fin 4 → ℤˣ) k : ℤ) : ℝ) * (W y).1 a k
    fin_cases k <;> simp
  have same : ∀ w w' : Realization v, cls₀ w = cls₀ w' ↔ (Θ (cls w)).1 0 = (Θ (cls w')).1 0 := fun w w' => by
    rw [← fg, ← fg, Subtype.coe_inj, (Θ₀.trans H).injective.eq_iff]
  refine ⟨V, fV, v, σ, Θ, Θ₀.trans H, W, h1, h2, h3, h4, h5, h6, h7, fg, mat, fun y hy => ⟨fun h => ?_, ?_, fun w => ?_⟩, fun u => ⟨?_, fun a k => ?_⟩⟩
  · have := congrArg (fun c => (Θ c).1 1) h
    simp only [h6] at this
    have e : y.1 1 = -y.1 1 := this
    exact hy (by linarith)
  · rw [same, h6, h6]; rfl
  · rw [same, h6, ← Θ.injective.eq_iff, ← Θ.injective.eq_iff, h6, h6]
    constructor
    · intro h
      have h2 : (Θ (cls w)).1 1 ^ 2 = y.1 1 ^ 2 := by
        have a := circle_eq (Θ (cls w))
        have b := circle_eq y
        rw [h] at a
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      exacts [Or.inl (circle_ext h h3), Or.inr (circle_ext h h3)]
    · rintro (h | h) <;> rw [h]
      rfl
  · rw [fg, h6]; rfl
  · have h := mat (endPoint u) a k
    rwa [(upsideDown_fixed _).2 (by rcases Int.units_eq_one_or u with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl])] at h

end NamelessShapes.Examples
