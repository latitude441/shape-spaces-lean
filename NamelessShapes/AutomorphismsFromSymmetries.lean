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
# Hand proof and fidelity statement

Section 1.5: which automorphisms come from projective symmetries

=== HAND PROOF
Printed (Section 1.5): "The difference is visible for a single automorphism. It comes from a projective symmetry exactly for the classes that it fixes. These can be all classes, some of them, or none, and Theorem C prescribes which."

1. `comes_from_symmetry_iff`. Let σ be an automorphism of P and w a realization. Let w' be w with the names changed by σ, so w'_{σ(a)} = w_a. A projective map that takes w_a to w_{σ(a)} for all a takes w'_{σ(a)} to w_{σ(a)} for all a, and the other way round. So σ comes from a projective symmetry of w if and only if w' is equivalent to w with the names, that is, σ fixes the class of w.
2. `prescribed`. Let s and Θ be as in Theorem C. The class of w' is s(g) applied to the class of w, and Θ takes it to g Θ([w]). So s(g) comes from a projective symmetry of w if and only if g fixes the point Θ([w]) of S.
3. `all_some_none`. Let the group with two elements act on the circle x² + z² = 1 by the identity, by (x,z) ↦ (x,-z) and by (x,z) ↦ (-x,-z). By Theorem D there are 4-polytopes with exactly two automorphisms for these three actions. The first action fixes all points, the second exactly (1,0) and (-1,0), the third no point.

=== FIDELITY
"Comes from a projective symmetry" of w: a linear bijection of ℝ × ℝ^d takes each vector (1, w_a) to a positive multiple of (1, w_{σ(a)}). "Theorem C prescribes which" is `prescribed`, for each s and Θ with the property in Theorem C. In `all_some_none` the three polytopes have the same shape space with names, a circle; the print does not say this.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `comes_from_symmetry_iff`, `all_some_none` SAME. `prescribed` SAME; its hypotheses on s and Θ are the conclusion of Theorem C, which is `theorem_C_printed` and `thm_B`.
-/

open Set Topology

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge NamelessShapes.Solution NamelessShapes.Examples

/-- **Section 1.5.** An automorphism `σ` of `P` comes from a projective symmetry of the realization `w` if and only if it fixes the class of `w`: `cls w'`, for `w'` the realization `w` with the names changed by `σ`, is `σ [w]`. -/
theorem comes_from_symmetry_iff {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Aut v) (w : Realization v) :
    IsProjIso w.1 w.1 (σ : Equiv.Perm V) ↔ ∀ w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' → cls w' = cls w := by
  constructor
  · intro h w' hw'; exact (symmetry_iff_fixed hw').1 h
  · intro h
    obtain ⟨w', hw', -⟩ := exists_renamed σ w
    exact (symmetry_iff_fixed hw').2 (h w' hw')

/-- **Section 1.5, "Theorem C prescribes which".** If `s` and `Θ` have the property of Theorem C, then `s(g)` comes from a projective symmetry of `w` if and only if `g` fixes the point `Θ([w])` of `S`. -/
theorem prescribed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] {S : Type} [TopologicalSpace S] [MulAction G S] (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S)
    (E : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) (g : G) (w : Realization v) :
    IsProjIso w.1 w.1 (s g : Equiv.Perm V) ↔ g • Θ (cls w) = Θ (cls w) := by
  obtain ⟨w', hw', -⟩ := exists_renamed (s g) w
  rw [symmetry_iff_fixed hw', ← E g w w' hw', Θ.injective.eq_iff]

/-- `P` is a `4`-polytope with more than `N` vertices, exactly two automorphisms `1` and `σ`, and the circle as its shape space with names. -/
def HasOneSwap (N : ℕ) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) : Prop :=
  N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Nonempty (ShapeSpace v ≃ₜ circle)

/-- **Section 1.5, "all classes, some of them, or none".** For each `N` there are three `4`-polytopes with exactly one automorphism `σ ≠ 1`: in the first one `σ` comes from a projective symmetry of each realization, in the second one of some realizations
and not of others, in the third one of no realization. -/
theorem all_some_none (N : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ ∀ w : Realization v, IsProjIso w.1 w.1 σ) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ (∃ w : Realization v, IsProjIso w.1 w.1 σ) ∧ ∃ w : Realization v, ¬ IsProjIso w.1 w.1 σ) ∧
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ ∀ w : Realization v, ¬ IsProjIso w.1 w.1 σ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, fV, v, σ, Θ, -, -, h1, h2, h3, h4, -, -, -, -, -, h⟩ := two_elements le_rfl signRep signRep_injective signRep_not_reflection id (fun _ => rfl)
      (fun j => MvPolynomial.X j) (fun y j => by simp) N
    exact ⟨V, fV, v, σ, ⟨h1, h2, h3, h4, ⟨Θ⟩⟩, fun w => (h w).2 rfl⟩
  · obtain ⟨V, fV, v, σ, Θ, -, W, h1, h2, h3, h4, -, h6, -, -, -, h⟩ := two_elements le_rfl signRep signRep_injective signRep_not_reflection upsideDown upsideDown_two
      ![MvPolynomial.X 0, -MvPolynomial.X 1] (fun y j => by fin_cases j <;> simp [upsideDown]) N
    refine ⟨V, fV, v, σ, ⟨h1, h2, h3, h4, ⟨Θ⟩⟩, ⟨W (endPoint 1), (h _).2 ?_⟩, W ⟨![0, 1], by simp [circle]⟩, fun k => ?_⟩
    · rw [h6]; exact (upsideDown_fixed _).2 (Or.inl rfl)
    · have k := (h _).1 k
      rw [h6] at k
      have k : -(1 : ℝ) = 1 := congrArg (fun q : circle => q.1 1) k
      norm_num at k
  · obtain ⟨V, fV, v, σ, Θ, -, -, h1, h2, h3, h4, -, -, -, -, -, h⟩ := two_elements le_rfl signRep signRep_injective signRep_not_reflection antipode antipode_two
      ![-MvPolynomial.X 0, -MvPolynomial.X 1] (fun y j => by fin_cases j <;> simp [antipode]) N
    exact ⟨V, fV, v, σ, ⟨h1, h2, h3, h4, ⟨Θ⟩⟩, fun w k => antipode_ne _ ((h w).1 k)⟩

end NamelessShapes.Remarks
