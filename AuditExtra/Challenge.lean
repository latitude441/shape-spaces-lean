/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.PrintedStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The main statements, one name for each

Every item is a definition; the file proves nothing. The proofs are in `AuditExtra/Solution.lean`.

* `Theorem_8_9` is the theorem on mirrors, which the introduction of the paper prints without a letter and Section 8 prints as
  Theorem 8.9. The releases before `shape-spaces-v2.2` have no separate statement of it. An AI system wrote this one from the
  printed text and the definitions of `NamelessShapes/Challenge.lean`; it had not seen the earlier Lean theorem or its proof.
* All other names are abbreviations for the statements in `NamelessShapes/Challenge.lean` and `NamelessShapes/PrintedStatements.lean`
  that cover every printed clause. They are here so that one module names all main statements.
-/

namespace AuditExtra.Challenge

open NamelessShapes.Challenge

/-! ## The new statement -/

/-- `P` is projectively unique: its shape space with names is one point. -/
def IsProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∃ c : ShapeSpace v, ∀ c' : ShapeSpace v, c' = c

/-- The product of the polygons `p` and `q` of the plane, as a list of points of `ℝ^4`: the vertex with the name `(i, j)` is `(p_i, q_j)`. -/
def planeProduct {I J : Type} (p : I → Fin 2 → ℝ) (q : J → Fin 2 → ℝ) : I × J → Fin 4 → ℝ :=
  fun x => ![p x.1 0, p x.1 1, q x.2 0, q x.2 1]

/-- The hypothesis of the theorem, for a `4`-polytope `v`: there are a realization `w` of `v` and an affine reflection that takes the set of the vertices of `w`
onto itself, and the connected component of the class of `w` in the shape space with names is compact. -/
def HasMirrorInCompactComponent {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∃ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)),
    IsAffineReflection T ∧ T '' Set.range w.1 = Set.range w.1 ∧ IsCompact (connectedComponent (cls w))

/-- **Theorem 8.9, the theorem on mirrors of the introduction.** "Let `P` be a `4`-polytope, and let an affine reflection take the set of the vertices of a realization `w` of `P` onto itself. If the
component of `[w]` in `M(P)` is compact, then `P` is projectively unique, and `P` has at most nine vertices. The product of two triangles shows that nine is attained."

The last sentence is stated for every pair of triangles: their product is a `4`-polytope with exactly nine vertices, and it satisfies the hypothesis. A triangle is a `2`-polytope with three names. -/
def Theorem_8_9 : Prop :=
  (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ), IsPolytope v → HasMirrorInCompactComponent v → IsProjectivelyUnique v ∧ Nat.card V ≤ 9) ∧
  (∀ p q : Fin 3 → Fin 2 → ℝ, IsPolytope p → IsPolytope q →
    IsPolytope (planeProduct p q) ∧ Nat.card (Fin 3 × Fin 3) = 9 ∧ HasMirrorInCompactComponent (planeProduct p q))

/-! ## Abbreviations for the other main statements -/

/-- Theorem A, all four parts. -/
def Theorem_A : Prop := NamelessShapes.Challenge.Theorem_A

/-- Theorem B, all three parts. -/
def Theorem_B : Prop := NamelessShapes.Challenge.Theorem_B

/-- Corollary 1.1, both sentences. -/
def Corollary_1_1 : Prop := NamelessShapes.Challenge.Corollary_1_1

/-- Theorem C in the printed form: subgroups of `O(d)` without reflections, and the three sufficient conditions. `NamelessShapes.Challenge.Theorem_C` alone says less. -/
def Theorem_C : Prop := NamelessShapes.Challenge.Theorem_C_printed

/-- Theorem D in the printed form: basic coordinates, and clause (iv). `NamelessShapes.Challenge.Theorem_D` alone says less. -/
def Theorem_D : Prop := NamelessShapes.Challenge.Theorem_D_printed

/-- Corollary 1.2 in the printed form: projective maps. `NamelessShapes.Challenge.Corollary_1_2` alone says less. -/
def Corollary_1_2 : Prop := NamelessShapes.Challenge.Corollary_1_2_printed

/-- Corollary 1.3. -/
def Corollary_1_3 : Prop := NamelessShapes.Challenge.Corollary_1_3

/-- Corollary 1.4. -/
def Corollary_1_4 : Prop := NamelessShapes.Challenge.Corollary_1_4

/-- Theorem E. -/
def Theorem_E : Prop := NamelessShapes.Challenge.Theorem_E

/-! ## Five more abbreviations -/

/-- Theorem 4.3 in the printed form. -/
def Theorem_4_3 : Prop := NamelessShapes.Challenge.Theorem_4_3_printed

/-- Corollary 4.4 in the printed form. -/
def Corollary_4_4 : Prop := NamelessShapes.Challenge.Corollary_4_4_printed

/-- Corollary 4.5 in the printed form. -/
def Corollary_4_5 : Prop := NamelessShapes.Challenge.Corollary_4_5_printed

/-- Corollary 4.6 in the printed form. -/
def Corollary_4_6 : Prop := NamelessShapes.Challenge.Corollary_4_6_printed

/-- The sentence after Theorem E: the condition on the reflections cannot be dropped. -/
def Condition_needed : Prop := NamelessShapes.Challenge.Condition_needed

end AuditExtra.Challenge
