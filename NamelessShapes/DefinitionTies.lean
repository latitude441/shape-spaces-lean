/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution
public import NamelessShapes.BasicMaps
public import NamelessShapes.ExampleInterval

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The definitions of `Challenge.lean` say what the print says: five checks

=== HAND PROOF
graph_homeo. The map y -> (y, e(y), f(y)) is continuous because e and f are, it is injective, and the projection to the first coordinates is a continuous inverse on its image. The image is basic by the definition of a basic map.
basic_not_halfopen. Suppose that a basic set B is homeomorphic to [0,1). Theorem C for the group with one element and the set B gives a polytope whose shape space with names is homeomorphic to B, so to [0,1). Example 7.1 says that there is no such polytope.
abs_not_basic. Suppose that the map y -> |y| on the line is basic, with the continuous map e. By `graph_homeo` the set of the points (y, e(y), |y|) is basic. Add the equation |y| = y. The new set is basic, and the projection to y is a homeomorphism from it to [0, infinity), with the inverse y -> (y, e(y), |y|). But [0, infinity) is homeomorphic to [0,1) by t -> t/(1+t), against `basic_not_halfopen`.
topology_unlabeled. Lean finds the topology of a quotient of a subtype of a space of functions. It is this one, by the definitions.
same_class_unlabeled. The relation is an equivalence relation (`no_names_equivalence`), so the equivalence relation that it generates is the relation itself.
clause_is_printed. This is `equivariant_iff` of `Solution.lean`, in the words of `Challenge.lean`.

=== STATEMENTS
* graph_homeo : If f is a basic map on S, then there are a finite set of further coordinates, a continuous map e, a basic set B and a homeomorphism from S to B that takes y to (y, e(y), f(y)); its inverse is the projection to the first coordinates.
* basic_not_halfopen : No basic set is homeomorphic to [0,1). This is a step for `abs_not_basic`.
* abs_not_basic : The absolute value on the line is not a basic map.
* topology_unlabeled : The topology of the shape space without names is the quotient topology of the subspace topology of the product topology on the lists of points.
* same_class_unlabeled : Two realizations have the same class without names if and only if a projective map takes one to the other after some bijection of the names.
* clause_is_printed : The clause of Theorems C and D that is written for realizations is the printed formula Θ(s(g)c) = g Θ(c) for all g and all classes c.

Reader verdict (an AI reader who compared the Lean statement with the printed text and did not see the proof; `Readings/definition-ties/` has the reading): `topology_unlabeled`, `same_class_unlabeled` FAITHFUL. `clause_is_printed`, `graph_homeo` FAITHFUL ON A SMALLER SCOPE: `clause_is_printed` fixes the action on the classes, and does not say that the action is by homeomorphisms; `graph_homeo` is for some auxiliary map e that the definition allows, not for each one, and not for the example with square roots. `abs_not_basic` and `basic_not_halfopen` are not printed, and nobody compared them with a text.
-/

/-! # Checks of the definitions -/

open MvPolynomial Set

namespace NamelessShapes.DefinitionTies

open NamelessShapes.Challenge

/-- Section 2.2: "The projection from this basic set to `S` is then a homeomorphism." For a basic map `f` the map `y ↦ (y, e(y), f(y))` is a homeomorphism from `S` onto a basic set, with the projection as inverse. This is what the continuity of `e` is for.
Hand proof: the map is continuous because `e` and `f` are; the projection is a continuous inverse. -/
theorem graph_homeo {ν μ : Type} {S : Set (ν → ℝ)} {f : S → μ → ℝ} (h : IsBasicMap f) :
    ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ) (B : Set (ν ⊕ (κ ⊕ μ) → ℝ)) (H : S ≃ₜ B), Continuous e ∧ IsBasic B ∧
      (∀ y, (H y).1 = Sum.elim y.1 (Sum.elim (e y) (f y))) ∧ ∀ b : B, (H.symm b).1 = fun i => b.1 (.inl i) := by
  obtain ⟨cf, κ, fκ, e, ce, hB⟩ := h
  have mem : ∀ b : range (fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ)), (fun i => b.1 (.inl i)) ∈ S := by
    rintro ⟨_, y, rfl⟩; exact y.2
  let H : S ≃ₜ range (fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ)) :=
    { toFun := fun y => ⟨_, y, rfl⟩
      invFun := fun b => ⟨fun i => b.1 (.inl i), mem b⟩
      left_inv := fun y => rfl
      right_inv := by rintro ⟨_, y, rfl⟩; rfl
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
        rcases i with i | i | i
        · exact (continuous_apply i).comp (continuous_subtype_val (p := fun x => x ∈ S))
        · exact (continuous_apply i).comp ce
        · exact (continuous_apply i).comp cf) _
      continuous_invFun := continuous_induced_rng.2 (continuous_pi fun i => (continuous_apply (Sum.inl i : ν ⊕ (κ ⊕ μ))).comp continuous_subtype_val) }
  exact ⟨κ, fκ, e, _, H, ce, hB, fun y => rfl, fun b => rfl⟩

/-- No basic set is homeomorphic to `[0,1)`.
Hand proof: Theorem C for the group with one element makes the set a shape space with names, and Example 7.1 excludes `[0,1)`. -/
theorem basic_not_halfopen {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (hB : IsBasic B) : IsEmpty (B ≃ₜ Ico (0 : ℝ) 1) := by
  constructor
  intro H
  let _ : MulAction PUnit B := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have ne : B.Nonempty := ⟨_, (H.symm ⟨0, by simp⟩).2⟩
  have act : ActsByBasicMaps PUnit B := fun g => by
    have := Remarks.polynomial_isBasicMap (μ := ν) hB (fun j => X j)
    simp only [aeval_X] at this
    exact this
  obtain ⟨V, fV, v, s, Θ, -, -, hv, -⟩ := Solution.theorem_C.1 4 le_rfl PUnit ⟨1, fun a b _ => Subsingleton.elim a b⟩ ν B hB ne act 0
  exact (Examples.example_7_1.1 4 V v hv).2.false (Θ.trans H)

/-- The real line, as a set of points with one coordinate. -/
abbrev line : Set (Fin 1 → ℝ) := univ

/-- The absolute value on the line. -/
def absMap (y : line) (_ : Fin 1) : ℝ := |y.1 0|

/-- The absolute value on the line is not a basic map, although it is continuous.
Hand proof: the part `|y| = y` of the graph would be a basic set that is homeomorphic to `[0, ∞)`, so to `[0,1)`; this contradicts `basic_not_halfopen`. The details are at the top of the file. -/
theorem abs_not_basic : ¬ IsBasicMap absMap := by
  classical
  intro h
  obtain ⟨κ, fκ, e, B, H, ce, ⟨E, P, hB⟩, h1, h2⟩ := graph_homeo h
  let C : Set (Fin 1 ⊕ (κ ⊕ Fin 1) → ℝ) := {x | x ∈ B ∧ x (.inr (.inr 0)) = x (.inl 0)}
  have hC : IsBasic C := ⟨insert (X (.inr (.inr 0)) - X (.inl 0)) E, P, by
    ext x
    simp only [C, hB, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, map_sub, aeval_X, sub_eq_zero]
    tauto⟩
  have nn : ∀ x : C, 0 ≤ x.1 (.inl 0) := fun x => by
    have a := h1 (H.symm ⟨x.1, x.2.1⟩)
    rw [H.apply_symm_apply] at a
    have b : x.1 (.inr (.inr 0)) = |(H.symm ⟨x.1, x.2.1⟩).1 0| := congrFun a (.inr (.inr 0))
    rw [← x.2.2, b]; exact abs_nonneg _
  let F : C ≃ₜ Ici (0 : ℝ) :=
    { toFun := fun x => ⟨x.1 (.inl 0), nn x⟩
      invFun := fun t => ⟨(H ⟨fun _ => t.1, mem_univ _⟩).1, (H _).2, by rw [h1]; exact abs_of_nonneg t.2⟩
      left_inv := fun x => by
        have : (⟨fun _ => x.1 (.inl 0), mem_univ _⟩ : line) = H.symm ⟨x.1, x.2.1⟩ := Subtype.ext (by rw [h2]; funext i; obtain rfl := Subsingleton.elim i 0; rfl)
        refine Subtype.ext ?_
        show (H ⟨fun _ => x.1 (.inl 0), mem_univ _⟩).1 = x.1
        rw [this, H.apply_symm_apply]
      right_inv := fun t => Subtype.ext (by show (H _).1 (.inl 0) = t.1; rw [h1]; rfl)
      continuous_toFun := Continuous.subtype_mk ((continuous_apply _).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp (H.continuous.comp (Continuous.subtype_mk (continuous_pi fun _ => continuous_subtype_val) _))) _ }
  let J : Ici (0 : ℝ) ≃ₜ Ico (0 : ℝ) 1 :=
    { toFun := fun t => ⟨t.1 / (1 + t.1), by have := t.2; simp only [mem_Ici] at this; exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩⟩
      invFun := fun u => ⟨u.1 / (1 - u.1), div_nonneg u.2.1 (by linarith [u.2.2])⟩
      left_inv := fun t => Subtype.ext (by have := t.2; simp only [mem_Ici] at this; have h : (1 + t.1) ≠ 0 := by positivity
                                           show t.1 / (1 + t.1) / (1 - t.1 / (1 + t.1)) = t.1; field_simp; ring)
      right_inv := fun u => Subtype.ext (by have := u.2.2; have h : (1 - u.1) ≠ 0 := by linarith
                                            show u.1 / (1 - u.1) / (1 + u.1 / (1 - u.1)) = u.1; field_simp; ring)
      continuous_toFun := continuous_induced_rng.2 (continuous_subtype_val.div (continuous_const.add continuous_subtype_val) fun t => by have := t.2; simp only [mem_Ici] at this; show (1 + t.1 : ℝ) ≠ 0; positivity)
      continuous_invFun := continuous_induced_rng.2 (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val) fun u => by have := u.2.2; show (1 - u.1 : ℝ) ≠ 0; linarith) }
  exact (basic_not_halfopen hC).false (F.trans J)

variable {V : Type} {d : ℕ}

/-- Section 2.1: `M₀(P)` has "the quotient topology of `Real(P)`", and `Real(P)` is a subset of the space of the lists of points.
Hand proof: by the definitions. -/
theorem topology_unlabeled (v : V → Fin d → ℝ) : (inferInstance : TopologicalSpace (ShapeSpace₀ v)) =
    TopologicalSpace.coinduced (cls₀ : Realization v → ShapeSpace₀ v) (TopologicalSpace.induced Subtype.val Pi.topologicalSpace) := rfl

/-- Section 2.1: two realizations are in one class without names if and only if they are equivalent without names. So the quotient does not identify more points than the print.
Hand proof: the relation is an equivalence relation. -/
theorem same_class_unlabeled {v : V → Fin d → ℝ} (w w' : Realization v) : cls₀ w = cls₀ w' ↔ ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ :=
  (Quot.eq).trans (Equivalence.eqvGen_iff (Solution.no_names_equivalence v))

/-- The clause of Theorems C and D, written for realizations, is the printed formula `Θ(s(g)c) = g Θ(c)`, with the action of the automorphisms on the classes.
Hand proof: this is `equivariant_iff` of `Solution.lean`. -/
theorem clause_is_printed {v : V → Fin d → ℝ} {G S : Type} [Group G] [MulAction G S] (s : G ≃* PT4.Grp.combAut v) (Θ : ShapeSpace v → S) :
    (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ↔
      ∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c := (Solution.equivariant_iff (v := v) s Θ).symm

end NamelessShapes.DefinitionTies
