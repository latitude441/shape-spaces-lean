/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge
public import NamelessShapes.Statements
public import NamelessShapes.TheoremAWithoutHypothesis

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems A, B, C, D and E, Corollaries 1.1, 1.2, 1.3 and 1.4 and the sentence "condition (1.1) is needed" of "Projective realization spaces of unlabeled polytopes and equivariant universality".

This file proves the propositions of Challenge.lean. After the definitions are unfolded, each of them is the theorem for the same printed number in Statements.lean, up to one clause and the order of some clauses. The arguments of those theorems are described there and in the library. The new argument is about the one clause. Theorem A is the exception: it is the theorem of TheoremAWithoutHypothesis.lean, because part (iv) of the theorem in Statements.lean has the triangulation theorem of Lojasiewicz as a hypothesis.

equivariant_iff. In the library the group Aut(P) acts on the classes with names, and the clause is Theta(s(g) c) = g Theta(c) for all classes c. In Challenge.lean the clause is: if w and w' are realizations with w'_(s(g)a) = w_a for all names a, then Theta of the class of w' is g times Theta of the class of w. Let u be the realization with u_(s(g)a) = w_a; its class is s(g) times the class of w, by the definition of the action. If w' is as in the second clause, then w' and u have the same value at each name s(g)a, and each name has this form; so w' = u and the first clause gives the second. Conversely, each class c is the class of a realization w, and the second clause for w and u is the first clause for c.

exists_renamed. Let s be an automorphism of v and w a realization. The list u with u_(s(a)) = w_a is a polytope, because it has the same points as w. A set Z is a face of u iff the inverse image of Z under s is a face of w, iff it is a face of v, iff Z is a face of v. So u is a realization. It is unique, because each name is s(a) for some a.

names_equivalence and no_names_equivalence. The identity is a projective map; the inverse of a projective map is projective, with the inverse factors and the inverse bijection; the composition of two projective maps is projective, with the products of the factors.

condition_is_needed. If StatementD held without the condition (1.1) for some d >= 4, then the statement whose negation is proved in Statements.lean would hold for this d. That one has the same data, and in its conclusion Theta(class of W(y)) = y stands in the place of class of W(y) = the inverse image of y under Theta. These two are equivalent, because Theta is a bijection.

=== STATEMENTS
* theorem_A : Theorem_A of Challenge.lean holds. No part has a hypothesis on the triangulation of semialgebraic sets.
  Reader verdict: SAME as the printed Theorem A. The proposition was read as Theorem_A_full of TheoremAWithoutHypothesis.lean, which has the same text.
* theorem_B : Theorem_B of Challenge.lean holds.
* theorem_C : Theorem_C of Challenge.lean holds.
* theorem_D : Theorem_D of Challenge.lean holds.
* theorem_E : Theorem_E of Challenge.lean holds.
* corollary_1_1 : Corollary_1_1 of Challenge.lean holds.
* corollary_1_2 : Corollary_1_2 of Challenge.lean holds.
* corollary_1_3 : Corollary_1_3 of Challenge.lean holds.
* corollary_1_4 : Corollary_1_4 of Challenge.lean holds.
* condition_is_needed : Condition_needed of Challenge.lean holds: for no d >= 4 is Theorem D true without the condition (1.1).
* names_equivalence : For each list v of points of R^d the relation "a projective map takes w to w' and keeps the names" on the realizations of v is an equivalence relation.
* no_names_equivalence : For each list v of points of R^d the relation "a projective map takes w to w' after some bijection of the names" on the realizations of v is an equivalence relation.
* exists_renamed : For each automorphism s of the faces of v and each realization w of v there is exactly one realization w' of v with w'_(s(a)) = w_a for all names a.
* equivariant_iff : Let s be an isomorphism from a group G to the group of the automorphisms of v, let G act on a set S, and let Theta be a map from the set of the classes with names to S. Then Theta(s(g) c) = g Theta(c) for all g and all classes c if and only if Theta(class of w') = g Theta(class of w) for all g and all realizations w, w' with w'_(s(g)a) = w_a for all names a.

=== FIDELITY
Printed: the statements named above. The propositions are written in Challenge.lean from the definitions there, which use only Mathlib.
* theorem_A, theorem_B, theorem_E, corollary_1_1, corollary_1_3, corollary_1_4 : no difference in content. "Arbitrarily many vertices" is "more than N vertices for each N". Part (iii) of Theorem A is for each d, 0 too.
* theorem_C : WEAKER than the printed Theorem C. G embeds in O(d-1); the print has each finite group that embeds in O(d) without reflections. The printed form is `Reflections.theorem_C_printed` in TheoremCGroups.lean.
* theorem_D : WEAKER than the printed Theorem D. The marked faces F_j(y) have regular coordinates, where the print has basic maps, and part (iv) is absent. The printed form is `Reflections.theorem_D_basic_marks` in BasicMarks.lean.
* corollary_1_2 : WEAKER than the printed Corollary 1.2. It is for affine maps; the print has all projective maps that are defined on conv W(y). The printed form is `Reflections.projective_symmetries_iff` in ProjectiveSymmetriesIff.lean.
* condition_is_needed : the claim after Theorem E and in Section 8.1 that condition (1.1) cannot be dropped, for each d >= 4. It says that the statement of Theorem D without (1.1) is false, not that (1.1) is needed for each single group.
* names_equivalence, no_names_equivalence, exists_renamed : the print uses these facts in the definitions of the two shape spaces and of the action of Aut(P) (two relations are equivalence relations, and an automorphism renames a realization). They hold for each list v of points.
* equivariant_iff : not a printed statement. It compares two ways to write part (i) of Theorem D.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): theorem_A, theorem_B, theorem_E, corollary_1_1, corollary_1_3, corollary_1_4 SAME. condition_is_needed STRONGER: already the form with regular coordinates and without part (iv) is false without (1.1). theorem_C, theorem_D, corollary_1_2 WEAKER; what is missing, and the theorem that has it, is in the notes above. names_equivalence, no_names_equivalence, exists_renamed SAME as the facts that the definitions of Section 2.1 use, and equivariant_iff SAME as part (i) of Theorem D, written in two ways.
-/

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem has as its type the statement of `Challenge.lean`. The definitions there and those of `Library/` unfold to the same terms. One clause is written in two ways: `Library/` has the
action of `Aut(P)` on the classes, and `Challenge.lean` compares a realization `w` with the realization `w'` that has the names changed. `equivariant_iff` says that both are the same.
-/

namespace NamelessShapes.Solution

open NamelessShapes.Challenge

section

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- The relation in the definition of the shape space with names is an equivalence relation. -/
theorem names_equivalence (v : V → Fin d → ℝ) : Equivalence fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V) := (PT4.G.setoid v).iseqv

/-- The relation in the definition of the shape space without names is an equivalence relation. -/
theorem no_names_equivalence (v : V → Fin d → ℝ) : Equivalence fun w w' : Realization v => ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ := (PT4.G.setoid0 v).iseqv

/-- For an automorphism `σ` and a realization `w` there is exactly one realization `w'` with `w'_{σ a} = w_a` for all names `a`. -/
theorem exists_renamed (σ : Aut v) (w : Realization v) : ∃! w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' := by
  obtain ⟨w', h⟩ := PT4.Cor.renamed (v := v) (σ := σ.1) σ.2 w
  refine ⟨w', h, fun u hu => Subtype.ext (funext fun a => ?_)⟩
  have h1 := (hu (σ.1.symm a)).trans (h (σ.1.symm a)).symm
  rwa [Equiv.apply_symm_apply] at h1

/-- The clause `Θ(s(g) c) = g Θ(c)`, with the action of `Aut(P)` on the classes and with changed names. -/
theorem equivariant_iff {G S : Type} [Group G] [MulAction G S] (s : G ≃* PT4.Grp.combAut v) (Θ : PT4.G.Cls v → S) :
    (∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ↔
      ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (PT4.G.cl w') = g • Θ (PT4.G.cl w) := by
  constructor
  · intro H g w w' h
    have e : w' = PT4.Cor.rn (s g) w := Subtype.ext (funext fun a => by
      have h1 := h ((s g).1.symm a)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (PT4.Cor.rn_apply' (s g) w a).symm)
    rw [e]
    exact H g (PT4.G.cl w)
  · intro H g c
    obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
    exact H g w (PT4.Cor.rn (s g) w) (PT4.Cor.rn_apply (s g) w)

end

theorem theorem_A : Theorem_A := NamelessShapes.Triangulation.theorem_A_full

theorem theorem_B : Theorem_B := fun m hm => thm_D m hm

theorem corollary_1_1 : Corollary_1_1 := cor_count

theorem theorem_C : Theorem_C := by
  refine ⟨fun d hd G _ _ hρ ν _ S _ hS hn hb N => ?_, thm_B.2⟩
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, h3, h4⟩ := thm_B.1 d hd G hρ ν S hS hn hb N
  exact ⟨V, fV, v, s, Θ, Θ₀, h1, h2, (equivariant_iff s Θ).1 h3, h4⟩

theorem theorem_D : Theorem_D := by
  intro d hd G _ _ ρ hρ ν _ S _ hS hn hb noref J _ _ free I _ r φ hr hφ F hF eI er eφ eF N
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4⟩ := thm_A d hd G ρ hρ ν S hS hn hb (noref trivial) J free I r φ hr hφ F hF eI er eφ eF N
  exact ⟨V, fV, v, s, Θ, W, e, h1, h2, ⟨h3.cont, h3.cls, (equivariant_iff s Θ).1 h3.equi, h3.geo⟩, h4⟩

theorem corollary_1_2 : Corollary_1_2 := fun _ _ _ ρ _ _ _ _ _ v s Θ W H y T =>
  cor_affine ρ v s Θ W ⟨H.continuous, H.inClass, (equivariant_iff s Θ).2 H.equivariant, H.isometry⟩ y T

theorem corollary_1_3 : Corollary_1_3 := fun d hd G _ _ ρ hρ k hk h N => cor_finite d hd G ρ hρ k hk h N

theorem corollary_1_4 : Corollary_1_4 := fun d hd r rr r1 I _ k hk g hg A B hA hB N => cor_exchange d hd r rr r1 I k hk g hg A B hA hB N

theorem theorem_E : Theorem_E := fun d V _ v hv w T hT hs => thm_E d V v hv w T hT hs

theorem condition_is_needed : Condition_needed := by
  intro d hd H
  refine condition_needed hd fun G _ _ ρ hρ ν _ S _ hS hn hb J _ _ free I _ r φ hr hφ F hF eI er eφ eF N => ?_
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6⟩ := H G ρ hρ ν S hS hn hb (fun h => h.elim) J free I r φ hr hφ F hF eI er eφ eF N
  exact ⟨V, fV, v, s, Θ, e, h1, h2, h3.equivariant, ⟨W, h3.continuous, fun y => (congrArg Θ (h3.inClass y)).trans (Θ.apply_symm_apply y), h3.isometry⟩, h4, h5, h6⟩

end NamelessShapes.Solution
