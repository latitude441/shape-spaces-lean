/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionFreeGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Theorem C with all sentences on the group

=== HAND PROOF
`reflection_free_cases`. A reflection has the determinant `-1`, so a subgroup of `SO(d)` contains none. Let `ρ` be an injective homomorphism of `G` to `O(d-1)`. The map `g ↦ diag(det ρ(g), ρ(g))` is an injective homomorphism to `O(d)`, and its determinant is `(det ρ(g))² = 1`; so its image contains no reflection. If `|G| < d`, then `G` permutes `d-1 ≥ |G|` coordinates by its left multiplication, so it is a subgroup of `O(d-1)`.
`theorem_C_printed`. The first clause is `theorem_C_reflection_free` (Theorem D without marked faces and the quotient by the automorphisms). The other three are `reflection_free_cases`.

=== FIDELITY
`HasReflectionFree d G`: some injective homomorphism of `G` to `O(d)` has no reflection in its image; so `G` is isomorphic to a finite subgroup of `O(d)` without reflections.
`theorem_C_printed`: Theorem C with this hypothesis and the sentence after it: the hypothesis holds if `G` is isomorphic to a subgroup of `SO(d)` (determinant 1), if `G` is isomorphic to a subgroup of `O(d-1)`, and for each finite `G` if `d > |G|`. The three cases need `d ≥ 1` at most; `d ≥ 4` is not used.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `theorem_C_printed` SAME as Theorem C. `reflection_free_cases` SAME as its second sentence.
-/

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- `G` is isomorphic to a subgroup of `O(d)` that contains no reflection -/
def HasReflectionFree (d : ℕ) (G : Type) [Group G] : Prop := ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)

/-- the groups to which Theorem C applies -/
theorem reflection_free_cases (d : ℕ) (G : Type) [Group G] [Finite G] :
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) → HasReflectionFree d G) ∧
    (1 ≤ d → (∃ ρ : G →* O (d - 1), Function.Injective ρ) → HasReflectionFree d G) ∧
    (Nat.card G < d → HasReflectionFree d G) := by
  have two : 1 ≤ d → (∃ ρ : G →* O (d - 1), Function.Injective ρ) → HasReflectionFree d G := by
    rintro hd ⟨ρ, h⟩
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    exact ⟨(PT4.Cor.ext1 n).comp ρ, (PT4.Cor.ext1_inj n).comp h, fun g => PT4.Cor.ext1_not (ρ g)⟩
  refine ⟨?_, two, fun h => two (by omega) (theorem_C.2 d G h)⟩
  rintro ⟨ρ, h1, h2⟩
  refine ⟨ρ, h1, fun g hg => ?_⟩
  have h3 : LinearMap.det (ρ g).toLinearEquiv.toLinearMap = -1 := PT4.Cor.mirror_dt hg
  rw [h2 g] at h3
  norm_num at h3

/-- **Theorem C, all sentences.** Let `d ≥ 4` and let the finite group `G` be isomorphic to a subgroup of `O(d)` without reflections. For each action of `G` on a non-empty basic set `S` by basic maps and each `N` there are `P`, `s`, `Θ` and `Θ₀`.
The hypothesis holds for the subgroups of `SO(d)`, for those of `O(d-1)`, and for each finite group `G` with `|G| < d`. -/
theorem theorem_C_printed (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] :
    (HasReflectionFree d G → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
        N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
        ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) → HasReflectionFree d G) ∧
    ((∃ ρ : G →* O (d - 1), Function.Injective ρ) → HasReflectionFree d G) ∧
    (Nat.card G < d → HasReflectionFree d G) := by
  obtain ⟨h1, h2, h3⟩ := reflection_free_cases d G
  exact ⟨fun h ν _ S _ hS hn hb N => theorem_C_reflection_free d hd G h ν S hS hn hb N, h1, h2 (by omega), h3⟩

end NamelessShapes.Reflections
