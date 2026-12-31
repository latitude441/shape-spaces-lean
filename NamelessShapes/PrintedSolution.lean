/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.PrintedStatements
public import NamelessShapes.TheoremCGroups
public import NamelessShapes.BasicMarks
public import NamelessShapes.ProjectiveSymmetriesIff
public import NamelessShapes.Fields.TheoremF
public import NamelessShapes.Fields.EveryGroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proofs of the printed forms of Theorem C, Theorem D, Corollary 1.2, Theorem 4.3 and Corollaries 4.4 to 4.6

The seven propositions of `PrintedStatements.lean` are proved here. The theorems of `Solution.lean` for Theorems C and D and Corollary 1.2 say less than the print.

=== HAND PROOF
Each theorem follows from a theorem of the library: `theorem_C_printed` (TheoremCGroups.lean), `theorem_D_basic_marks` (BasicMarks.lean) and `projective_symmetries_iff` (ProjectiveSymmetriesIff.lean).
Two small steps are new; they are given at `basic_of_coordinates` and `namesDetermine_of_print`.
Theorem 4.3 is `theorem_F` (Fields/TheoremF.lean), Corollary 4.4 is `corollary_F1` (Fields/OnePoint.lean), and Corollaries 4.5 and 4.6 are `corollary_F2` and `corollary_F3` (Fields/EveryGroup.lean). The proofs in words are at the head of these files.

=== FIDELITY
Given at the definitions in `PrintedStatements.lean`, with the verdict of the reader.
-/

namespace NamelessShapes.Solution

open NamelessShapes.Challenge NamelessShapes.Reflections

/-- Printed words: "whose coordinates are basic maps on `S`". A finite family of basic maps to `ℝ` is one basic map.

Hand proof: take all further coordinates of all members together. A point `(y, (e_p)_p, (f_p)_p)` is on the joint graph iff `y ∈ S` and, for each `p`, `(y, e_p, f_p)` is on the graph of the member `p`.
These are finitely many conditions that define basic sets, so their intersection is basic. Continuity is coordinatewise.
Fidelity: a step, not a printed statement; it needs `S` basic (for the empty family). -/
theorem basic_of_coordinates {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsBasic S) {P : Type} [Finite P] (f : P → S → ℝ)
    (h : ∀ p, IsBasicMap fun (y : S) (_ : Unit) => f p y) : IsBasicMap fun (y : S) p => f p y := by
  choose c κ fκ ε εc b using h
  have := fκ
  refine ⟨continuous_pi fun p => (continuous_apply ()).comp (c p), Σ p, κ p, inferInstance, fun y q => ε q.1 y q.2,
    continuous_pi fun q => (continuous_apply q.2).comp (εc q.1), ?_⟩
  let U : ∀ p, ν ⊕ (κ p ⊕ Unit) → ν ⊕ ((Σ p, κ p) ⊕ P) := fun p => Sum.elim .inl (Sum.elim (fun k => .inr (.inl ⟨p, k⟩)) fun _ => .inr (.inr p))
  have e : (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (fun q : Σ p, κ p => ε q.1 y q.2) (fun p => f p y)) : ν ⊕ ((Σ p, κ p) ⊕ P) → ℝ)) =
      {x | (fun n => x (.inl n)) ∈ S} ∩ ⋂ p, {x | (fun n => x (U p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (ε p y) fun _ => f p y) : ν ⊕ (κ p ⊕ Unit) → ℝ)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.2, fun p => ⟨y, funext fun n => ?_⟩⟩
      rcases n with n | n | n <;> rfl
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, h1⟩, funext fun n => ?_⟩
      rcases n with n | ⟨p, k⟩ | p
      · rfl
      · obtain ⟨y, hy⟩ := h2 p
        have e : y = ⟨_, h1⟩ := Subtype.ext (funext fun n => congrFun hy (.inl n))
        subst e
        exact congrFun hy (.inr (.inl k))
      · obtain ⟨y, hy⟩ := h2 p
        have e : y = ⟨_, h1⟩ := Subtype.ext (funext fun n => congrFun hy (.inl n))
        subst e
        exact congrFun hy (.inr (.inr ()))
  rw [e]
  exact basic_inter (basic_pull hS _) (basic_iInter fun p => basic_pull (b p) _)

/-- Printed words: clause (iv), "a projective map that fixes each vertex is the identity". The form for linear bijections gives the form `NamesDetermine` of the library, for all linear maps.

Hand proof: let `g` be linear with `g (1, w_a) = k_a (1, w_a)`. Take `μ` that is not an eigenvalue of `g`; there are only finitely many eigenvalues. Then `g - μ` is a linear bijection with the factors
`k_a - μ`. So `g - μ = c` and `g = c + μ`.
Fidelity: a step, not a printed statement. -/
theorem namesDetermine_of_print {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (h : VertexFixingIsIdentity v) : NamesDetermine v := by
  intro w g k hg
  obtain ⟨μ, hμ⟩ := (Module.End.finite_hasEigenvalue g).infinite_compl.nonempty
  have inj : Function.Injective (g - μ • LinearMap.id : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra z0
    rw [LinearMap.sub_apply, sub_eq_zero] at hz
    exact hμ (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hz, z0⟩)
  obtain ⟨c, hc⟩ := h w (LinearEquiv.ofInjectiveEndo _ inj) (fun a => k a - μ) (fun a => by
    show g (1, w.1 a) - μ • (1, w.1 a) = (k a - μ) • ((1, w.1 a) : ℝ × (Fin d → ℝ))
    rw [hg a, sub_smul])
  refine ⟨c + μ, fun z => ?_⟩
  have h1 : g z - μ • z = c • z := hc z
  rw [add_smul, ← h1, sub_add_cancel]

/-- **Theorem C, as printed.** "Let `G` be a finite group that acts on a non-empty basic set `S` by basic maps, let `d ≥ 4`, and suppose that `G` is isomorphic to a subgroup of `O(d)` that contains no
reflection. This is so if `G` is isomorphic to a subgroup of `SO(d)` or of `O(d-1)`, and for each finite group `G` if `d > |G|`. For each `N` there are `P`, `s`, `Θ` with `Θ(s(g) c) = g Θ(c)`, and `Θ`
induces a homeomorphism `M₀(P) → S/G`."

Hand proof: this is `theorem_C_printed` of TheoremCGroups.lean after the definition of "`G` has an embedding without reflections" is unfolded.
Fidelity: the full printed words and each difference are at `Theorem_C_printed`; there is no difference in content. No published theorem is assumed. -/
theorem theorem_C_print : Theorem_C_printed := fun d hd G _ _ => theorem_C_printed d hd G

/-- **Theorem D, as printed**, with (1.1), basic coordinates and (i) to (iv); the words are at `Theorem_D_printed`: "Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set
`S` by basic maps, ... For each `N` there are `P`, `s`, `Θ`, `W`, `e_j` such that (i) to (iv)."

Hand proof: for each `j` the coordinates of `F_j` are finitely many basic maps, so `y ↦ F_j(y)` is a basic map (`basic_of_coordinates`). `theorem_D_basic_marks` gives all the data with (i) to (iii) and
`NamesDetermine`, which contains (iv) since a linear bijection is a linear map.
Fidelity: the full printed words and each difference are at `Theorem_D_printed`; there is no difference in content. No published theorem is assumed. -/
theorem theorem_D_print : Theorem_D_printed := by
  intro d hd G _ _ ρ hρ ν _ S _ hS hn hb h11 J _ _ free I _ r φ hr hφ F hF eI er eφ eF N
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6, h7⟩ := theorem_D_basic_marks d hd G ρ hρ ν S hS hn hb h11 J free I r φ hr hφ F
    (fun j => basic_of_coordinates hS (fun (p : I j × Fin (r j)) (y : S) => (F j y).1 p.1 p.2) fun p => hF j p.1 p.2) eI er eφ eF N
  exact ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6, fun w g k hg => h7 w g.toLinearMap k hg⟩

/-- **Corollary 1.2, as printed.** "Let `P` and `W(y)` be as in Theorem D. A projective map that is defined on `conv W(y)` takes the set of vertices of `W(y)` onto itself if and only if it is an element
`g ∈ G` with `g y = y`."

Hand proof: (iv) gives `NamesDetermine` (`namesDetermine_of_print`). Then `projective_symmetries_iff` of ProjectiveSymmetriesIff.lean is the equivalence; its map `coordMap (ρ h)` is `ρ(h)` in coordinates.
Fidelity: the printed words and each difference are at `Corollary_1_2_printed`. `P` and `W` have the properties (i), (ii) and (iv) as hypotheses, so the theorem holds for more `P` and `W` than the print has.
No published theorem is assumed. -/
theorem corollary_1_2_print : Corollary_1_2_printed := by
  intro G _ d ρ S _ _ V _ v s Θ W H D y g hg
  have e : ∀ (h : G) (x : Fin d → ℝ), coordMap (ρ h) x = (ρ h (point x)).ofLp := fun h x => congrArg WithLp.ofLp (coordMap_point (ρ h) x)
  have := projective_symmetries_iff ρ v s Θ W H (namesDetermine_of_print D) y g hg
  simp only [e] at this
  exact this

/-- **Theorem 4.3, as printed**; the words are at `Theorem_4_3_printed`: "Let `d ≥ 4`, let `K = ℚ(κ₁)` be a real number field, and let `G` be a finite subgroup of `GL_d(K)`. ... For each `N` there are `P`, `s`,
`Θ`, `W`, `e_j` with (i) to (iv) of Theorem D and with (a), (b) and (c)."

Hand proof: this is `theorem_F` of `Fields/TheoremF.lean`, whose first comment has the proof. Its clause (iv) is for all linear maps, so it holds for the linear bijections of the print.
Fidelity: the full printed words and each difference are at `Theorem_4_3_printed`. `theorem_F` does not need `Φ_{hj} = Φ_j`, so this hypothesis is not used. No published theorem is assumed. -/
theorem theorem_4_3_print : Theorem_4_3_printed := by
  intro d hd G _ _ κ hκ A hA hK ν _ S _ hS hn hG hr J _ _ free I _ r φ hrd hφ F hF eI er _ eF N
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, ⟨h4, h5, h6, h7⟩, h8, h9, h10⟩ := Fields.theorem_F hd G κ hκ A hA hK ν S hS hn hG hr J free I r φ hrd hφ F hF eI er eF N
  exact ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, ⟨h4, h5, h6, fun w g k hg => h7 w g.toLinearMap k hg⟩, h8, h9, h10⟩

/-- **Corollary 4.4, as printed.** "Let `d ≥ 4`, let `K` be a real number field, and let `G` be a finite subgroup of `GL_d(K)` that contains no reflection. For each `N` there are a projectively unique
`d`-polytope `P` with more than `N` vertices and with the least field of realization `K`, and an isomorphism `s : G → Aut(P)`. ..."

Hand proof: this is `corollary_F1` of `Fields/OnePoint.lean`, after the definitions are unfolded.
Fidelity: the full printed words are at `Corollary_4_4_printed`. No published theorem is assumed. -/
theorem corollary_4_4_print : Corollary_4_4_printed := fun d hd G _ _ K _ A hA hK hr N => Fields.corollary_F1 d hd G K A hA hK hr N

/-- **Corollary 4.5, as printed.** "Let `G` be a finite group, let `K` be a real number field, and let `d ≥ max(4, |G| - 1)`. For each `N` there is a projectively unique `d`-polytope with more than `N` vertices,
with an automorphism group isomorphic to `G` and with the least field of realization `K`."

Hand proof: this is `corollary_F2` of `Fields/EveryGroup.lean`; `d ≥ max(4, |G| - 1)` gives `d ≥ 4` and `|G| ≤ d + 1`.
Fidelity: the full printed words are at `Corollary_4_5_printed`. No published theorem is assumed. -/
theorem corollary_4_5_print : Corollary_4_5_printed := fun G _ _ K _ d hd N => Fields.corollary_F2 G K d (by omega) (by omega) N

/-- **Corollary 4.6, as printed.** "Let `r ≥ 3`, and let `K` be a real number field. The least dimension of a projectively unique polytope with the least field of realization `K` whose automorphism group contains
`(ℤ/2)^r` is `r + 1`. In dimension `r + 1` there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to `(ℤ/2)^r`."

Hand proof: this is `corollary_F3` of `Fields/EveryGroup.lean`, after the definitions are unfolded.
Fidelity: the full printed words are at `Corollary_4_6_printed`. No published theorem is assumed. -/
theorem corollary_4_6_print : Corollary_4_6_printed := fun r hr K _ => Fields.corollary_F3 r hr K

end NamelessShapes.Solution
