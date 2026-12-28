/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NamelessShapes.Challenge

/-!
# The printed forms of Theorem C, Theorem D and Corollary 1.2

`Theorem_C`, `Theorem_D` and `Corollary_1_2` of `Challenge.lean` say less than the print. This file states the three printed forms: three definitions of type `Prop`, written with Mathlib and the definitions
of `Challenge.lean` only, and one definition for the clause (iv) of Theorem D. They are proved in `PrintedSolution.lean`.
The paper: Projective realization spaces of unlabeled polytopes and equivariant universality.

=== HAND PROOF
This file holds definitions only and proves nothing.

=== FIDELITY
Given at each definition.

Reader verdict (each statement was read without its comments and without its proof, and then compared with the printed text): `Theorem_C_printed` SAME as Theorem C, `Theorem_D_printed` SAME as Theorem D.
`Corollary_1_2_printed` STRONGER than Corollary 1.2: it holds for all `P` and `W` with the properties (i), (ii) and (iv), not only for those that Theorem D gives; the equivalence is the printed one.
-/

namespace NamelessShapes.Challenge

/-- **Theorem C, as printed.** "Let `G` be a finite group that acts on a non-empty basic set `S` by basic maps, let `d ≥ 4`, and suppose that `G` is isomorphic to a subgroup of `O(d)` that contains no
reflection. This is so if `G` is isomorphic to a subgroup of `SO(d)` or of `O(d-1)`, and for each finite group `G` if `d > |G|`. For each `N` there are a `d`-polytope `P` with more than `N`
vertices, an isomorphism `s : G → Aut(P)` and a homeomorphism `Θ : M(P) → S` with `Θ(s(g) c) = g Θ(c)` for all `g ∈ G`, `c ∈ M(P)`, and `Θ` induces a homeomorphism `M₀(P) → S/G`."

Hand proof: see `theorem_C_print` in `PrintedSolution.lean`.
Fidelity: "isomorphic to a subgroup of `O(m)`" is "there is an injective homomorphism into `O(m)`"; a subgroup of `SO(m)` is one with all determinants `1`. The clause `Θ(s(g) c) = g Θ(c)` is written, as in
`Theorem_C`, for realizations: `Θ(class of w') = g Θ(class of w)` if `w'_{s(g)a} = w_a` for all names `a` (`equivariant_iff` of `Solution.lean` says that both are the same). "`Θ` induces `Θ₀`" is
`Θ₀(class without names of w) = orbit of Θ(class of w)`. The three sufficient conditions are stated under the standing hypotheses `d ≥ 4`, `G` finite. No other difference. -/
def Theorem_C_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G],
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
          N < Fintype.card V ∧ IsPolytope v ∧
          (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
          ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) →
      ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) ∧
    ((∃ ρ : G →* O (d - 1), Function.Injective ρ) → ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) ∧
    (Nat.card G < d → ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g))

/-- Clause (iv) of Theorem D: "in every realization of `P` a projective map that fixes each vertex is the identity". A projective map is given by a linear bijection `g` of `ℝ × ℝ^d`; it fixes the
vertex `w_a` if `g (1, w_a)` is a multiple of `(1, w_a)`; it is the identity if `g` is a multiple of the identity.

Fidelity: the clause as printed; this is how `IsProjIso` writes projective maps. The factors `k a` have no sign condition. -/
def VertexFixingIsIdentity {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    (∀ a, g (1, w.1 a) = k a • ((1, w.1 a) : ℝ × (Fin d → ℝ))) → ∃ c : ℝ, ∀ z, g z = c • z

/-- **Theorem D, as printed.** "Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set `S` by basic maps, and suppose that (1.1) no element of `G` that is a reflection in a
hyperplane fixes a point of `S`. Let `G` also act on a finite set `J`, which can be empty, such that only `1` fixes an element of `J`. For `j ∈ J` let `F_j(y)`, `y ∈ S`, be realizations of a polytope `Φ_j` of
dimension less than `d` whose coordinates are basic maps on `S`, for example regular functions, with `Φ_{hj} = Φ_j` and (1.2) `F_{hj}(hy) = F_j(y)`. For each `N` there are a `d`-polytope `P` with more than
`N` vertices, an isomorphism `s : G → Aut(P)`, a homeomorphism `Θ : M(P) → S`, realizations `W(y)` of `P` in the class `Θ⁻¹(y)` that are continuous in `y ∈ S`, and pairwise disjoint lists `e_j`, `j ∈ J`,
of vertices of `P` such that (i) `Θ(s(g)c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W(y)` to the vertex `s(g)a` of `W(gy)`; (iii) `e_{hj} = s(h) e_j`, vertex by vertex, and in every
realization `w` of `P` the list `e_j` is a marked face with the shape `F_j(Θ([w]))`; (iv) in every realization of `P` a projective map that fixes each vertex is the identity."

Hand proof: see `theorem_D_print` in `PrintedSolution.lean`.
Fidelity: the finite subgroup of `O(d)` is a finite group `G` with an injective homomorphism `ρ`. "Coordinates are basic maps" is: each coordinate `y ↦ F_j(y)_{i,a}`, alone, is a basic map (to `ℝ^1`).
`Φ_j` has the finite set of names `I j`, dimension `r j` and vertices `φ j`; `Φ_{hj} = Φ_j` and (1.2) are written for names, dimensions and coordinates, as in `StatementD`. (i), (ii), continuity and the
class of `W(y)` are `IsEquivariant`; (i) is written for realizations. (iv) is `VertexFixingIsIdentity`. "For example regular functions" is not a separate clause. No other difference. -/
def Theorem_D_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsBasicMap fun (y : S) (_ : Unit) => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧
    VertexFixingIsIdentity v

/-- **Corollary 1.2, as printed.** "Let `P` and `W(y)` be as in Theorem D. A projective map that is defined on `conv W(y)` takes the set of vertices of `W(y)` onto itself if and only if it is an element
`g ∈ G` with `g y = y`."

Hand proof: see `corollary_1_2_print` in `PrintedSolution.lean`.
Fidelity: `P`, `s`, `Θ`, `W` have the properties of Theorem D that concern them: `IsEquivariant` (continuity, class, (i), (ii)) and (iv). No further hypothesis on `G`, `S` or `d` is made (more general). The
projective map is given by a linear bijection `g` of `ℝ × ℝ^d`; it takes `x` to `g(1,x)_2 / g(1,x)_1` and is defined on `conv W(y)` if `g(1,x)_1 ≠ 0` there. "It is an element `h`" means: the two projective
maps are equal, that is `g` is a non-zero multiple of `(t, x) ↦ (t, ρ(h) x)`. -/
def Corollary_1_2_printed : Prop :=
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W → VertexFixingIsIdentity v →
    ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), (∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) →
      ((fun x => (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range (W y).1 = Set.range (W y).1 ↔
        ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • ((t, (ρ h (point x)).ofLp) : ℝ × (Fin d → ℝ)))

end NamelessShapes.Challenge
