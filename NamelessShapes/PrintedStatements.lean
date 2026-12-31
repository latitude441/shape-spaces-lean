/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The printed forms of Theorem C, Theorem D, Corollary 1.2, Theorem 4.3 and Corollaries 4.4 to 4.6

`Theorem_C`, `Theorem_D` and `Corollary_1_2` of `Challenge.lean` say less than the print. This file states the three printed forms: three definitions of type `Prop`, written with Mathlib and the definitions
of `Challenge.lean` only, and one definition for the clause (iv) of Theorem D. They are proved in `PrintedSolution.lean`.
The last part states Theorem 4.3 and Corollaries 4.4 to 4.6 (fields of realization) in the same way, with four further definitions.
The paper: Projective realization spaces of unlabeled polytopes and equivariant universality.

=== HAND PROOF
This file holds definitions only and proves nothing.

=== FIDELITY
Given at each definition.

Reader verdict (each statement was read without its comments and without its proof, and then compared with the printed text): `Theorem_C_printed` SAME as Theorem C, `Theorem_D_printed` SAME as Theorem D.
`Corollary_1_2_printed` STRONGER than Corollary 1.2: it holds for all `P` and `W` with the properties (i), (ii) and (iv), not only for those that Theorem D gives; the equivalence is the printed one.
Theorem 4.3 and Corollaries 4.4 to 4.6: the reader saw the theorems `theorem_F`, `corollary_F1`, `corollary_F2` and `corollary_F3` of the folder `Fields/`, not the four forms here. `CORRESPONDENCE.md` has the verdicts and the differences.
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

/-! ## Theorem 4.3 and Corollaries 4.4 to 4.6: fields of realization -/

/-- The word "reflection" of Section 4.3, for a finite group of matrices that need not be orthogonal: a linear bijection `A` of `ℝ^d`, not the identity, that fixes each point of a hyperplane through `0`. The
hyperplane is the set of the zeros of the linear form with the coefficients `a`, `a ≠ 0`. -/
def IsLinearReflection {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  A ≠ 1 ∧ ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∀ x : Fin d → ℝ, ∑ k, a k * x k = 0 → A x = x

/-- "Regular in the coordinates of the realization": the function `f` is on all realizations of `v` one quotient of two polynomials with rational coefficients in the coordinates of the realization, and the
denominator has no zero there. -/
def IsRegularInRealization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : Realization v → ℝ) : Prop :=
  ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
    f w = MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) p / MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q

/-- "Regular in both directions": the coordinates of `Θ([w])` are regular in the coordinates of the realization `w`, and there are realizations `W(y)` in the classes `Θ⁻¹(y)` whose coordinates are regular
functions of `y ∈ S`. -/
def IsRegularInBothDirections {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ k, IsRegularInRealization v fun w => (Θ (cls w)).1 k) ∧ ∃ W : S → Realization v, (∀ y, cls (W y) = Θ.symm y) ∧ ∀ a k, IsRegular fun y => (W y).1 a k

/-- "The least field of realization `K`": for each subfield `L` of `ℝ` there is a realization with all coordinates in `L` if and only if `K ⊆ L`. -/
def HasLeastField {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : Subfield ℝ) : Prop :=
  ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L

/-- **Theorem 4.3, as printed.** "Let `d ≥ 4`, let `K = ℚ(κ₁)` be a real number field, and let `G` be a finite subgroup of `GL_d(K)`. Let `G` act on a non-empty basic set `S` by regular maps, such that no
reflection in `G` fixes a point of `S`. Let `J`, `Φ_j` and `F_j(y)` be as in Theorem D, where the coordinates of the `F_j(y)` are regular functions on `S`. For each `N` there are a `d`-polytope `P` with more
than `N` vertices, an isomorphism `s : G → Aut(P)`, a homeomorphism `Θ : M(P) → S`, realizations `W(y)` in the classes `Θ⁻¹(y)` and pairwise disjoint lists `e_j` of vertices of `P` with the properties (i) to
(iv) of Theorem D, where in (ii) the linear map `g` takes the place of the isometry, and with the following properties. (a) The coordinates of `Θ([w])` and the constant `κ₁` are regular in the coordinates of
the realization `w` of `P`. The coordinates of `W(y)` are regular functions of the point `(y, κ₁)`. (b) For each subfield `L` of `ℝ` and each `y ∈ S` the class `Θ⁻¹(y)` is over `L` if and only if
`K(y) ⊆ L`. The same is true for its image in `M₀(P)`, and `K(gy) = K(y)`. (c) If the constant function `κ₁` is regular on `S`, then `Θ` is regular in both directions."

Hand proof: see `theorem_4_3_print` in `PrintedSolution.lean`.
Fidelity: the finite subgroup of `GL_d(K)` is a finite group `G` with an injective homomorphism `A` into the linear bijections of `ℝ^d` whose matrices have entries in `ℚ(κ)`. `J`, `Φ_j`, `F_j` and (iii), (iv)
are written as in `Theorem_D_printed`. `K(y) ⊆ L` is: `κ` and all coordinates of `y` are in `L`. (b) is written for the class of a realization `w₀`, with `y = Θ([w₀])`; `K(gy) = K(y)` is: the coordinates of
`gy` are in `L` if and only if those of `y` are, for each `L`. -/
def Theorem_4_3_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (κ : ℝ), IsAlgebraic ℚ κ →
  ∀ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Function.Injective A → (∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ}) →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → (∀ (g : G) k, IsRegular fun y : S => (g • y : S).1 k) →
  (∀ g, IsLinearReflection (A g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧
    -- (i), the class of `W(y)`, and (ii)
    ((∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧ (∀ y, Θ (cls (W y)) = y) ∧
      ∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
    -- (iii) and (iv)
    ((∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
      (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ VertexFixingIsIdentity v) ∧
    -- (a)
    ((∀ k, IsRegularInRealization v fun w => (Θ (cls w)).1 k) ∧ IsRegularInRealization v (fun _ => κ) ∧
      ∀ a k, ∃ p q : MvPolynomial (ν ⊕ Unit) ℚ, ∀ y : S, MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) q ≠ 0 ∧
        (W y).1 a k = MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) p / MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) q) ∧
    -- (b)
    (∀ L : Subfield ℝ, (∀ w₀ : Realization v, (∃ w : Realization v, cls w = cls w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
      (∀ w₀ : Realization v, (∃ w : Realization v, cls₀ w = cls₀ w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
      ∀ (g : G) (y : S), (∀ k, (g • y : S).1 k ∈ L) ↔ ∀ k, y.1 k ∈ L) ∧
    -- (c)
    ((IsRegular fun _ : S => κ) → IsRegularInBothDirections Θ)

/-- **Corollary 4.4, as printed.** "Let `d ≥ 4`, let `K` be a real number field, and let `G` be a finite subgroup of `GL_d(K)` that contains no reflection. For each `N` there are a projectively unique
`d`-polytope `P` with more than `N` vertices and with the least field of realization `K`, and an isomorphism `s : G → Aut(P)`. Some realization `w` of `P` has all its coordinates in `K`, and each `g ∈ G` takes
the vertex `w_a` to the vertex `w_{s(g)a}`, for all names `a`."

Hand proof: see `corollary_4_4_print` in `PrintedSolution.lean`.
Fidelity: a real number field is a subfield of `ℝ` of finite degree over `ℚ`. Projectively unique is: the shape space with names has at most one point; it is not empty, because `v` is a realization. -/
def Corollary_4_4_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))), Function.Injective A →
    (∀ g k i, A g (Pi.single k 1) i ∈ K) → (∀ g, ¬ IsLinearReflection (A g)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ HasLeastField v K ∧
      ∃ w : Realization v, (∀ a k, w.1 a k ∈ K) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a)

/-- **Corollary 4.5, as printed.** "Let `G` be a finite group, let `K` be a real number field, and let `d ≥ max(4, |G| - 1)`. For each `N` there is a projectively unique `d`-polytope with more than `N` vertices,
with an automorphism group isomorphic to `G` and with the least field of realization `K`."

Hand proof: see `corollary_4_5_print` in `PrintedSolution.lean`.
Fidelity: the words are those of `Corollary_4_4_printed`. The difference `|G| - 1` is not negative, because `G` has at least one element. -/
def Corollary_4_5_printed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ), max 4 (Nat.card G - 1) ≤ d → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧ HasLeastField v K

/-- **Corollary 4.6, as printed.** "Let `r ≥ 3`, and let `K` be a real number field. The least dimension of a projectively unique polytope with the least field of realization `K` whose automorphism group contains
`(ℤ/2)^r` is `r + 1`. In dimension `r + 1` there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to `(ℤ/2)^r`."

Hand proof: see `corollary_4_6_print` in `PrintedSolution.lean`.
Fidelity: `(ℤ/2)^r` is the group of the functions from `r` elements to the units `1, -1` of `ℤ`. "Contains" is: there is an injective homomorphism. "Arbitrarily many vertices" is: more than `N`, for each `N`. -/
def Corollary_4_6_printed : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (K : Subfield ℝ) [FiniteDimensional ℚ K],
    IsLeast {d : ℕ | ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ (∃ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ) ∧ HasLeastField v K} (r + 1) ∧
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧ HasLeastField v K

end NamelessShapes.Challenge
