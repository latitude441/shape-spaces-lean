/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Solution

@[expose] public section

/-! The proofs of the statements of `Challenge.lean`. The definitions are those of `NamelessShapes/Challenge.lean`, `NamelessShapes/PrintedStatements.lean` and `AuditExtra/Challenge.lean`, which are the same as in `Challenge.lean`. -/

namespace Palomar

open NamelessShapes.Challenge AuditExtra.Challenge MvPolynomial

/-- **Theorem A (which spaces occur without names).** (i) Let `X ⊆ ℝ^n` be a non-empty set given by finitely many equations `f = 0`, finitely many strict inequalities `h > 0` and `k` weak inequalities `g_j ≥ 0`, for polynomials with rational coefficients. For each `d ≥ max(4, k + 1)` and each `N` there is a `d`-polytope with more than `N` vertices whose shape space without names is homeomorphic to `X`. (ii) Let `K` be a finite simplicial complex of dimension at most `n` and `L` a subcomplex with `|K| ≠ |L|`. For each `d ≥ max(4, n + 1)` and each `N` there is a `d`-polytope with more than `N` vertices whose shape space without names is homeomorphic to `|K| - |L|`. (iii) For each polytope, of any dimension, the shape space without names is locally compact, and it is homeomorphic to a bounded semialgebraic set over `ℚ` that is open in its closure. (iv) A non-empty topological space is homeomorphic to the shape space without names of some polytope if and only if it is homeomorphic to `|K| - |L|` for a finite simplicial complex `K` and a subcomplex `L`, possibly empty. -/
theorem theorem_A :
  (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
    X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X)) ∧
  (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), IsComplex K → IsComplex L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → space K ≠ space L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ)))) ∧
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (ShapeSpace₀ v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), IsSemialgebraic T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧
        Nonempty (ShapeSpace₀ v ≃ₜ T)) ∧
  (∀ (X : Type) [TopologicalSpace X] [Nonempty X],
      (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace₀ v)) ↔
        ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ)))) :=
  NamelessShapes.Solution.theorem_A

/-- **Theorem B (names make a difference).** Let `T_m` be the star with `m ≥ 1` legs, that is, `m` half-open intervals `[0,1)` glued at `0`. (i) If `m` is odd, then no polytope of any dimension has an open subset of its shape space with names that is homeomorphic to `T_m`. The shape space with names of a polytope is never homeomorphic to `[0,1]`. (ii) If `m` is even, then for each `d ≥ 4` and each `N` there is a `d`-polytope with more than `N` vertices whose shape space with names is homeomorphic to `T_m`. (iii) For every `m`, each `d ≥ 4` and each `N` there are `d`-polytopes with more than `N` vertices whose shape spaces without names are homeomorphic to `T_m` and to `[0,1]`. -/
theorem theorem_B :
  ∀ m : ℕ, 1 ≤ m →
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (ShapeSpace v), IsOpen U → IsEmpty (U ≃ₜ NamelessShapes.Challenge.Star m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Set.Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
      N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ,
      (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star m)) ∧
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Set.Icc (0 : ℝ) 1)) :=
  NamelessShapes.Solution.theorem_B

/-- **Corollary 1.1 (finite shape spaces).** Let `1 ≤ l ≤ k` and `d ≥ 4`. For each `N` there is a `d`-polytope with more than `N` vertices whose realizations form exactly `k` projective classes with names and exactly `l` classes without names. Conversely, if a polytope of any dimension has a finite number `k` of classes with names and `l` classes without names, then `1 ≤ l ≤ k`. -/
theorem corollary_1_1 :
  (∀ d : ℕ, 4 ≤ d → ∀ N k l : ℕ, 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (ShapeSpace v) = k ∧ Finite (ShapeSpace v) ∧ Nat.card (ShapeSpace₀ v) = l ∧ Finite (ShapeSpace₀ v)) ∧
  (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ,
    Finite (ShapeSpace v) → Nat.card (ShapeSpace v) = k → Nat.card (ShapeSpace₀ v) = l → 1 ≤ l ∧ l ≤ k) :=
  NamelessShapes.Solution.corollary_1_1

/-- **Theorem C (equivariant universality).** Let `d ≥ 4`, and let `G` be a finite group that is isomorphic to a subgroup of `O(d)` without reflections. Let `G` act on a non-empty basic set `S` by basic maps. For each `N` there are a `d`-polytope `P` with more than `N` vertices, an isomorphism `s` from `G` to the automorphism group of its face lattice, and a homeomorphism `Θ` from its shape space with names to `S` with `Θ(s(g) c) = g Θ(c)`; and `Θ` induces a homeomorphism `Θ₀` from the shape space without names to `S/G`. The last three clauses say when the condition on `G` holds: if `G` is isomorphic to a subgroup of `SO(d)` (all determinants are `1`), or to a subgroup of `O(d-1)`, or if `|G| < d`. So each finite group occurs in all large dimensions. -/
theorem theorem_C :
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
    (Nat.card G < d → ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) :=
  NamelessShapes.Solution.theorem_C_print

/-- **Theorem D (the group acts by isometries, and faces can be prescribed).** Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set `S` by basic maps, and suppose that (1.1) no element of `G` that is a reflection fixes a point of `S`. Let `G` also act on a finite set `J`, possibly empty, such that only `1` fixes an element of `J`. For `j` in `J` let `F_j(y)`, `y ∈ S`, be realizations of a polytope `Φ_j` of dimension less than `d` whose coordinates are basic maps on `S`, with `Φ_{hj} = Φ_j` and `F_{hj}(hy) = F_j(y)`. For each `N` there are a `d`-polytope `P` with more than `N` vertices, an isomorphism `s` from `G` to its automorphism group, a homeomorphism `Θ` from its shape space with names to `S`, realizations `W(y)` of `P` in the class `Θ⁻¹(y)` that are continuous in `y`, and pairwise disjoint lists `e_j` of vertices of `P` such that: (i) `Θ(s(g) c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W(y)` to the vertex `s(g) a` of `W(gy)`; (iii) `e_{hj} = s(h) e_j`, and in every realization `w` of `P` the list `e_j` is a marked face with the shape `F_j(Θ([w]))`; (iv) in every realization of `P` a projective map that fixes each vertex is the identity. -/
theorem theorem_D :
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
    VertexFixingIsIdentity v :=
  NamelessShapes.Solution.theorem_D_print

/-- **The condition (1.1) of Theorem D cannot be dropped**, in any dimension `d ≥ 4`: without it, even the weaker form of Theorem D for regular coordinates and without the property (iv) is false. (The paper states this after Theorem E.) -/
theorem condition_is_needed :
  ∀ d : ℕ, 4 ≤ d → ¬ StatementD d False :=
  NamelessShapes.Solution.condition_is_needed

/-- **Corollary 1.2 (the symmetries of the realizations `W(y)`).** Let `P` and `W(y)` be as in Theorem D; of its conclusion only the continuity and the class of `W(y)` and the properties (i), (ii) and (iv) are used. A projective map that is defined on the convex hull of `W(y)` takes the set of the vertices of `W(y)` onto itself if and only if it is an element `h` of `G` with `h y = y`. The projective map is given by a linear bijection `g` of `ℝ × ℝ^d`; it takes `x` to `g(1,x)_2 / g(1,x)_1`, and it is the element `h` if `g` is a non-zero multiple of `(t, x) ↦ (t, h x)`. -/
theorem corollary_1_2 :
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W → VertexFixingIsIdentity v →
    ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), (∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) →
      ((fun x => (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range (W y).1 = Set.range (W y).1 ↔
        ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • ((t, (ρ h (point x)).ofLp) : ℝ × (Fin d → ℝ))) :=
  NamelessShapes.Solution.corollary_1_2_print

/-- **Corollary 1.3 (finitely many shapes and a prescribed group).** Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` and `k ≥ 1`, and suppose that `k` is even or that `G` contains no reflection. For each `N` there is a `d`-polytope with more than `N` vertices that has exactly `k` projective classes with names and an automorphism group isomorphic to `G`. -/
theorem corollary_1_3 :
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ → ∀ k : ℕ, 1 ≤ k →
    (Even k ∨ ∀ g, ¬ IsReflection (ρ g)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (ShapeSpace v) = k ∧ Nonempty (G ≃* Aut v) :=
  NamelessShapes.Solution.corollary_1_3

/-- **Corollary 1.4 (a symmetry that exchanges two shapes).** Let `d ≥ 4`, let `r` in `O(d)` with `r r = 1 ≠ r`, and let `A`, `B` be two realizations with rational coordinates of a polytope of dimension less than `d`. For each `N` there is a `d`-polytope with more than `N` vertices, with exactly two automorphisms `1` and `s` and exactly two classes `c₁ ≠ c₂` with names, and with disjoint lists `e₁` and `e₂ = s(e₁)` of vertices, such that in the realizations in `c₁` they are marked faces with the shapes `A` and `B`, and in those in `c₂` with the shapes `B` and `A`. There are realizations `w₁` in `c₁` and `w₂` in `c₂` with `r((w₁)_a) = (w₂)_{s(a)}` for all names `a`. -/
theorem corollary_1_4 :
  ∀ d : ℕ, 4 ≤ d → ∀ r : O d, r * r = 1 → r ≠ 1 → ∀ (I : Type) [Finite I] (k : ℕ), k < d → ∀ g : I → Fin k → ℝ, IsPolytope g →
    ∀ A B : Realization g, (∀ i a, ∃ q : ℚ, A.1 i a = q) → (∀ i a, ∃ q : ℚ, B.1 i a = q) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e₁ e₂ : I → V) (c₁ c₂ : ShapeSpace v) (w₁ w₂ : Realization v),
        N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
        c₁ ≠ c₂ ∧ (∀ c : ShapeSpace v, c = c₁ ∨ c = c₂) ∧ (∀ i, e₂ i = s (e₁ i)) ∧ Disjoint (Set.range e₁) (Set.range e₂) ∧
        (∀ w : Realization v, cls w = c₁ → IsMarkedFace A.1 w.1 e₁ ∧ IsMarkedFace B.1 w.1 e₂) ∧
        (∀ w : Realization v, cls w = c₂ → IsMarkedFace B.1 w.1 e₁ ∧ IsMarkedFace A.1 w.1 e₂) ∧
        cls w₁ = c₁ ∧ cls w₂ = c₂ ∧ ∀ a, r (point (w₁.1 a)) = point (w₂.1 (s a)) :=
  NamelessShapes.Solution.corollary_1_4

/-- **Corollary 4.5 (every finite group with every real number field).** Let `G` be a finite group, let `K` be a real number field, that is, a subfield of `ℝ` of finite degree over `ℚ`, and let `d ≥ max(4, |G| - 1)`. For each `N` there is a projectively unique `d`-polytope with more than `N` vertices whose automorphism group is isomorphic to `G` and whose least field of realization is `K`. (Projectively unique: the shape space with names has at most one point; it has one, because `v` is a realization.) -/
theorem corollary_4_5 :
  ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ), max 4 (Nat.card G - 1) ≤ d → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧ HasLeastField v K :=
  NamelessShapes.Solution.corollary_4_5_print

/-- **Theorem E (mirrors).** Let `P` be a polytope of any dimension `d` and `T` an affine reflection that takes the set of the vertices of a realization `w` of `P` onto itself. There is exactly one permutation `s` of the names with `T(w_a) = w_{s(a)}` for all `a`, and `s` is an automorphism. If the connected component of the class of `w` in the shape space with names is compact, then one of the following holds. (i) `P` has a facet `A` with `s(A) ≠ A` such that each vertex of `P` is in `A` or in `s(A)`. (ii) `P` has a vertex `a` with `s(a) ≠ a` such that each facet of `P` contains `a` or `s(a)`. -/
theorem theorem_E :
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), IsAffineReflection T →
    T '' Set.range w.1 = Set.range w.1 →
      ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsCompact (connectedComponent (cls w)) →
        (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z) :=
  NamelessShapes.Solution.theorem_E

/-- **Theorem 8.9 (mirrors in dimension four).** Let `P` be a `4`-polytope, and let an affine reflection take the set of the vertices of a realization `w` of `P` onto itself. If the connected component of the class of `w` in the shape space with names is compact, then `P` is projectively unique and has at most nine vertices. Nine is attained: the product of any two triangles is a `4`-polytope with nine vertices that satisfies the hypothesis. -/
theorem theorem_8_9 :
  (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ), IsPolytope v → HasMirrorInCompactComponent v → IsProjectivelyUnique v ∧ Nat.card V ≤ 9) ∧
  (∀ p q : Fin 3 → Fin 2 → ℝ, IsPolytope p → IsPolytope q →
    IsPolytope (planeProduct p q) ∧ Nat.card (Fin 3 × Fin 3) = 9 ∧ HasMirrorInCompactComponent (planeProduct p q)) :=
  AuditExtra.Solution.Theorem_8_9

end Palomar
