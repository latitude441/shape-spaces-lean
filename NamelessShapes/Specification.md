# Specification: "Projective realization spaces of unlabeled polytopes and equivariant universality"

This page has the Lean definitions of the 19 basic notions of the paper, the Lean statements of Theorems A to E, of Theorem 4.3 and of Corollaries 4.4 to 4.6, and the axioms of their proofs. A reader who accepts these definitions and those of Mathlib needs no other file to know what is proved. The Lean text is copied from `NamelessShapes/Challenge.lean` and, for Theorems C and D, property (iv), Theorem 4.3 and Corollaries 4.4 to 4.6, from `NamelessShapes/PrintedStatements.lean`. The numbers after the names are line numbers, in `Challenge.lean` if no file is named. The first file imports only Mathlib; the second imports only the first. The definitions and this page were written with AI systems.

How to read: `v : V → Fin d → ℝ` is a list of points of `ℝ^d` with names in `V`. `≃` is a bijection, `≃ₜ` a homeomorphism, `≃*` an isomorphism of groups, `≃ₗ` a linear bijection, `→*` a homomorphism. `aeval x f` is the value of the polynomial `f` at `x`. `Quot r` has the quotient topology.

## 1. Definitions

**1. Polytope** (`IsPolytope` 51). A finite list `v` of points of `ℝ^d`, indexed by the set `V` of names, that spans `ℝ^d` affinely and in which no point is in the convex hull of the others. *Print:* Section 2.1, same. The definition does not say that `V` is finite; each theorem says it (`Fintype V`, `Finite V`).

```lean
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

**2. Face, facet** (`IsFace` 56, `IsFacet` 60). A set of names is a face if some affine function is `≥ 0` at all vertices and is `0` exactly at the vertices with these names; a facet is a maximal face other than the whole polytope. *Print:* Section 2.1 ("faces are written as sets of names"), same. The empty face and the whole polytope count as faces.

```lean
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

**3. Realization** (`IsCombIso` 64, `Realization` 75). A realization of `v` is a polytope in the same `ℝ^d` with the same names and the same faces. *Print:* Section 2.1, `Real(P) ⊂ (ℝ^d)^V`, same. A subtype `{w // ...}` has the subspace topology, here from the space of all lists of points.

```lean
def IsCombIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)
abbrev Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}
```

**4. Projective equivalence** (`IsProjIso` 68). A linear bijection of `ℝ × ℝ^d` takes the vector `(1, v_i)` of each vertex to a positive multiple of the vector of the vertex `σ(i)` of `w`. *Print:* Section 2.1, `A ŵ_a = c_a ŵ'_β(a)` with `c_a > 0`, same; the print puts the coordinate 1 last. Reflections are allowed.

```lean
def IsProjIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**5. Shape space with names** (`ShapeSpace` 78, `cls` 84). The realizations modulo the projective maps that keep each name, with the quotient topology; `cls w` is the class `[w]`. *Print:* `M(P)` of Section 2.1, same. `Quot` is the quotient by the equivalence relation that is generated; the relation is one already (`Solution.names_equivalence`).

```lean
abbrev ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)
abbrev cls {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w
```

**6. Shape space without names** (`ShapeSpace₀` 81, `cls₀` 87). The realizations modulo the projective maps that take the vertices to the vertices, after any bijection `σ` of the names, with the quotient topology. *Print:* `M₀(P)` of Section 2.1, same (`Solution.no_names_equivalence`). It is `M(P)/Aut(P)`, as printed in Lemma 2.1 (`lem_forget`).

```lean
abbrev ShapeSpace₀ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ
abbrev cls₀ {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace₀ v := Quot.mk _ w
```

**7. Automorphisms, change of names** (`Aut` 90, `IsRenamed` 103). `Aut v` is the group of the permutations of the names that take faces to faces in both directions; `IsRenamed σ w w'` says that `w'` is `σw`, that is `w'_σ(a) = w_a`. *Print:* Section 2.1, `(αw)_α(a) = w_a`, same. For `σ` in `Aut v` there is exactly one such `w'` (`Solution.exists_renamed`).

```lean
def Aut {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Subgroup (Equiv.Perm V) where
  carrier := {σ | IsCombIso v v σ}
  one_mem' := fun Z => by simp
  mul_mem' := fun {a b} ha hb Z => by
    rw [Equiv.Perm.coe_mul, Set.image_comp]
    exact (hb Z).trans (ha _)
  inv_mem' := fun {a} ha Z => by
    have h : a '' ((a⁻¹ : Equiv.Perm V) '' Z) = Z := by
      rw [← Set.image_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Set.image_id]
    exact (h ▸ ha ((a⁻¹ : Equiv.Perm V) '' Z)).symm
def IsRenamed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Equiv.Perm V) (w w' : Realization v) : Prop := ∀ a, w'.1 (σ a) = w.1 a
```

**8. Marked face** (`IsMarkedFace` 107). The list `e` names, without repetition, all vertices of one face of `w`, and an injective linear map takes the vectors of the vertices of `F` to positive multiples of the vectors of these vertices, in the given order. *Print:* Section 1.3, before Theorem D, same. The map is injective and not bijective because `F` lies in the smaller space `ℝ^r`.

```lean
def IsMarkedFace {I V : Type} {r d : ℕ} (F : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, F i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))
```

**9. Basic set** (`IsBasic` 115, `IsSemialgebraic` 132). The real solutions of finitely many equations `f = 0` and strict inequalities `f > 0` with rational polynomials; a semialgebraic set over `ℚ` is a finite union of basic sets. *Print:* Section 2.2, same. The coordinates are indexed by a set `ν` in place of `1, .., n`; each theorem says that `ν` is finite.

```lean
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}
def IsSemialgebraic {ν : Type} (S : Set (ν → ℝ)) : Prop := ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ B ∈ F, IsBasic B) ∧ S = ⋃₀ F
```

**10. Basic map, action by basic maps** (`IsBasicMap` 123, `ActsByBasicMaps` 128). A continuous map `f` on `S` such that, for some continuous map `e : S → ℝ^κ`, `κ` finite, the set of the points `(y, e(y), f(y))` is a basic set; a group acts by basic maps if each `y ↦ gy` is one. *Print:* Section 2.2, same. Regular maps and `√y` on `{y > 0}` are basic, as printed (`Remarks.regular_isBasicMap`, `Remarks.sqrt_isBasicMap`).

```lean
def IsBasicMap {ν μ : Type} {S : Set (ν → ℝ)} (f : S → μ → ℝ) : Prop :=
  Continuous f ∧ ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ),
    Continuous e ∧ IsBasic (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ))
def ActsByBasicMaps (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] : Prop :=
  ∀ g : G, IsBasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)
```

**11. Space of orbits** (`OrbitSpace` 135). `S/G` with the quotient topology. *Print:* Theorem C, same.

```lean
abbrev OrbitSpace (G : Type) [Group G] (S : Type) [MulAction G S] : Type := Quot fun y y' : S => ∃ g : G, g • y = y'
```

**12. Isometries and reflections** (`O` 140, `point` 143, `IsReflection` 146, `IsAffineReflection` 149). `O d` is the group of the linear isometries of the Euclidean `ℝ^d`, and `point` reads a list of coordinates as a point of it. A reflection is the orthogonal one in the hyperplane orthogonal to some `a ≠ 0`; an affine reflection is an affine involution, not the identity, that fixes a hyperplane pointwise. *Print:* Sections 2.3 and 1.4, same. A finite subgroup of `O(d)` is a finite group `G` with an injective homomorphism `ρ : G →* O d`.

```lean
abbrev O (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)
noncomputable abbrev point {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
def IsReflection {d : ℕ} (r : O d) : Prop := ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧ r = (Submodule.span ℝ {a})ᗮ.reflection
def IsAffineReflection {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Prop :=
  T ≠ AffineMap.id ℝ _ ∧ (∀ x, T (T x) = x) ∧ ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ x, b + ∑ k, a k * x k = 0 → T x = x
```

**13. Complex, star** (`IsComplex` 155, `space` 159, `Star` 168). A complex is a set of non-empty subsets of a finite set that contains the non-empty subsets of its members; `space K` is its standard geometric realization in `ℝ^ι`; `Star m` is `m` copies of `[0,1)` with the points `0` identified. *Print:* Section 1.2, same up to homeomorphism: the print speaks of a finite simplicial complex, Lean of an abstract one in its standard position.

```lean
def IsComplex {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K
def space {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}
abbrev Star (m : ℕ) : Type := Quot fun p q : Fin m × Set.Ico (0 : ℝ) 1 => p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)
```

**14. Properties (i) and (ii) of Theorem D** (`IsEquivariant` 232). `W(y)` is continuous in `y` and lies in the class `Θ⁻¹(y)`; (i) `Θ(s(g)c) = gΘ(c)`, written for realizations; (ii) the isometry `g` takes the vertex `a` of `W(y)` to the vertex `s(g)a` of `W(gy)`. *Print:* Theorem D, same (`Solution.equivariant_iff` compares the two forms of (i)).

```lean
structure IsEquivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) : Prop where
  continuous : Continuous W
  inClass : ∀ y, cls (W y) = Θ.symm y
  equivariant : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
  isometry : ∀ g y a, ρ g (point ((W y).1 a)) = point ((W (g • y)).1 ((s g : Equiv.Perm V) a))
```

**15. Property (iv) of Theorem D** (`VertexFixingIsIdentity` 53 of `PrintedStatements.lean`). In each realization, a linear bijection of `ℝ × ℝ^d` that takes the vector of each vertex to a multiple of itself is a multiple of the identity. *Print:* Theorem D (iv), same: "a projective map that fixes each vertex is the identity".

```lean
def VertexFixingIsIdentity {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    (∀ a, g (1, w.1 a) = k a • ((1, w.1 a) : ℝ × (Fin d → ℝ))) → ∃ c : ℝ, ∀ z, g z = c • z
```

**16. Regular function** (`IsRegular` 119). A function on a set `S` that is one quotient of two polynomials with rational coefficients on all of `S`, whose denominator has no zero on `S`. *Print:* Section 2.2, same.

```lean
def IsRegular {ν : Type} {S : Set (ν → ℝ)} (f : S → ℝ) : Prop :=
  ∃ p q : MvPolynomial ν ℚ, ∀ y : S, aeval (y : ν → ℝ) q ≠ 0 ∧ f y = aeval (y : ν → ℝ) p / aeval (y : ν → ℝ) q
```

**17. Reflection in a group of matrices** (`IsLinearReflection` 103 of `PrintedStatements.lean`). A linear bijection of `ℝ^d`, not the identity, that fixes each point of a hyperplane through `0`. *Print:* Section 4.3, same for the elements of a finite group. No inner product is used.

```lean
def IsLinearReflection {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  A ≠ 1 ∧ ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∀ x : Fin d → ℝ, ∑ k, a k * x k = 0 → A x = x
```

**18. Regular in the coordinates of the realization, regular in both directions** (`IsRegularInRealization` 108, `IsRegularInBothDirections` 114 of `PrintedStatements.lean`). The function `f` is on all realizations of `v` one quotient of two rational polynomials in the coordinates of the realization, with a denominator without zeros there. `Θ` is regular in both directions if the coordinates of `Θ([w])` are such functions and if there are realizations `W(y)` in the classes `Θ⁻¹(y)` whose coordinates are regular functions of `y`. *Print:* Section 4.3, same.

```lean
def IsRegularInRealization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : Realization v → ℝ) : Prop :=
  ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
    f w = MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) p / MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q
def IsRegularInBothDirections {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ k, IsRegularInRealization v fun w => (Θ (cls w)).1 k) ∧ ∃ W : S → Realization v, (∀ y, cls (W y) = Θ.symm y) ∧ ∀ a k, IsRegular fun y => (W y).1 a k
```

**19. Least field of realization** (`HasLeastField` 118 of `PrintedStatements.lean`). For each subfield `L` of `ℝ` there is a realization with all coordinates in `L` if and only if `K ⊆ L`. *Print:* Section 4.3, same.

```lean
def HasLeastField {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : Subfield ℝ) : Prop :=
  ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L
```

## 2. Statements of the main theorems

Each is a definition of type `Prop`. The named theorem in `Solution.lean` or `PrintedSolution.lean` has this proposition as its type.

**Theorem A** (`Challenge.lean:184`; proof `Solution.theorem_A`): the spaces without names; the four parts are (i) to (iv) of the print.

```lean
def Theorem_A : Prop :=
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
        ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ))))
```

**Theorem B** (`Challenge.lean:203`; proof `Solution.theorem_B`): stars and the closed interval; the second part is the sentence "In particular" of (i).

```lean
def Theorem_B : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (ShapeSpace v), IsOpen U → IsEmpty (U ≃ₜ Star m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Set.Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
      N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ Star m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ,
      (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Star m)) ∧
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Set.Icc (0 : ℝ) 1))
```

**Theorem C** (`PrintedStatements.lean:40`; proof `Solution.theorem_C_print`): each action of a finite group; the last three parts are the three sufficient conditions.

```lean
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
```

**Theorem D** (`PrintedStatements.lean:72`; proof `Solution.theorem_D_print`): the equivariant theorem with marked faces. `eI`, `er` and the two equations with `cast` say `Φ_hj = Φ_j` and `F_hj(hy) = F_j(y)`; a `cast` changes no name and no number.

```lean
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
```

**Theorem E** (`Challenge.lean:305`; proof `Solution.theorem_E`): reflections. The print has `d ≥ 1`; for `d = 0` there is no affine reflection.

```lean
def Theorem_E : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), IsAffineReflection T →
    T '' Set.range w.1 = Set.range w.1 →
      ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsCompact (connectedComponent (cls w)) →
        (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z)
```

**Theorem 4.3** (`PrintedStatements.lean:136`; proof `Solution.theorem_4_3_print`): fields of realization with a finite group of matrices. `κ` is `κ₁`, and `K` is `IntermediateField.adjoin ℚ {κ}`; the comments in the Lean text name the parts.

```lean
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
```

**Corollary 4.4** (`PrintedStatements.lean:172`; proof `Solution.corollary_4_4_print`): projectively unique polytopes with a given least field and a given group of matrices without reflections.

```lean
def Corollary_4_4_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))), Function.Injective A →
    (∀ g k i, A g (Pi.single k 1) i ∈ K) → (∀ g, ¬ IsLinearReflection (A g)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ HasLeastField v K ∧
      ∃ w : Realization v, (∀ a k, w.1 a k ∈ K) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a)
```

**Corollary 4.5** (`PrintedStatements.lean:183`; proof `Solution.corollary_4_5_print`): every finite group and every real number field.

```lean
def Corollary_4_5_printed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ), max 4 (Nat.card G - 1) ≤ d → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧ HasLeastField v K
```

**Corollary 4.6** (`PrintedStatements.lean:192`; proof `Solution.corollary_4_6_print`): the least dimension for the groups `(ℤ/2)^r`.

```lean
def Corollary_4_6_printed : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (K : Subfield ℝ) [FiniteDimensional ℚ K],
    IsLeast {d : ℕ | ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ (∃ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ) ∧ HasLeastField v K} (r + 1) ∧
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧ HasLeastField v K
```

`Challenge.lean` also has shorter forms `Theorem_C` and `Theorem_D`, which say less than the print; do not judge the paper by them. Corollaries 1.1, 1.3 and 1.4 and the sentence that condition (1.1) cannot be dropped are in `Challenge.lean` (`Corollary_1_1`, `Corollary_1_3`, `Corollary_1_4`, `Condition_needed`), and Corollary 1.2 is `Corollary_1_2_printed`.

## 3. Axioms

Output of `#print axioms`, run on Mon Dec 28 2026 against the compiled files of this repository. The three axioms are the standard ones of Lean. A `sorry` would show as `sorryAx`. The last eight lines are results that are only in a longer edition of the paper, which is not public: Corollary 5.2, Theorem 8.16 (two theorems), Theorem 8.19, Theorem 4.3 and Corollaries 4.4 to 4.6. The other two, Lemmas 8.17 and 8.18, are in `AXIOMS.txt`.

```
'NamelessShapes.Solution.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.theorem_C_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.theorem_D_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.theorem_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.condition_is_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_1_2_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.RegularMaps.regular_maps_without_names' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.KeptExact.kept_if' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.KeptExact.kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Reflections.reversed_lines_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.theorem_4_3_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_4_4_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_4_5_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'NamelessShapes.Solution.corollary_4_6_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`bash check.sh NamelessShapes` repeats the build and this test for all 226 names of the axiom list.
