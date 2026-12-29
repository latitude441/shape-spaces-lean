# Specification audit: the definitions

This file compares each definition of `Challenge.lean` with the definition in the paper or, for a standard notion, with the usual definition from general knowledge; no book page was opened (Section 14 of this file). It is a reading of definitions. It does not check proofs; Lean does
that. The test examples are stated here and are not run in Lean. `CORRESPONDENCE.md` compares the theorems with the printed text.

## 1. Result

| No. | Definition | Lean name | Compared with | Mark |
|---|---|---|---|---|
| 1 | polytope | `IsPolytope` | Section 2.1 of the paper; textbook | SAME WITH A CONVENTION (list of vertices; the definition allows an infinite list, and no theorem uses one) |
| 2 | face, facet | `IsFace`, `IsFacet` | textbook | SAME |
| 3 | isomorphism of face lattices | `IsCombIso` | textbook | SAME |
| 4 | projective equivalence with given names | `IsProjIso` | Section 2.1 of the paper | SAME (reflections are allowed) |
| 5 | realization, shape space with names | `Realization`, `ShapeSpace`, `cls` | Section 2.1 of the paper | SAME |
| 6 | shape space without names | `ShapeSpace₀`, `cls₀` | Section 2.1 of the paper | SAME |
| 7 | group of automorphisms, change of names | `Aut`, `IsRenamed` | Section 2.1 of the paper | SAME |
| 8 | marked face | `IsMarkedFace` | the paper, before Theorem D | SAME |
| 9 | basic set, regular function, basic map | `IsBasic`, `IsRegular`, `IsBasicMap`, `ActsByBasicMaps` | Section 2.2 of the paper | SAME |
| 10 | semialgebraic set over `ℚ` | `IsSemialgebraic` | textbook | SAME |
| 11 | space of orbits | `OrbitSpace` | textbook | SAME |
| 12 | `O(d)`, reflection, affine reflection | `O`, `IsReflection`, `IsAffineReflection` | Sections 1.1 and 2.3 of the paper | SAME |
| 13 | complex, its space | `IsComplex`, `space` | Section 6.1 of the paper | SAME |
| 14 | semialgebraic set over `ℝ` | `IsRealSemialgebraic` | textbook | SAME |
| 15 | star with `m` legs | `Star` | Section 7 of the paper | SAME |
| 16 | the properties (i) and (ii) of Theorem D | `IsEquivariant` | Theorem D | SAME |

This reading is about the definitions, and it found no hidden hypothesis in them. Theorem A (iv) has no hypothesis; Section 11 of this file has the theorem that its proof uses.

Three statements of `Challenge.lean` say less than the paper prints. The full forms are stated in `PrintedStatements.lean` with Mathlib and the definitions of `Challenge.lean` only, and `PrintedSolution.lean` proves them from the theorems named here:

- `Theorem_C` is for subgroups of `O(d-1)`. The print has each subgroup of `O(d)` without reflections: `Theorem_C_printed`, from `theorem_C_printed` in `TheoremCGroups.lean`.
- `Theorem_D` has marked faces with regular coordinates and does not have the clause (iv). The print has basic coordinates and (iv): `Theorem_D_printed`, from `theorem_D_basic_marks` in `BasicMarks.lean`.
- `Corollary_1_2` is for affine maps. The print has projective maps: `Corollary_1_2_printed`, from `projective_symmetries_iff` in `ProjectiveSymmetriesIff.lean`.

`PrintedStatements.lean` has one more definition, `VertexFixingIsIdentity`, for the clause (iv) of Theorem D: a linear bijection of `ℝ × ℝ^d` that takes each vector `(1, w_a)` of a realization `w` to a multiple of itself is a multiple of the identity. This is the printed clause.

The last part of `PrintedStatements.lean` states Theorem 4.3 and Corollaries 4.4 to 4.6. It has four more definitions, all from Section 4.3 of the paper:

- `IsLinearReflection`: a linear bijection of `ℝ^d` other than the identity that fixes each point of a hyperplane through `0`. This is the printed word "reflection" for a finite group of matrices. The printed definition is for elements of a finite group; the Lean definition is for every linear bijection and is used only for elements of finite groups.
- `IsRegularInRealization`: one quotient of two polynomials with rational coefficients in the coordinates of the realization, on all realizations, with a denominator that has no zero there. This is the printed definition.
- `IsRegularInBothDirections`: the coordinates of `Θ([w])` are regular in this sense, and there are realizations `W(y)` in the classes of `y` whose coordinates are regular functions on `S`. This is the printed definition.
- `HasLeastField`: for each subfield `L` of `ℝ` there is a realization with all coordinates in `L` if and only if `K ⊆ L`. This is the printed definition of the least field of realization.

`DefinitionTies.lean` tests three of the definitions below in Lean: `IsBasicMap` (Section 7 of this file), `ShapeSpace₀` (Section 4 of this file) and the clause (i) of `IsEquivariant` (Section 12 of this file).

## 2. How to read the Lean text

- `v : V → Fin d → ℝ` is a list of points of `ℝ^d`. The set `V` holds the names, and `v i k` is coordinate `k` of point `i`.
- `σ : V ≃ V'` is a bijection between two sets of names. `Fintype` and `Finite` say that a set is finite. `Prop` means "a statement".
- `X ≃ₜ Y` is a homeomorphism, and `G ≃* H` is an isomorphism of groups. `Nonempty (X ≃ₜ Y)` says that there is one, and `IsEmpty (X ≃ₜ Y)` says that there is none.
- `Quot r` is the quotient of a space by the equivalence relation that `r` generates, with the quotient topology.
- `aeval x f` is the value of the polynomial `f`, which has rational coefficients, at the real point `x`.

The definitions are quoted from `Challenge.lean`, which imports Mathlib only. `Library/` has its own copies, and `Solution.lean` proves the theorems for the definitions of `Challenge.lean`.

## 3. Polytope, face, facet, projective map (definitions 1 to 4)

```lean
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

def IsCombIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)

def IsProjIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
```

**In words.** A polytope is a list of points that span `ℝ^d` as an affine space, and no point is in the convex hull of the others. A set of names is a face if some affine function is `≥ 0` at all
vertices and is `0` exactly at the vertices with these names. A facet is a proper face that is contained in no other proper face. An isomorphism of the face lattices is a bijection of the names that
takes faces to faces and non-faces to non-faces. A projective map is an invertible linear map of `ℝ^(d+1)` that takes the vector `(1, x)` of each vertex to a **positive** multiple of the vector of its image.

**The paper, Section 2.1.** Same. The paper writes the vectors as `(x, 1)`, with the number 1 at the end.

**Conventions.**
- The polytope is a list, not a set. The polytope has full dimension in its space.
- For `d = 0` the only polytope is one point. The empty list is not a polytope.
- **Finiteness is not in the definition of a polytope.** Each theorem of `Challenge.lean` adds it, with `Fintype V`, `Finite V` or `Finite I`.
- The empty face and the whole polytope are faces. So a facet is a face with exactly the two properties "not the whole polytope" and "maximal with this property". For a `d`-polytope with `d ≥ 1` these are the faces of
  dimension `d - 1`.

**Marks: SAME WITH A CONVENTION** (polytope), **SAME** (the others).

**Test.** The four corners of a square in `ℝ^2` are a polytope with 10 faces: the empty face, four corners, four sides and the square. The four sides are the facets. The diagonal is not a face. A square and any convex
quadrilateral with the corners in cyclic order are projectively equivalent with these names. A regular pentagon and a pentagon with other cross ratios are not.

## 4. The two shape spaces (definitions 5 and 6)

```lean
abbrev Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

abbrev ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

abbrev ShapeSpace₀ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ

abbrev cls {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w

abbrev cls₀ {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace₀ v := Quot.mk _ w
```

**In words.** A realization of `v` is a polytope in the same `ℝ^d` with the same names such that the same sets of names are faces. The set of the realizations is a subset of the space of all lists of points and has its
topology. For the shape space with names, two realizations are identified if a projective map takes one to the other and keeps each name. For the shape space without names, they are identified if a projective map takes one to
the other after some bijection of the names.

**The paper, Section 2.1.** Same sets and the same topology.

**The word "quotient".** `Quot` uses the equivalence relation that is generated by the given relation. Both relations here are equivalence relations already (`names_equivalence` and `no_names_equivalence` in
`Solution.lean`). So two realizations have the same class exactly if the relation holds.

**Special values.** The definitions make sense if `v` is not a polytope. The space can then be empty. Each theorem has `IsPolytope v`, as a hypothesis or as a claim, except Corollary 1.2. There the
hypothesis `IsEquivariant` gives a realization for each point of `S`.

**Marks: SAME.**

**Test.** For a triangle and for a square both spaces are one point. For a pentagon the shape space with names has dimension 2, because the lists of five points have 10 coordinates and the projective maps of the plane have 8 parameters.

## 5. Automorphisms and changed names (definition 7)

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

**In words.** `Aut v` is the group of all permutations of the names that take faces to faces in both directions. The product is the composition of maps. `IsRenamed σ w w'` says that `w'` is the list `w` with the
names changed: the vertex `σ(a)` of `w'` is the vertex `a` of `w`.

**The paper, Section 2.1.** `(α w)_{α(a)} = w_a`. This is the same formula. The paper uses the action of `Aut(P)` on the classes. `Challenge.lean` says for all realizations `w` and `w'`: if `w'` is `s(g) w`, then
`Θ` of the class of `w'` is `g` times `Θ` of the class of `w`. For each `σ` in `Aut v` and each `w` there is exactly one such `w'` (`exists_renamed` in `Solution.lean`), so the clause is never empty. It is the printed formula
`Θ(s(g) c) = g Θ(c)` (`equivariant_iff` in `Solution.lean`).

**Marks: SAME.**

**Test.** For a square `Aut v` has 8 elements. The permutation that exchanges two neighbours and keeps the other two corners is not in it.

## 6. Marked faces (definition 8)

```lean
def IsMarkedFace {I V : Type} {r d : ℕ} (F : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, F i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))
```

**In words.** `F` is a polytope in `ℝ^r` with the names `I`, and `e` gives to each name of `F` a name of `w`. Different names of `F` have different images. The images are the set of all vertices of one face of `w`. An injective linear map
takes the vector of each vertex `F i` to a positive multiple of the vector of the vertex `w (e i)`.

**The paper, before Theorem D.** "A list of vertices, one for each vertex of `F`, that is the list of all vertices of a face of `w` and is projectively equivalent to `F`, vertex by vertex." Same. The face lies in a space
of a larger dimension, so the linear map is injective and not bijective.

**Special value.** The definition does not say that `F` is a polytope. In the theorems `F` is a realization of a polytope.

**Mark: SAME.**

**Test.** Let `w` be a cube, and let `e` list the four corners of the bottom in cyclic order. Then `e` is a marked face with the shape of each convex quadrilateral with its corners in cyclic order. It is not a marked face with the shape of a triangle, and
a list of three corners of the bottom is not a marked face.

## 7. Basic sets, regular functions, basic maps, semialgebraic sets (definitions 9 and 10)

```lean
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

def IsRegular {ν : Type} {S : Set (ν → ℝ)} (f : S → ℝ) : Prop :=
  ∃ p q : MvPolynomial ν ℚ, ∀ y : S, aeval (y : ν → ℝ) q ≠ 0 ∧ f y = aeval (y : ν → ℝ) p / aeval (y : ν → ℝ) q

def IsBasicMap {ν μ : Type} {S : Set (ν → ℝ)} (f : S → μ → ℝ) : Prop :=
  Continuous f ∧ ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ),
    Continuous e ∧ IsBasic (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ))

def ActsByBasicMaps (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] : Prop :=
  ∀ g : G, IsBasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)

def IsSemialgebraic {ν : Type} (S : Set (ν → ℝ)) : Prop := ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ B ∈ F, IsBasic B) ∧ S = ⋃₀ F
```

**In words.** A basic set is the set of the real solutions of finitely many equations `f = 0` and finitely many strict inequalities `f > 0`, for polynomials with rational coefficients. A function on `S` is regular if **one** quotient `p/q` of such polynomials
gives it at all points of `S`, and `q` is not `0` on `S`. A map on `S` is basic if it is continuous and there is a continuous map `e` such that the set of all `(y, e(y), f(y))` is a basic set. A semialgebraic set over `ℚ` is a finite union of basic sets.

**The paper, Section 2.2.** Same. `Sum.elim y (Sum.elim (e y) (f y))` is the list `(y, e(y), f(y))`.

**Conventions.**
- A set of coordinates is a type `ν`, and the theorems say that it is finite. The paper has `ℝ^n`.
- The list `e` can be empty. So a continuous map whose graph is a basic set is basic.
- `ActsByBasicMaps` speaks about each element of the group. The words "acts on `S`" are the Lean notion `MulAction`.
- In Theorem A (iii) the set `T` is "open in its closure": `T` is the intersection of its closure with an open set.

**Marks: SAME.**

**Test.** The interval `(0,1)` in `ℝ` is a basic set. The interval `[0,1]` is not: an equation that holds on it is trivial, and the rest gives an open set. It is semialgebraic: it is the union of `{0}`, `{1}` and `(0,1)`. On the set `y > 0` the function `1/y` is regular.
The function `√y` is not regular there, but it is a basic map, because its graph is the set of the `(y, z)` with `z^2 = y`, `y > 0` and `z > 0`.

## 8. The space of orbits (definition 11)

```lean
abbrev OrbitSpace (G : Type) [Group G] (S : Type) [MulAction G S] : Type := Quot fun y y' : S => ∃ g : G, g • y = y'
```

**In words.** Two points of `S` are identified if an element of the group takes one to the other. The topology is the quotient topology.

**Mark: SAME.** The relation is an equivalence relation, because `G` is a group.

**Test.** For the group with two elements that acts on `ℝ` by the sign the space is homeomorphic to `[0,∞)`.

## 9. Isometries and reflections (definition 12)

```lean
abbrev O (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)

noncomputable abbrev point {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x

def IsReflection {d : ℕ} (r : O d) : Prop := ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧ r = (Submodule.span ℝ {a})ᗮ.reflection

def IsAffineReflection {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Prop :=
  T ≠ AffineMap.id ℝ _ ∧ (∀ x, T (T x) = x) ∧ ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ x, b + ∑ k, a k * x k = 0 → T x = x
```

**In words.** `O d` is the group of the linear isometries of the Euclidean space `ℝ^d`. A finite subgroup of `O(d)` is a finite group `G` with an injective homomorphism `ρ : G →* O d`. A reflection is the orthogonal reflection in the hyperplane of all vectors
that are orthogonal to some vector `a ≠ 0`. An affine reflection is an affine map `T`, not the identity, with `T(T(x)) = x`, that fixes each point of a hyperplane.

**The paper.** Section 2.3 ("the orthogonal reflection in a hyperplane of `ℝ^d` through `0`") and Section 1.1 ("an affine map `T ≠ 1` of `ℝ^d` with `T² = 1` that fixes each point of a hyperplane"). Same.

**Conventions.** Mathlib has two types for `ℝ^d`: lists of numbers, and the Euclidean space with its norm. `point` takes a list to the same point of the Euclidean space.

**Special value.** For `d = 0` there is no vector `a ≠ 0`. So there is no reflection and no affine reflection. This is why Theorem E needs no hypothesis `d ≥ 1`.

**Marks: SAME.**

**Test.** In `ℝ^4` the diagonal matrix with the entries `-1, 1, 1, 1` is a reflection. The matrix with the entries `-1, -1, 1, 1` is not. In `ℝ^2` the map `(x, t) ↦ (x + t, -t)` is an affine reflection that is not orthogonal: it fixes the line `t = 0`.

## 10. Complexes and stars (definitions 13 and 15)

```lean
def IsComplex {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K

def space {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}

abbrev Star (m : ℕ) : Type := Quot fun p q : Fin m × Set.Ico (0 : ℝ) 1 => p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)
```

**In words.** A complex is a set of non-empty finite subsets of `ι` that contains with a set all its non-empty subsets. Its space is the set of the points `x` with `x_i ≥ 0` and with the sum `1` such that the set of the `i` with `x_i ≠ 0` is a member of the complex. The star `T_m`
is made from the pairs `(i, t)` with `i = 1, .., m` and `0 ≤ t < 1`, and all pairs with `t = 0` are identified.

**The paper, Sections 6.1 and 7.** Same. "Dimension at most `n`" is written as "each member has at most `n + 1` elements".

**Special values.** The empty complex is allowed, and its space is empty. So Theorem A (ii) with `L` empty covers all non-empty `|K|`. In Theorem A (iv) the space `X` is not empty. For `m = 0` the star is empty; the theorems have `m ≥ 1`.

**Marks: SAME.**

**Test.** For `ι = {1, 2}` the complex `{1}, {2}, {1,2}` has a closed interval as its space. Without the subcomplex `{1}, {2}` an open interval is left. The star `T_1` is `[0,1)`, and `T_2` is an open interval.

## 11. Semialgebraic sets over `ℝ` and Theorem 6.1 (definition 14)

```lean
def IsRealSemialgebraic {ν : Type} (B : Set (ν → ℝ)) : Prop :=
  ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ A ∈ F, ∃ E P : Finset (MvPolynomial ν ℝ), A = {x | (∀ f ∈ E, eval x f = 0) ∧ ∀ f ∈ P, 0 < eval x f}) ∧ B = ⋃₀ F
```

In `Triangulation.lean`:

```lean
def Theorem_6_1 : Prop :=
  ∀ (m : ℕ) (B : Set (Fin m → ℝ)), Bornology.IsBounded B → IsRealSemialgebraic B →
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : space K ≃ₜ closure B), IsComplex K ∧
      ∀ F ∈ K, (∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∈ B) ∨ ∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∉ B
```

**In words.** A set is semialgebraic over `ℝ` if it is a finite union of sets that are given by finitely many equations and strict inequalities with real coefficients. Theorem 6.1: for each bounded semialgebraic set `B` in `ℝ^m` there are a finite
complex `K` and a homeomorphism from its space onto the closure of `B` such that each open simplex goes into `B` or into the complement of `B`. The open simplex of `F` is the set of the points whose support is `F`.

**Use.** The theorems of `Challenge.lean` do not use this definition. Theorem 6.1 and Example 6.2 use it. Theorem 6.1 is proved in `Triangulation.lean`, and the proof of Theorem A (iv) uses it.

**Compared with Theorem 6.1 of the paper.** Same. The complex is an abstract complex on a finite set, as in Section 10 of this file, and the printed sentence does not say in which space the complex lies. The theorem of Łojasiewicz (1964, Theorem 3) says more; the entry
of Theorem 6.1 in `CORRESPONDENCE.md` names the differences.

**Mark: SAME.**

**Test.** For `B = (0,1)` in `ℝ` take the complex `{1}, {2}, {1,2}` and the homeomorphism `x ↦ x_2` from its space to `[0,1]`. The two vertices go into the complement of `B`, and the open segment goes into `B`.

## 12. The statement of Theorem D (definition 16)

```lean
structure IsEquivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) : Prop where
  continuous : Continuous W
  inClass : ∀ y, cls (W y) = Θ.symm y
  equivariant : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
  isometry : ∀ g y a, ρ g (point ((W y).1 a)) = point ((W (g • y)).1 ((s g : Equiv.Perm V) a))

def StatementD (d : ℕ) (condition : Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (condition → ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    ∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)
```

**In words.** `StatementD d condition` is Theorem D in the dimension `d`. The hypothesis (1.1) stands in it as `condition → ..`. For `condition = True` it is the printed hypothesis: no element of `G` that is a reflection fixes a point of `S`. For
`condition = False` it says nothing. So `Condition_needed` says that the same theorem without the hypothesis (1.1) is false in each dimension `d ≥ 4`.

**Conventions.**
- The polytope `Φ_j` has the names `I j` and the dimension `r j`. The printed equation `Φ_{hj} = Φ_j` is three equations: for the set of names (`eI`), for the dimension (`er`) and for the coordinates. `cast` and `Fin.cast` do not change a name or a number. They only say that a name of `Φ_{hj}` is read as a name
  of `Φ_j`.
- The list `e_j` is a map from the names of `Φ_j` to the names of the polytope. "Pairwise disjoint" is said for the sets of the values.
- The set `J` can be empty.
- In `IsEquivariant` the class of `W y` is `Θ⁻¹(y)`, and the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g)(a)` of `W (g y)`.

**What it does not say.** `Condition_needed` gives for each `d ≥ 4` one group and one set `S` for which the claim is false. It does not say that the condition is needed for each group.

**Marks: SAME.**

**Test.** For the group with one element the condition (1.1) holds, because the identity is not a reflection. Then the theorem gives polytopes with no automorphism except the identity.

## 13. Numbers of classes

`Nat.card X` is the number of the elements of a finite set, and it is `0` for an infinite set. In Corollary 1.1 the finiteness is a separate claim, or a hypothesis. In Corollary 1.3 the number `k` is at least 1, so `Nat.card (ShapeSpace v) = k` says also that the space is finite.

## 14. Sources and limits

The definitions were compared with the text of the paper. "Textbook" means the standard definition from general knowledge. No book page was opened. Theorem 3 of the paper of Łojasiewicz (p. 464) was read in a scan.

**Not covered.** Whether the theorems are proved: that is the work of `check.sh`. The structures of Sections 3 and 4 of the paper (carriers, cuts, hosts): they are not in `Challenge.lean`, and `CORRESPONDENCE.md` describes them.
