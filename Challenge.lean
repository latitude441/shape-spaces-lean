/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Projective realization spaces of unlabeled polytopes and equivariant universality: the main statements

Paper: W. J. Cahill, *Projective realization spaces of unlabeled polytopes and equivariant universality*. This file states its main theorems with Mathlib as the only
import; `Solution.lean` proves them.

**The question.** The projective realization space of a polytope `P` consists of all polytopes with the face lattice of `P`, modulo projective maps. By the universality
theorems of Mnëv and of Richter-Gebert these spaces can be as complicated as solution sets of polynomial equations and inequalities, already in dimension `4`. In that
work the vertices are labeled, and a projective map has to respect the labels. What changes if the labels are forgotten, and which symmetries can a polytope and its
realization space have at the same time?

**The answers stated here.** Without labels one gets, up to homeomorphism, exactly the non-empty differences `|K| - |L|` of a finite simplicial complex and a subcomplex
(Theorem A). A closed interval and the stars with an odd number of legs occur only without labels (Theorem B). Every action of a finite group on a basic set by basic maps
is the action of the automorphism group of a polytope on its realization space (Theorem C), and under one condition on reflections the group also acts by isometries on
chosen realizations (Theorem D). Every finite group and every real number field occur together, as automorphism group and least coordinate field of a projectively unique
polytope (Corollary 4.5 of a longer edition of the paper, which is not public). A reflection symmetry restricts the realization space (Theorem E), and in dimension `4` it forces at most nine vertices if the component is
compact (Theorem 8.9).

**Conventions.** A `d`-polytope is given by the family `v : V → Fin d → ℝ` of its vertices. The elements of `V` are the names (labels) of the vertices, and a face is
given by its set of names. A finite subgroup of `O(d)` is a finite group `G` with an injective homomorphism into the linear isometries of `ℝ^d`. "With names" and "without
names" stand for "labeled" and "unlabeled". Each theorem has the number of the paper, except Corollary 4.5: the paper does not have this statement, and the number is that of the longer edition.
-/

namespace NamelessShapes.Challenge

open MvPolynomial

/-! ## Polytopes, faces, projective maps -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`. The empty face
and the whole polytope are faces. -/
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- A facet: a maximal proper face. -/
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- The bijection `σ` of the names is an isomorphism of the face lattices: it takes faces to faces in both directions. -/
def IsCombIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`. -/
def IsProjIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-! ## The shape spaces with and without names -/

/-- `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points. -/
abbrev Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

/-- `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that take each vertex to the vertex with the same name, with the quotient topology.
The relation is an equivalence relation, so `Quot` is the quotient by it. -/
abbrev ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

/-- `𝓜₀(P)`, the shape space without names: the realizations modulo the projective maps that take vertices to vertices in any order, with the quotient topology. This
relation too is an equivalence relation. -/
abbrev ShapeSpace₀ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ

/-- The class with names of a realization. -/
abbrev cls {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace v := Quot.mk _ w

/-- The class without names of a realization. -/
abbrev cls₀ {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) : ShapeSpace₀ v := Quot.mk _ w

/-- `Aut(P)`: the automorphisms of the face lattice, as permutations of the names. -/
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

/-- `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`. For `σ` in `Aut(P)` and each `w` there is exactly one such `w'`, because a renaming
by an automorphism keeps the faces. -/
def IsRenamed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Equiv.Perm V) (w w' : Realization v) : Prop := ∀ a, w'.1 (σ a) = w.1 a

/-- `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map of the
vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`. -/
def IsMarkedFace {I V : Type} {r d : ℕ} (F : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) : Prop :=
  Function.Injective e ∧ IsFace w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧
      ∀ i, 0 < c i ∧ φ (1, F i) = c i • ((1, w (e i)) : ℝ × (Fin d → ℝ))

/-! ## Basic sets, regular functions, basic maps, semialgebraic sets -/

/-- A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients. -/
def IsBasic {ν : Type} (S : Set (ν → ℝ)) : Prop :=
  ∃ E P : Finset (MvPolynomial ν ℚ), S = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}

/-- A regular function on `S`: one quotient of two polynomials with rational coefficients whose denominator has no zero on `S`. -/
def IsRegular {ν : Type} {S : Set (ν → ℝ)} (f : S → ℝ) : Prop :=
  ∃ p q : MvPolynomial ν ℚ, ∀ y : S, aeval (y : ν → ℝ) q ≠ 0 ∧ f y = aeval (y : ν → ℝ) p / aeval (y : ν → ℝ) q

/-- A basic map on `S`: it is continuous, and for some continuous map `e` the set of the points `(y, e y, f y)` is a basic set. -/
def IsBasicMap {ν μ : Type} {S : Set (ν → ℝ)} (f : S → μ → ℝ) : Prop :=
  Continuous f ∧ ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ),
    Continuous e ∧ IsBasic (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e y) (f y)) : ν ⊕ (κ ⊕ μ) → ℝ))

/-- `G` acts on `S` by basic maps. -/
def ActsByBasicMaps (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] : Prop :=
  ∀ g : G, IsBasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)

/-- Semialgebraic over `ℚ`: a finite union of basic sets. -/
def IsSemialgebraic {ν : Type} (S : Set (ν → ℝ)) : Prop := ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ B ∈ F, IsBasic B) ∧ S = ⋃₀ F

/-- `S/G`, the space of the orbits of the action of `G` on `S`, with the quotient topology. -/
abbrev OrbitSpace (G : Type) [Group G] (S : Type) [MulAction G S] : Type := Quot fun y y' : S => ∃ g : G, g • y = y'

/-! ## Isometries and reflections -/

/-- The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`. -/
abbrev O (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)

/-- The list `x` of coordinates as a point of the Euclidean space. -/
noncomputable abbrev point {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x

/-- The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`. -/
def IsReflection {d : ℕ} (r : O d) : Prop := ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧ r = (Submodule.span ℝ {a})ᗮ.reflection

/-- An affine reflection: an affine map `T ≠ 1` with `T T = 1` that fixes each point of the hyperplane `b + ∑ a_k x_k = 0`, `a ≠ 0`. -/
def IsAffineReflection {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Prop :=
  T ≠ AffineMap.id ℝ _ ∧ (∀ x, T (T x) = x) ∧ ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ x, b + ∑ k, a k * x k = 0 → T x = x

/-! ## Complexes and stars -/

/-- A complex on the set `ι`: a set of non-empty subsets of `ι` that contains all non-empty subsets of its members. It can be empty. -/
def IsComplex {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K

/-- `|K|`: the points `x` with `x_i ≥ 0` and `∑ x_i = 1` whose support is a member of `K`. -/
def space {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}

/-- `T_m`, the star with `m` legs: `m` copies of `[0,1)` with their points `0` identified, with the quotient topology. -/
abbrev Star (m : ℕ) : Type := Quot fun p q : Fin m × Set.Ico (0 : ℝ) 1 => p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)

/-! ## Notions for Theorem D, Corollary 1.2, Corollary 4.5 and Theorem 8.9 -/

/-- The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g
Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`. -/
structure IsEquivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) : Prop where
  /-- `W y` is continuous in `y` -/
  continuous : Continuous W
  /-- `W y` is in the class `Θ⁻¹(y)` -/
  inClass : ∀ y, cls (W y) = Θ.symm y
  /-- (i): `Θ(s(g) c) = g Θ(c)`, written for realizations -/
  equivariant : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
  /-- (ii): the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)` -/
  isometry : ∀ g y a, ρ g (point ((W y).1 a)) = point ((W (g • y)).1 ((s g : Equiv.Perm V) a))

/-- Property (iv) of Theorem D: in every realization of `P` a projective map that fixes each vertex is the identity. A projective map is given by a linear bijection `g` of `ℝ × ℝ^d`; it fixes the vertex `w_a` if `g (1, w_a)` is a multiple of `(1, w_a)`, and it is the identity if `g` is a multiple of the identity. -/
def VertexFixingIsIdentity {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    (∀ a, g (1, w.1 a) = k a • ((1, w.1 a) : ℝ × (Fin d → ℝ))) → ∃ c : ℝ, ∀ z, g z = c • z

/-- The statement of Theorem D below with the following changes: the dimension `d` is fixed, the coordinates of the `F_j(y)` are regular functions, the property (iv) is left out, and the hypothesis (1.1), that no element of `G` that is a reflection fixes a point of `S`, is made only if `condition` is true. It is used only in `condition_is_needed`, for `condition = False`, that is, without (1.1). `ρ` is the embedding of `G` in `O(d)`, `φ j` the polytope `Φ_j` with the names `I j` and the dimension `r j`, and `F j y` its realizations. The equations `Φ_{hj} = Φ_j` and `F_{hj}(hy) = F_j(y)` are written for the names (`eI`), the dimensions (`er`) and the coordinates; the casts move a name of `Φ_{hj}` to the same name of `Φ_j`. -/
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

/-- `K` is the least field of realization of `P`: for each subfield `L` of `ℝ` there is a realization with all coordinates in `L` if and only if `K ⊆ L`. -/
def HasLeastField {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : Subfield ℝ) : Prop :=
  ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L

end NamelessShapes.Challenge

namespace AuditExtra.Challenge

open NamelessShapes.Challenge

/-- `P` is projectively unique: its shape space with names is one point. -/
def IsProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∃ c : ShapeSpace v, ∀ c' : ShapeSpace v, c' = c

/-- The product of the polygons `p` and `q` of the plane, as a list of points of `ℝ^4`: the vertex with the name `(i, j)` is `(p_i, q_j)`. -/
def planeProduct {I J : Type} (p : I → Fin 2 → ℝ) (q : J → Fin 2 → ℝ) : I × J → Fin 4 → ℝ :=
  fun x => ![p x.1 0, p x.1 1, q x.2 0, q x.2 1]

/-- `P` has a mirror in a compact component: there are a realization `w` of `P` and an affine reflection that takes the set of the vertices of `w` onto itself, and the connected component of the class of `w` in the shape space with names is compact. -/
def HasMirrorInCompactComponent {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∃ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)),
    IsAffineReflection T ∧ T '' Set.range w.1 = Set.range w.1 ∧ IsCompact (connectedComponent (cls w))

end AuditExtra.Challenge

/-! ## The theorems -/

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
  sorry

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
  sorry

/-- **Corollary 1.1 (finite shape spaces).** Let `1 ≤ l ≤ k` and `d ≥ 4`. For each `N` there is a `d`-polytope with more than `N` vertices whose realizations form exactly `k` projective classes with names and exactly `l` classes without names. Conversely, if a polytope of any dimension has a finite number `k` of classes with names and `l` classes without names, then `1 ≤ l ≤ k`. -/
theorem corollary_1_1 :
  (∀ d : ℕ, 4 ≤ d → ∀ N k l : ℕ, 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (ShapeSpace v) = k ∧ Finite (ShapeSpace v) ∧ Nat.card (ShapeSpace₀ v) = l ∧ Finite (ShapeSpace₀ v)) ∧
  (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ,
    Finite (ShapeSpace v) → Nat.card (ShapeSpace v) = k → Nat.card (ShapeSpace₀ v) = l → 1 ≤ l ∧ l ≤ k) :=
  sorry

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
  sorry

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
  sorry

/-- **The condition (1.1) of Theorem D cannot be dropped**, in any dimension `d ≥ 4`: without it, even the weaker form of Theorem D for regular coordinates and without the property (iv) is false. (The paper states this after Theorem E.) -/
theorem condition_is_needed :
  ∀ d : ℕ, 4 ≤ d → ¬ StatementD d False :=
  sorry

/-- **Corollary 1.2 (the symmetries of the realizations `W(y)`).** Let `P` and `W(y)` be as in Theorem D; of its conclusion only the continuity and the class of `W(y)` and the properties (i), (ii) and (iv) are used. A projective map that is defined on the convex hull of `W(y)` takes the set of the vertices of `W(y)` onto itself if and only if it is an element `h` of `G` with `h y = y`. The projective map is given by a linear bijection `g` of `ℝ × ℝ^d`; it takes `x` to `g(1,x)_2 / g(1,x)_1`, and it is the element `h` if `g` is a non-zero multiple of `(t, x) ↦ (t, h x)`. -/
theorem corollary_1_2 :
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W → VertexFixingIsIdentity v →
    ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), (∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) →
      ((fun x => (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range (W y).1 = Set.range (W y).1 ↔
        ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • ((t, (ρ h (point x)).ofLp) : ℝ × (Fin d → ℝ))) :=
  sorry

/-- **Corollary 1.3 (finitely many shapes and a prescribed group).** Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` and `k ≥ 1`, and suppose that `k` is even or that `G` contains no reflection. For each `N` there is a `d`-polytope with more than `N` vertices that has exactly `k` projective classes with names and an automorphism group isomorphic to `G`. -/
theorem corollary_1_3 :
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ → ∀ k : ℕ, 1 ≤ k →
    (Even k ∨ ∀ g, ¬ IsReflection (ρ g)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (ShapeSpace v) = k ∧ Nonempty (G ≃* Aut v) :=
  sorry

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
  sorry

/-- **Corollary 4.5 of the longer edition (every finite group with every real number field).** This statement is not in the paper; the longer edition is not public. Let `G` be a finite group, let `K` be a real number field, that is, a subfield of `ℝ` of finite degree over `ℚ`, and let `d ≥ max(4, |G| - 1)`. For each `N` there is a projectively unique `d`-polytope with more than `N` vertices whose automorphism group is isomorphic to `G` and whose least field of realization is `K`. (Projectively unique: the shape space with names has at most one point; it has one, because `v` is a realization.) -/
theorem corollary_4_5 :
  ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ), max 4 (Nat.card G - 1) ≤ d → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧ HasLeastField v K :=
  sorry

/-- **Theorem E (mirrors).** Let `P` be a polytope of any dimension `d` and `T` an affine reflection that takes the set of the vertices of a realization `w` of `P` onto itself. There is exactly one permutation `s` of the names with `T(w_a) = w_{s(a)}` for all `a`, and `s` is an automorphism. If the connected component of the class of `w` in the shape space with names is compact, then one of the following holds. (i) `P` has a facet `A` with `s(A) ≠ A` such that each vertex of `P` is in `A` or in `s(A)`. (ii) `P` has a vertex `a` with `s(a) ≠ a` such that each facet of `P` contains `a` or `s(a)`. -/
theorem theorem_E :
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), IsAffineReflection T →
    T '' Set.range w.1 = Set.range w.1 →
      ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsCompact (connectedComponent (cls w)) →
        (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z) :=
  sorry

/-- **Theorem 8.9 (mirrors in dimension four).** Let `P` be a `4`-polytope, and let an affine reflection take the set of the vertices of a realization `w` of `P` onto itself. If the connected component of the class of `w` in the shape space with names is compact, then `P` is projectively unique and has at most nine vertices. Nine is attained: the product of any two triangles is a `4`-polytope with nine vertices that satisfies the hypothesis. -/
theorem theorem_8_9 :
  (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ), IsPolytope v → HasMirrorInCompactComponent v → IsProjectivelyUnique v ∧ Nat.card V ≤ 9) ∧
  (∀ p q : Fin 3 → Fin 2 → ℝ, IsPolytope p → IsPolytope q →
    IsPolytope (planeProduct p q) ∧ Nat.card (Fin 3 × Fin 3) = 9 ∧ HasMirrorInCompactComponent (planeProduct p q)) :=
  sorry

end Palomar
