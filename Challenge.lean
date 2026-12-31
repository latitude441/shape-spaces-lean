/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file holds definitions only. It states Theorems A, B, C, D and E, Corollaries 1.1, 1.2, 1.3 and 1.4 and the sentence "condition (1.1) cannot be dropped" of the paper Projective realization spaces of unlabeled polytopes and equivariant universality, and it proves none of them. Each of them is a proposition with a name; the proofs are in another file. Three of these statements say less than the print: Theorem C (here for a subgroup of O(d-1), printed for a subgroup of O(d) without reflections), Theorem D (here with regular coordinates for the marked faces and without the property (iv), printed with basic maps and with (iv)) and Corollary 1.2 (here for affine maps, printed for projective maps). The printed forms are in `PrintedStatements.lean`, and `PrintedSolution.lean` proves them. The only argument in the file is the check that the automorphisms of a face lattice form a group.

Aut v. The identity takes each set Z of names to itself. If a and b take faces to faces in both directions, then Z is a face iff b(Z) is a face iff a(b(Z)) = (ab)(Z) is a face. If a does, then a^(-1)(Z) is a face iff a(a^(-1)(Z)) = Z is a face.

Polytopes. A family v of points of R^d is a polytope if the points span R^d affinely and are convexly independent; so v lists the vertices, each of them once, and the labels are the names. A set Z of names is a face if some affine function is >= 0 at all points and Z is the set of the names where it is 0; the empty face and the whole polytope are faces. A facet is a maximal proper face. A bijection of the names is an isomorphism if it takes faces to faces in both directions. It is induced by a projective map if a linear bijection of R x R^d takes each (1, v_i) to a positive multiple of (1, w_(s(i))).
Shape spaces. A realization of v is a polytope w in R^d with the same names and the same faces. The set of the realizations has the topology of a subset of the lists of points. The shape space with names is its quotient by "a projective map takes w to w' and keeps the names", and the shape space without names is its quotient by "a projective map takes w to w' after some bijection of the names". Both have the quotient topology. Both relations are equivalence relations; Solution.lean proves this.
Basic sets. A basic set is the set of the real solutions of finitely many polynomial equations f = 0 and strict inequalities h > 0 with rational coefficients. A function on a set S is regular if it is one quotient of two polynomials with rational coefficients whose denominator has no zero on S. A map on S is basic if it is continuous and, with further continuous coordinates, its graph is a basic set.
Groups. A finite subgroup of O(d) is an abstract finite group G with an injective homomorphism into the linear isometries of R^d. A reflection is the orthogonal reflection in the hyperplane of the vectors orthogonal to some vector that is not 0.
Complexes. A complex on a finite set I is a set of non-empty subsets of I that contains all non-empty subsets of its members. Its space is the set of the x in R^I with x_i >= 0 and sum x_i = 1 whose support is in the complex. The empty complex is allowed; its space is empty.

=== STATEMENTS
* Theorem_A : (i) For all natural numbers n, k, all finite sets E, H of polynomials in n variables with rational coefficients and all lists g_1, .., g_k of such polynomials: if the set X of the x in R^n with f(x) = 0 for f in E, g_j(x) >= 0 for all j and h(x) > 0 for h in H is not empty, then for each d >= max(4, k+1) and each N there is a d-polytope with a finite set of more than N names whose shape space without names is homeomorphic to X. (ii) For each n, each finite set I and all complexes K and L on I such that L is contained in K, each member of K has at most n+1 elements and the spaces |K| and |L| are different: for each d >= max(4, n+1) and each N there is a d-polytope with more than N vertices whose shape space without names is homeomorphic to |K| - |L|. (iii) For each d >= 0 and each d-polytope the shape space without names is locally compact, and it is homeomorphic to a bounded set T in some R^m that is a finite union of basic sets and is the intersection of its closure with an open set. (iv) For each non-empty topological space X: X is homeomorphic to the shape space without names of some polytope of some dimension d >= 0 if and only if X is homeomorphic to |K| - |L| for a finite set I and complexes K, L on I with L contained in K.
* Theorem_B : For each m >= 1: (i) if m is odd, then for each d and each d-polytope no open subset of the shape space with names is homeomorphic to the star T_m; for each d and each d-polytope the shape space with names is not homeomorphic to [0,1]; (ii) if m is even, then for each d >= 4 and each N there is a d-polytope with more than N vertices whose shape space with names is homeomorphic to T_m; (iii) for each d >= 4 and each N there are d-polytopes with more than N vertices whose shape spaces without names are homeomorphic to T_m and to [0,1]. Here T_m is the quotient of m copies of [0,1) by the identification of their points 0.
* Corollary_1_1 : For each d >= 4 and all N, k, l with 1 <= l <= k there is a d-polytope with more than N vertices that has exactly k classes with names and exactly l classes without names. For each d and each d-polytope with a finite number k of classes with names, the number l of the classes without names satisfies 1 <= l <= k.
* Corollary_1_2 (less than the print, see above): Let G be a group, G -> O(d) a homomorphism, S a topological space with an action of G, v a finite list of points in R^d, s an isomorphism from G to the group of the automorphisms of v, Theta a homeomorphism from the shape space with names of v to S, and W(y), y in S, realizations of v with the properties (i) and (ii) of Theorem D, continuous in y and in the class of y. Then for each y in S an affine map T of R^d takes the set of the vertices of W(y) onto itself if and only if there is a g in G with gy = y such that T is the isometry of g.
* Corollary_1_3 : For each d >= 4, each finite subgroup G of O(d), each k >= 1 such that k is even or G contains no reflection, and each N there is a d-polytope with more than N vertices that has exactly k classes with names and a group of automorphisms isomorphic to G.
* Corollary_1_4 : Let d >= 4, let r be a linear isometry of R^d with r r = 1 and r not 1, let A and B be realizations with rational coordinates of a k-polytope, k < d, with a finite set of names. For each N there are a d-polytope with more than N vertices, a permutation s of the names, not 1, such that the automorphisms are exactly 1 and s, two different classes c1 and c2 that are all classes with names, and lists e1 and e2 = s(e1) of names without a common member such that: in each realization in c1 the lists e1 and e2 are marked faces with the shapes A and B, in each realization in c2 they are marked faces with the shapes B and A; and there are realizations w in c1 and w' in c2 with r(w_a) = w'_(s(a)) for all names a.
* Theorem_C (less than the print, see above): (a) Let d >= 4 and let G be a finite group with an injective homomorphism into O(d-1), acting by basic maps on a non-empty basic set S. For each N there are a d-polytope with more than N vertices, an isomorphism s from G to the group of its automorphisms, a homeomorphism Theta from the shape space with names to S and a homeomorphism Theta_0 from the shape space without names to S/G such that Theta(class of w') = g Theta(class of w) for all g in G and all realizations w, w' with w'_(s(g)a) = w_a for all names a, and such that Theta_0 takes the class without names of w to the orbit of Theta(class of w). (b) Each finite group with fewer than d elements has an injective homomorphism into O(d-1).
* Theorem_D (less than the print, see above): For each d >= 4 the statement StatementD holds with the condition (1.1): let G be a finite subgroup of O(d) that acts by basic maps on a non-empty basic set S such that no element of G that is a reflection fixes a point of S; let G act on a finite set J such that only 1 fixes an element of J; for j in J let F_j(y), y in S, be realizations, with coordinates regular on S, of an r_j-polytope Phi_j with r_j < d and a finite set of names, such that Phi_(hj) = Phi_j and F_(hj)(hy) = F_j(y). For each N there are a d-polytope with more than N vertices, an isomorphism s from G to the group of its automorphisms, a homeomorphism Theta from its shape space with names to S, realizations W(y) and lists e_j of names such that: W is continuous, the class of W(y) is the inverse image of y under Theta, (i) Theta(class of w') = g Theta(class of w) if w'_(s(g)a) = w_a for all a, (ii) g takes W(y)_a to W(gy)_(s(g)a), the lists e_j have no common members for different j, (iii) e_(hj) = s(h) e_j name by name, and in every realization w the list e_j is a marked face with the shape F_j(Theta(class of w)).
* Condition_needed : For no d >= 4 does StatementD hold without the condition (1.1) on the reflections.
* Theorem_E : Let v be a d-polytope with a finite set of names, w a realization of v and T an affine reflection of R^d that takes the set of the vertices of w onto itself. There is exactly one permutation s of the names with T(w_a) = w_(s(a)) for all a; it is an automorphism; and if the connected component of the class of w in the shape space with names is compact, then there is a facet A such that s(A) is a facet, s(A) is not A and each name is in A or in s(A), or there is a name a with s(a) not a such that each facet contains a or s(a). An affine reflection is an affine map T, not the identity, with T T = 1 that fixes each point of a hyperplane.
-/

/-!
# The main theorems, stated from Mathlib definitions only

A reader has to trust this file and, for the full printed forms of Theorems C and D and of Corollary 1.2 and for Theorem 4.3 with its corollaries, the file `PrintedStatements.lean`, which uses the definitions of this file. This file imports Mathlib and nothing else, and every further notion is defined here. Its only
proof shows that the automorphisms of a face lattice form a group. Each theorem is a definition of type `Prop`. `Solution.lean` proves each of them.

A `d`-polytope is given by the family `v : V → Fin d → ℝ` of its vertices. The elements of `V` are the names of the vertices. The faces are given by their
sets of names.
-/

namespace NamelessShapes.Challenge

open MvPolynomial

/-! ## Polytopes, faces, projective maps -/

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it
is `0`. The empty face and the whole polytope are faces. -/
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- A facet: a maximal proper face. -/
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- The bijection `σ` of the names is an isomorphism of the face lattices. -/
def IsCombIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)

/-- `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`. -/
def IsProjIso {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-! ## The shape spaces with and without names -/

/-- `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points. -/
abbrev Realization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := {w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V)}

/-- `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology. -/
abbrev ShapeSpace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)

/-- `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology. -/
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

/-- `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`. For `σ` in `Aut(P)` and `w` there is exactly one such `w'`
(`exists_renamed` in `Solution.lean`). -/
def IsRenamed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Equiv.Perm V) (w w' : Realization v) : Prop := ∀ a, w'.1 (σ a) = w.1 a

/-- `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map
of the vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`. -/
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

/-- `S/G`, the space of the orbits, with the quotient topology. -/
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

/-! ## Complexes, semialgebraic sets over `ℝ`, stars -/

/-- A complex on the set `ι`: a set of non-empty subsets of `ι` that contains all non-empty subsets of its members. It can be empty. -/
def IsComplex {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K

/-- `|K|`: the points `x` with `x_i ≥ 0` and `∑ x_i = 1` whose support is a member of `K`. -/
def space {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}

/-- Semialgebraic over `ℝ`: a finite union of sets that are given by finitely many equations and strict inequalities with real coefficients. Theorem 6.1 (`Triangulation.lean`) and Example 6.2
(`ExampleNotLocallyCompact.lean`) use this definition; the theorems of this file do not. -/
def IsRealSemialgebraic {ν : Type} (B : Set (ν → ℝ)) : Prop :=
  ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ A ∈ F, ∃ E P : Finset (MvPolynomial ν ℝ), A = {x | (∀ f ∈ E, eval x f = 0) ∧ ∀ f ∈ P, 0 < eval x f}) ∧ B = ⋃₀ F

/-- `T_m`, the star with `m` legs: `m` copies of `[0,1)` with their points `0` identified, with the quotient topology. -/
abbrev Star (m : ℕ) : Type := Quot fun p q : Fin m × Set.Ico (0 : ℝ) 1 => p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0)

/-! ## The theorems -/

/-- **Theorem A.** (i) Let `X ⊆ ℝ^n` be a non-empty set that is given by finitely many equations `f = 0`, finitely many inequalities `h > 0` and `k` inequalities
`g_j ≥ 0`, for polynomials with rational coefficients. For each `d ≥ max(4, k + 1)` and each `N` there is a `d`-polytope with more than `N` vertices whose shape
space without names is homeomorphic to `X`.
(ii) Let `K` be a complex of dimension at most `n` and `L` a subcomplex with `|K| ≠ |L|`. For each `d ≥ max(4, n + 1)` and each `N` there is a `d`-polytope with more than
`N` vertices whose shape space without names is homeomorphic to `|K| - |L|`.
(iii) For each polytope the shape space without names is locally compact, and it is homeomorphic to a bounded semialgebraic set over `ℚ` that is open in its closure.
(iv) A non-empty topological space is homeomorphic to the shape space without names of some polytope if and only if it is homeomorphic to
`|K| - |L|` for a complex `K` and a subcomplex `L`. -/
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

/-- **Theorem B.** Let `m ≥ 1`. (i) If `m` is odd, then no polytope of any dimension has an open subset of its shape space with names that is homeomorphic to `T_m`. The shape
space with names of a polytope is never homeomorphic to `[0,1]`. (ii) If `m` is even, then for each `d ≥ 4` and each `N` there is a `d`-polytope with more than `N` vertices whose
shape space with names is homeomorphic to `T_m`. (iii) For each `d ≥ 4` and each `N` there are `d`-polytopes with more than `N` vertices whose shape spaces without names are
homeomorphic to `T_m` and to `[0,1]`. -/
def Theorem_B : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (ShapeSpace v), IsOpen U → IsEmpty (U ≃ₜ Star m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Set.Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
      N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ Star m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ,
      (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Star m)) ∧
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Set.Icc (0 : ℝ) 1))

/-- **Corollary 1.1.** Let `1 ≤ l ≤ k` and `d ≥ 4`. For each `N` there is a `d`-polytope with more than `N` vertices whose realizations form exactly `k` projective classes with
names and exactly `l` classes without names. No other pairs of finite numbers occur, in any dimension. -/
def Corollary_1_1 : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ N k l : ℕ, 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (ShapeSpace v) = k ∧ Finite (ShapeSpace v) ∧ Nat.card (ShapeSpace₀ v) = l ∧ Finite (ShapeSpace₀ v)) ∧
  (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ,
    Finite (ShapeSpace v) → Nat.card (ShapeSpace v) = k → Nat.card (ShapeSpace₀ v) = l → 1 ≤ l ∧ l ≤ k)

/-- **Theorem C.** Let `G` be a finite group that acts on a non-empty basic set `S` by basic maps, let `d ≥ 4`, and suppose that `G` is isomorphic to a subgroup of `O(d-1)`.
For each `N` there are a `d`-polytope with more than `N` vertices, an isomorphism `s` from `G` to its group of automorphisms and a homeomorphism `Θ` from its shape space with names to
`S` with `Θ(s(g) c) = g Θ(c)`, and `Θ` induces a homeomorphism `Θ₀` from the shape space without names to `S/G`. The last clause says that each finite group with `|G| < d` is isomorphic
to a subgroup of `O(d-1)`. The paper prints the theorem for each subgroup of `O(d)` without reflections. The printed form is `Theorem_C_printed` in `PrintedStatements.lean`, and `PrintedSolution.lean` proves it. -/
def Theorem_C : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G], (∃ ρ : G →* O (d - 1), Function.Injective ρ) →
    ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
        N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
        ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
  (∀ (d : ℕ) (G : Type) [Group G] [Finite G], Nat.card G < d → ∃ ρ : G →* O (d - 1), Function.Injective ρ)

/-- The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g Θ(c)`;
(ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`. -/
structure IsEquivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) : Prop where
  continuous : Continuous W
  inClass : ∀ y, cls (W y) = Θ.symm y
  equivariant : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
  isometry : ∀ g y a, ρ g (point ((W y).1 a)) = point ((W (g • y)).1 ((s g : Equiv.Perm V) a))

/-- The statement of Theorem D in the dimension `d`. If `condition` is true, it has the hypothesis (1.1): no element of `G` that is a reflection fixes a point of `S`. If `condition` is
false, it does not have this hypothesis.

The finite subgroup of `O(d)` is a finite group `G` with an injective homomorphism `ρ`. For `j` in `J` the polytope `Φ_j` is `φ j`, with the names `I j` and the dimension `r j < d`, and its
realizations are `F j y`. The equations `Φ_{hj} = Φ_j` and `F_{hj}(hy) = F_j(y)` are written for the names (`eI`), the dimensions (`er`) and the coordinates; the casts move a
name of `Φ_{hj}` to the same name of `Φ_j`. -/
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

/-- **Theorem D.** Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set `S` by basic maps, and suppose that no element of `G` that is a reflection fixes a point
of `S`. Let `G` act on a finite set `J` such that only `1` fixes an element of `J`. For `j` in `J` let `F_j(y)` be realizations of a polytope `Φ_j` of dimension less than `d` with coordinates that are
regular on `S`, with `Φ_{hj} = Φ_j` and `F_{hj}(hy) = F_j(y)`. For each `N` there are `P`, `s`, `Θ`, `W` and disjoint lists `e_j` with the properties (i), (ii) and (iii).
The paper prints the theorem for coordinates that are basic maps, and with a property (iv). The printed form is `Theorem_D_printed` in `PrintedStatements.lean`, and `PrintedSolution.lean` proves it. -/
def Theorem_D : Prop := ∀ d : ℕ, 4 ≤ d → StatementD d True

/-- **The sentence after Theorem E.** The condition (1.1) on the reflections cannot be dropped in any dimension `d ≥ 4`. -/
def Condition_needed : Prop := ∀ d : ℕ, 4 ≤ d → ¬ StatementD d False

/-- **Corollary 1.2, for affine maps.** The paper prints it for projective maps. The printed form is `Corollary_1_2_printed` in `PrintedStatements.lean`, and `PrintedSolution.lean` proves it. Let `P` and `W y` be as in Theorem D. An affine map of `ℝ^d` takes the set of the vertices of `W y` onto itself if and only if it is an element `g` of `G` with `g y = y`. -/
def Corollary_1_2 : Prop :=
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W →
    ∀ (y : S) (T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      T '' Set.range (fun a => point ((W y).1 a)) = Set.range (fun a => point ((W y).1 a)) ↔ ∃ g : G, g • y = y ∧ ∀ x, T x = ρ g x

/-- **Corollary 1.3.** Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` and `k ≥ 1`, and suppose that `k` is even or that `G` contains no reflection. For each `N` there is a `d`-polytope with more than
`N` vertices that has exactly `k` projective classes with names and a group of automorphisms isomorphic to `G`. -/
def Corollary_1_3 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ → ∀ k : ℕ, 1 ≤ k →
    (Even k ∨ ∀ g, ¬ IsReflection (ρ g)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (ShapeSpace v) = k ∧ Nonempty (G ≃* Aut v)

/-- **Corollary 1.4.** Let `d ≥ 4`, let `r` in `O(d)` with `r r = 1 ≠ r`, and let `A`, `B` be two realizations with rational coordinates of a polytope of dimension less than `d`. For each `N` there is a
`d`-polytope with more than `N` vertices, with exactly two automorphisms `1` and `s` and exactly two classes `c₁`, `c₂` with names, and with disjoint lists `e₁` and `e₂ = s(e₁)` of vertices, such that
in the realizations in `c₁` they are marked faces with the shapes `A` and `B`, and in those in `c₂` with the shapes `B` and `A`. There are realizations `w₁`, `w₂` in the two classes
with `r((w₁)_a) = (w₂)_{s(a)}` for all names `a`. -/
def Corollary_1_4 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ r : O d, r * r = 1 → r ≠ 1 → ∀ (I : Type) [Finite I] (k : ℕ), k < d → ∀ g : I → Fin k → ℝ, IsPolytope g →
    ∀ A B : Realization g, (∀ i a, ∃ q : ℚ, A.1 i a = q) → (∀ i a, ∃ q : ℚ, B.1 i a = q) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e₁ e₂ : I → V) (c₁ c₂ : ShapeSpace v) (w₁ w₂ : Realization v),
        N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
        c₁ ≠ c₂ ∧ (∀ c : ShapeSpace v, c = c₁ ∨ c = c₂) ∧ (∀ i, e₂ i = s (e₁ i)) ∧ Disjoint (Set.range e₁) (Set.range e₂) ∧
        (∀ w : Realization v, cls w = c₁ → IsMarkedFace A.1 w.1 e₁ ∧ IsMarkedFace B.1 w.1 e₂) ∧
        (∀ w : Realization v, cls w = c₂ → IsMarkedFace B.1 w.1 e₁ ∧ IsMarkedFace A.1 w.1 e₂) ∧
        cls w₁ = c₁ ∧ cls w₂ = c₂ ∧ ∀ a, r (point (w₁.1 a)) = point (w₂.1 (s a))

/-- **Theorem E.** Let `P` be a `d`-polytope and `T` an affine reflection that takes the set of the vertices of a realization `w` of `P` onto itself. There is exactly one permutation `s` of the names with
`T(w_a) = w_{s(a)}`, and `s` is an automorphism. If the connected component of the class of `w` in the shape space with names is compact, then one of the following holds. (i) `P` has a facet `A` with
`s(A) ≠ A` such that each vertex of `P` is in `A` or in `s(A)`. (ii) `P` has a vertex `a` with `s(a) ≠ a` such that each facet of `P` contains `a` or `s(a)`. -/
def Theorem_E : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), IsAffineReflection T →
    T '' Set.range w.1 = Set.range w.1 →
      ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsCompact (connectedComponent (cls w)) →
        (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z)

end NamelessShapes.Challenge


/-!
# Statements for the Palomar registry

The definitions above are those of `NamelessShapes/Challenge.lean` of this repository, from Mathlib only. Each theorem below
states one of them; its proof is deliberately left as `sorry` here and is given in `Solution.lean`.
-/

namespace Palomar

open NamelessShapes.Challenge

/-- The statement `NamelessShapes.Challenge.Theorem_A` above (see its description there). -/
theorem theorem_A : Theorem_A := sorry

/-- The statement `NamelessShapes.Challenge.Theorem_B` above (see its description there). -/
theorem theorem_B : Theorem_B := sorry

/-- The statement `NamelessShapes.Challenge.Corollary_1_1` above (see its description there). -/
theorem corollary_1_1 : Corollary_1_1 := sorry

/-- The statement `NamelessShapes.Challenge.Theorem_C` above (see its description there). -/
theorem theorem_C : Theorem_C := sorry

/-- The statement `NamelessShapes.Challenge.Theorem_D` above (see its description there). -/
theorem theorem_D : Theorem_D := sorry

/-- The statement `NamelessShapes.Challenge.Condition_needed` above (see its description there). -/
theorem condition_is_needed : Condition_needed := sorry

/-- The statement `NamelessShapes.Challenge.Corollary_1_2` above (see its description there). -/
theorem corollary_1_2 : Corollary_1_2 := sorry

/-- The statement `NamelessShapes.Challenge.Corollary_1_3` above (see its description there). -/
theorem corollary_1_3 : Corollary_1_3 := sorry

/-- The statement `NamelessShapes.Challenge.Corollary_1_4` above (see its description there). -/
theorem corollary_1_4 : Corollary_1_4 := sorry

/-- The statement `NamelessShapes.Challenge.Theorem_E` above (see its description there). -/
theorem theorem_E : Theorem_E := sorry

end Palomar
