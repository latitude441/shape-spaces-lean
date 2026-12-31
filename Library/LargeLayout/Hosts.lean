/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LargeLayout.Stars
public import Library.LargeHosts.HostProposition
public import Library.MarkedFacetSteps.StarFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Definition A.1 and Proposition A.2 of the paper "Universality for projective realization spaces of polytopes and the joint position of marked facets", which this paper cites as [MF], with (H1), (H2), (H3) of Section 4.

`proposition_A_2_i`. The library has the host proposition: arbitrarily near p⁰ there are non-empty open sets of lists p such that h with the forms p_i + c_i(p)h is a stratified good star. Such a star has ε > 0 such that each regular family of stars nearer than ε over a non-empty basic set has, with numbers f ≥ 1, b, N₀ that depend on the family only, for every N ≥ N₀ hosts with more than N vertices whose table satisfies the incidence bounds (S1) to (S7). It remains to translate.
Hosts (`hosts_of`). (H1) is the notion of cone of Definition 4.1 (`cone_pol`), the table and the regular vertex vectors. (H2) is the same. (H3): let W be a space of dimension d + 1 with vectors w_a and forms t_k. Choose a linear bijection e of W with ℝ^(d+1). The library gives y and Ψ for the vectors e(w_a); take e⁻¹Ψ.
Layout (`layout_of`). Names: a_t, b_c are the sides, s_i is the cube vertex with the sign true, s'_i the one with the sign false, and the caps are the remaining vertices. (L1) different names are different vertices. (L2) is (S1). (L3): (S2) says that a facet contains no side a_t, one, or exactly the two sides x, x + 1 in the cyclic order; because n_A ≥ 3 these are at most two, and two only if they are a_(t-1), a_t (`sides`). A facet that contains a_(t-1), a_t, b_(c-1), b_c, all s_i with i ∉ J and all s'_i with i ∈ J is the corner facet at (t, c, J) and conversely (`corner_iff`); so there is at most one. (L4) is (S3) divided by 4. (L5) is (S5). (L6) is (S4): the last index is the one with t + 1 = 0 in the cyclic order; the column n_A - 100 has the number N + 1 + f and the row n_B - 100 has the number N + 1. (L7) is (S6). (L8): by (S7) the corner facet in the column 0 at the row 1 and at the level ∅ contains no cap.
The open set: if p is in an open set of the library inside the given neighbourhood O, the interior of O and this open set serve.

`IsLargeLayout.exact`. (L8), second sentence. The facet contains a_(t-1), a_t, b_(c-1), b_c and all s_i. By (L3) it contains no other side and no s'_i, and it contains no cap. By (L1) these are 2 + 2 + r = d different vertices.
`IsHostFamily.simplex`. Let a facet φ have exactly d vertices x_1, …, x_d. A form that is 0 on them is a multiple of the form of φ. So the map z ↦ (z·x_1, …, z·x_d) from ℝ^(d+1) to ℝ^d has a kernel of dimension at most 1, so it is onto, so the x_i are linearly independent.

`proposition_A_2_ii`. First part: if ε serves for a star, ε/2 serves for each star with coefficients at a distance less than ε/2, by the triangle inequality. Second part: let L be a linear bijection with rational matrix, β_i > 0 rational, h' = h ∘ L⁻¹ and p'_i = β_i p_i ∘ L⁻¹. The map that carries (h'_y; p'_y) back to (h'_y ∘ L; β_i⁻¹ p'_(y,i) ∘ L) is continuous in the coefficients. So there is ε' such that families nearer than ε' to (h'; p') go to families nearer than ε to (h; p). Their coefficients are rational combinations of regular functions, so they are regular. Take the hosts of this family and carry them forward (`IsHostFamily.image`): the vertex vectors are L(x_a), again regular up to positive factors; the values of the facet forms at the vertices are multiplied by 1 or β_i, so the table is the same, and with it (L1) to (L8); (H2) and (H3) are carried by L.

`HasHostsOfEveryLargeSize.good`. For a number N take N_* = max(N, N₀). `exists_large`: the star over a simplex and the open sets near it.

Notes on the statements. (1) The space E is ℝ^(d+1) with its rational structure; d = r + 4. The definition of a star is Definition 4.1 for D = d - 1 = r + 3.
(2) The printed b is the number k in the Lean text, because b names the sides b_c; the printed N_* is N.
(3) The indices of the sides are the numbers 0, …, n - 1 with subtraction modulo n. The levels are the sets J of numbers i < r, counted from 0 and not from 1.
(4) The inequalities with N_*/4 and N_*/2 are inequalities of real numbers.
(5) (L8) is stated as: there is a cell (t, c) and a facet F(t, c, ∅) that contains no cap. The printed consequence (exactly d vertices, a simplex) is proved in `IsLargeLayout.exact` and `IsHostFamily.simplex`.
(6) (H1) `at least N vertices` is in `IsGood`; `more than N_* vertices` is in `HasHostsOfEveryLargeSize`, as printed. The integers f, k, N0 are chosen after the family and before N, as printed.
(7) In (ii) `near` is: all coefficients differ by less than some δ > 0.
(8) In (i) the condition on c is: c is continuous at all lists of a neighbourhood of p⁰.
(9) The definitions and theorems of this file belong to [MF]. This paper cites them.
No cited theorem.

=== STATEMENTS
* IsHostFamily : (H1), (H2), (H3) of Section 4 for one table Z of vertices and facets.
* ContainsCorner, IsValid, IsEmptyCell, IsCap : the words of Definition A.1.
* IsLargeLayout : Definition A.1.
  Reader verdict: SAME as the printed definition
* IsLargeLayout.exact, IsHostFamily.simplex : the second sentence of (L8).
  Reader verdict: SAME; the second one is STRONGER, because it holds for every facet of a host with d vertices
* HasHostsOfEveryLargeSize, IsGood : the two properties of stars.
* proposition_A_2_i : Proposition A.2 (i).
  Reader verdict: SAME
* proposition_A_2_ii : Proposition A.2 (ii).
  Reader verdict: SAME
* HasHostsOfEveryLargeSize.good : such a star is good.
  Reader verdict: SAME as the sentence before Proposition A.2
* exists_large : for each r there is such a star.
  Reader verdict: not in the paper; it shows that the notion is not empty
-/

/-! # Hosts of every large size (Definition A.1 and Proposition A.2) -/

open Module Matrix Filter Topology

namespace MarkedFacets.LargeLayouts

open Notions (IsPolytope IsFacet IsBasic IsRegularOn)
open PT4.Dm (EV Pol Star fct)
open PT4.Fp (Reg)

/-! ## The printed definitions -/

/-- The facet forms of a host: the name `inl none` is for `-h`, the name `inl (some i)` for `p i`, the name `inr k` for the further form `q k`. -/
def facetForms {n : ℕ} {I K : Type} (h : Fin n → ℝ) (p : I → Fin n → ℝ) (q : K → Fin n → ℝ) : Option I ⊕ K → Fin n → ℝ :=
  Sum.elim (fun o => o.elim (-h) p) q

/-- **(H1), (H2), (H3).** The cones `R y`, `y ∈ S`, with the vertex vectors `x y a` and the facet forms `-h y`, `p y i`, `q y k`, are hosts of the family `(h y; p y)` of stars. `Z φ a` says that the vertex `a` lies on the
facet `φ`. -/
structure IsHostFamily {ν I U K : Type} {S : Set (ν → ℝ)} (d : ℕ) (h : S → Fin (d + 1) → ℝ) (p : S → I → Fin (d + 1) → ℝ) (x : S → U → Fin (d + 1) → ℝ) (q : S → K → Fin (d + 1) → ℝ)
    (Z : Option I ⊕ K → U → Prop) : Prop where
  /-- (H1) each `R y` is the cone over a `d`-polytope with these vertices and facets -/
  cone : ∀ y, IsConeOver d (x y) fun φ => form (facetForms (h y) (p y) (q y) φ)
  /-- (H1) which vertex lies on which facet does not depend on `y` -/
  table : ∀ y φ a, facetForms (h y) (p y) (q y) φ ⬝ᵥ x y a = 0 ↔ Z φ a
  /-- (H1) up to positive factors the vertex vectors are regular in `y` -/
  regular : ∀ a, ∃ κ : S → ℝ, (∀ y, 0 < κ y) ∧ ∀ i, IsRegularOn S fun y => κ y * x y a i
  /-- (H2) the forms `q y k` are non-negative on the cone `h y = 0`, `p y i ≥ 0` -/
  outside : ∀ y k z, h y ⬝ᵥ z = 0 → (∀ i, 0 ≤ p y i ⬝ᵥ z) → 0 ≤ q y k ⬝ᵥ z
  /-- (H2) a vertex on `h = 0` is the only vertex on all its facets `p i = 0` -/
  alone : ∀ a a', Z (.inl none) a → (∀ i, Z (.inl (some i)) a → Z (.inl (some i)) a') → a' = a
  /-- (H3) the lock -/
  lock : ∀ (W : Type) [AddCommGroup W] [Module ℝ W], finrank ℝ W = d + 1 → ∀ (w : U → W) (t : K → Dual ℝ W), (∀ k a, 0 ≤ t k (w a) ∧ (t k (w a) = 0 ↔ Z (.inr k) a)) →
    ∃ (y : S) (Ψ : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] W) (c : U → ℝ), ∀ a, 0 < c a ∧ Ψ (x y a) = c a • w a

section layout
variable {Φ U : Type} {r N f : ℕ}

/-- The facet `φ` contains the sides `a (t - 1)`, `a t`, `b (c - 1)`, `b c`, all `s i` with `i ∉ J` and all `s' i` with `i ∈ J`. The indices `t - 1` and `c - 1` are cyclic. -/
def ContainsCorner (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (φ : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) : Prop :=
  Z φ (a (t - 1)) ∧ Z φ (a t) ∧ Z φ (b (c - 1)) ∧ Z φ (b c) ∧ (∀ i, i ∉ J → Z φ (s i)) ∧ ∀ i, i ∈ J → Z φ (s' i)

/-- `(t, c, J)` is valid: there is a facet `F(t, c, J)`. -/
def IsValid (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) : Prop :=
  ∃ φ, ContainsCorner Z a b s s' φ t c J

/-- The cell `(t, c)` is empty: `(t, c, J)` is valid for no `J`. -/
def IsEmptyCell (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) : Prop :=
  ∀ J, ¬ IsValid Z a b s s' t c J

/-- A cap: a vertex that is not a side and not a cube vertex. -/
def IsCap (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (u : U) : Prop := (∀ t, u ≠ a t) ∧ (∀ c, u ≠ b c) ∧ (∀ i, u ≠ s i) ∧ ∀ i, u ≠ s' i

/-- **Definition A.1.** The table `Z` of the vertices and facets of a host, of dimension `d = r + 4`, has a large layout with the numbers `(N, k, f)`; the printed `b` is `k` here, and the printed `N_*` is `N`. The number of
the sides `a t` is `n_A = N + 101 + f`, the number of the sides `b c` is `n_B = N + 101`, and the levels are the sets `J` of numbers `i < r`. `own φ` says that `φ` is the facet of `-h` or of some `p i`. -/
structure IsLargeLayout (own : Φ → Prop) (Z : Φ → U → Prop) (N k f : ℕ) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) : Prop where
  /-- the numbers -/
  numbers : 1 ≤ N ∧ 1 ≤ f
  /-- (L1) the names are without repetition; the further vertices are the caps -/
  L1 : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim s s'))
  /-- (L2) -/
  L2 : ∀ φ, own φ → ∀ u, Z φ u → IsCap a b s s' u
  /-- (L3) at most two of the `a t`, and two only if they are `a (t - 1)` and `a t` -/
  L3a : ∀ φ, {t | Z φ (a t)}.ncard ≤ 2 ∧ ∀ t t', t ≠ t' → Z φ (a t) → Z φ (a t') → t = t' - 1 ∨ t' = t - 1
  L3b : ∀ φ, {c | Z φ (b c)}.ncard ≤ 2 ∧ ∀ c c', c ≠ c' → Z φ (b c) → Z φ (b c') → c = c' - 1 ∨ c' = c - 1
  /-- (L3) at most one of `s i` and `s' i` -/
  L3s : ∀ φ i, ¬ (Z φ (s i) ∧ Z φ (s' i))
  /-- (L3) at most one facet at each cell and level -/
  L3u : ∀ φ φ' t c J, ContainsCorner Z a b s s' φ t c J → ContainsCorner Z a b s s' φ' t c J → φ = φ'
  /-- (L4) -/
  L4a : ∀ t, (N : ℝ) / 4 - k ≤ {c | ∀ J, IsValid Z a b s s' t c J}.ncard
  L4b : ∀ c, (N : ℝ) / 4 - k ≤ {t | ∀ J, IsValid Z a b s s' t c J}.ncard
  /-- (L5) -/
  L5a : ∀ t, {φ | Z φ (a t)}.ncard ≤ 2 ^ (r + 3) * N
  L5b : ∀ c, {φ | Z φ (b c)}.ncard ≤ 2 ^ (r + 3) * N
  L5c : ∀ u, IsCap a b s s' u → {φ | Z φ u}.ncard ≤ k
  /-- (L6) the first and the last column and row have no empty cell, each of the others has one -/
  L6a : ∀ t, (∃ c, IsEmptyCell Z a b s s' t c) ↔ t.val ≠ 0 ∧ t.val ≠ N + 101 + f - 1
  L6b : ∀ c, (∃ t, IsEmptyCell Z a b s s' t c) ↔ c.val ≠ 0 ∧ c.val ≠ N + 101 - 1
  /-- (L6) the column `n_A - 100` and the row `n_B - 100` -/
  L6c : ∀ t : Fin (N + 101 + f), t.val = N + 101 + f - 100 → (N : ℝ) / 2 - k ≤ {c | IsEmptyCell Z a b s s' t c}.ncard
  L6d : ∀ c : Fin (N + 101), c.val = N + 101 - 100 → (N : ℝ) / 2 - k ≤ {t | IsEmptyCell Z a b s s' t c}.ncard
  /-- (L6) the column `99` and the row `99` -/
  L6e : ∀ t : Fin (N + 101 + f), t.val = 99 → {c | IsEmptyCell Z a b s s' t c}.ncard ≤ k
  L6f : ∀ c : Fin (N + 101), c.val = 99 → {t | IsEmptyCell Z a b s s' t c}.ncard ≤ k
  /-- (L7) -/
  L7 : ∀ i : Fin r, ∃ t c, ∀ J, IsValid Z a b s s' t c J ↔ i ∈ J
  /-- (L8) -/
  L8 : ∃ t c φ, ContainsCorner Z a b s s' φ t c ∅ ∧ ∀ u, IsCap a b s s' u → ¬ Z φ u

end layout

/-- The family `(h y; p y)` of stars over `S` is a regular family whose coefficients differ from those of `(h0; p0)` by less than `ε`. -/
def IsNearFamily {ν I : Type} {S : Set (ν → ℝ)} (D : ℕ) (ε : ℝ) (h0 : Fin (D + 2) → ℝ) (p0 : I → Fin (D + 2) → ℝ) (h : S → Fin (D + 2) → ℝ) (p : S → I → Fin (D + 2) → ℝ) : Prop :=
  (∀ y, IsStar D (form (h y)) fun i => form (p y i)) ∧ (∀ j, IsRegularOn S fun y => h y j) ∧ (∀ i j, IsRegularOn S fun y => p y i j) ∧
    (∀ y j, |h y j - h0 j| < ε) ∧ ∀ y i j, |p y i j - p0 i j| < ε

/-- The star `(h0; p0)` in `ℝ^(d+1)`, `d = r + 4`, has **hosts of every large size**. -/
def HasHostsOfEveryLargeSize (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  IsStar (r + 3) (form h0) (fun i => form (p0 i)) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∃ f k N0 : ℕ, 1 ≤ f ∧ ∀ N, N0 ≤ N → ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N < Fintype.card U ∧
      ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U), IsLargeLayout (fun φ => ∃ o, φ = .inl o) Z N k f a b s s'

/-- The star `(h0; p0)` is **good**: near it each regular family of stars is served for every number `N`. -/
def IsGood (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  IsStar (r + 3) (form h0) (fun i => form (p0 i)) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∀ N : ℕ, ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N ≤ Fintype.card U

/-- **Proposition A.2 (i)**, as a statement. -/
def Proposition_A_2_i : Prop :=
  ∀ (r : ℕ) (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) (c : (I → Fin (r + 3 + 2) → ℝ) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    IsStar (r + 3) (form h) (fun i => form (p0 i + c p0 i • h)) → ∀ O ∈ 𝓝 p0, ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ p ∈ O', HasHostsOfEveryLargeSize r h fun i => p i + c p i • h

/-- **Proposition A.2 (ii)**, as a statement: each star near a star with hosts of every large size has them, and so has the image under a rational linear bijection `L`, also after the forms `p i` are multiplied by positive
rational numbers `β i`. The image of a form `g` is the form `g'` with `g' (L y) = g y`. -/
def Proposition_A_2_ii : Prop :=
  ∀ (r : ℕ) (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p →
    (∃ δ : ℝ, 0 < δ ∧ ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < δ) → (∀ i j, |p' i j - p i j| < δ) → HasHostsOfEveryLargeSize r h' p') ∧
    ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) → ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) →
      HasHostsOfEveryLargeSize r h' p'

/-! ## From the incidence bounds to the printed layout -/

section fin
variable {n : ℕ} [NeZero n]

theorem one_ne (hn : 3 ≤ n) (t : Fin n) : t - 1 ≠ t := fun h => by
  have h1 : (1 : Fin n) = 0 := by rw [sub_eq_self] at h; exact h
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this; exact one_ne_zero this

theorem two_ne (hn : 3 ≤ n) : (1 : Fin n) + 1 ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

theorem last_iff (t : Fin n) : t + 1 = 0 ↔ t.val = n - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have ht := t.isLt
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Fin.val_zero, Nat.add_mod_mod]
  constructor
  · intro h
    by_contra q
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; rw [h, Nat.sub_add_cancel hn, Nat.mod_self]

/-- a set of sides with at most two consecutive members, given by the three cases -/
theorem sides {P : Fin n → Prop} (hn : 3 ≤ n) (h : (∀ i, ¬ P i) ∨ (∃ i0, ∀ i, P i ↔ i = i0) ∨ ∃ x, ∀ i, P i ↔ x = i ∨ x = i + 1) :
    ({t | P t}.ncard ≤ 2 ∧ ∀ t t', t ≠ t' → P t → P t' → t = t' - 1 ∨ t' = t - 1) ∧ ∀ t, P (t - 1) → P t → ∀ i, P i ↔ t = i ∨ t = i + 1 := by
  have e : ∀ x i : Fin n, x = i + 1 ↔ i = x - 1 := fun x i => ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  rcases h with h | ⟨i0, h⟩ | ⟨x, h⟩
  · refine ⟨⟨?_, fun t _ _ a => absurd a (h t)⟩, fun t a => absurd a (h _)⟩
    rw [show {t | P t} = ∅ from Set.eq_empty_of_forall_notMem h]; simp
  · refine ⟨⟨?_, fun t t' q a b => absurd (((h t).1 a).trans ((h t').1 b).symm) q⟩, fun t a b => absurd (((h _).1 a).trans ((h t).1 b).symm) (one_ne hn t)⟩
    rw [show {t | P t} = {i0} from Set.ext h]; simp
  · refine ⟨⟨?_, fun t t' q a b => ?_⟩, fun t a b => ?_⟩
    · refine (Set.ncard_le_ncard (t := {x, x - 1}) (fun t ht => ?_) (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
      rcases (h t).1 ht with q | q
      · exact Or.inl q.symm
      · exact Or.inr ((e _ _).1 q)
    · rcases (h t).1 a with k | k <;> rcases (h t').1 b with k' | k'
      · exact absurd (k.symm.trans k') q
      · right; rw [(e _ _).1 k', k]
      · left; rw [(e _ _).1 k, k']
      · exact absurd (add_right_cancel (k.symm.trans k')) q
    · have : x = t := by
        rcases (h _).1 b with k | k
        · exact k
        · rcases (h _).1 a with k' | k'
          · exfalso; rw [k', sub_eq_iff_eq_add, add_assoc] at k; exact two_ne hn (left_eq_add.1 k)
          · rw [sub_add_cancel] at k'; exact k'
      subst this; exact h
end fin

section
open PL.HostP
variable {Φ K : Type} {N f r : ℕ} {Z : Φ → Nm (N + 101 + f) (N + 101) r K → Prop} {own : Φ → Prop} {k : ℕ}

theorem corner_iff (T : Strat Z own k) (φ : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) :
    ContainsCorner Z .a .b (fun i => .c i true) (fun i => .c i false) φ t c J ↔ Corner Z φ t c J := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(sides (by omega) (T.sideA φ)).2 t h1 h2, (sides (by omega) (T.sideB φ)).2 c h3 h4, fun i => ⟨fun h hi => T.cube φ i ⟨h, h6 i hi⟩, h5 i⟩, fun i => ⟨fun h => by_contra fun hi => T.cube φ i ⟨h5 i hi, h⟩, h6 i⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(h1 _).2 (Or.inr (sub_add_cancel _ _).symm), (h1 _).2 (Or.inl rfl), (h2 _).2 (Or.inr (sub_add_cancel _ _).symm), (h2 _).2 (Or.inl rfl), fun i => (h3 i).2, fun i => (h4 i).2⟩

theorem cap_iff (u : Nm (N + 101 + f) (N + 101) r K) : IsCap Nm.a Nm.b (fun i => .c i true) (fun i => .c i false) u ↔ ∃ j, u = .k j := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases u with i | j | ⟨i, _ | _⟩ | j
    exacts [absurd rfl (h1 i), absurd rfl (h2 j), absurd rfl (h4 i), absurd rfl (h3 i), ⟨j, rfl⟩]
  · rintro ⟨j, rfl⟩; exact ⟨by simp, by simp, by simp, by simp⟩

theorem layout_of (T : Strat Z own k) (hN : 2 ≤ N) (hf : 1 ≤ f) : IsLargeLayout own Z N k f Nm.a Nm.b (fun i => .c i true) (fun i => .c i false) := by
  have v : ∀ t c J, IsValid Z Nm.a Nm.b (fun i => .c i true) (fun i => .c i false) t c J ↔ Val Z t c J := fun t c J => exists_congr fun φ => corner_iff T φ t c J
  have em : ∀ t c, IsEmptyCell Z Nm.a Nm.b (fun i => .c i true) (fun i => .c i false) t c ↔ Emp Z t c := fun t c => forall_congr' fun J => not_congr (v t c J)
  have q4 : ∀ m : ℕ, N ≤ 4 * (m + k) → (N : ℝ) / 4 - k ≤ m := fun m h => by
    have : (N : ℝ) ≤ 4 * (m + k) := by exact_mod_cast h
    linarith
  have q2 : ∀ m : ℕ, N ≤ 2 * (m + k) → (N : ℝ) / 2 - k ≤ m := fun m h => by
    have : (N : ℝ) ≤ 2 * (m + k) := by exact_mod_cast h
    linarith
  have z0 : ∀ {n : ℕ} [NeZero n] (t : Fin n), t ≠ 0 ↔ t.val ≠ 0 := fun t => not_congr (by rw [Fin.ext_iff, Fin.val_zero])
  constructor
  · exact ⟨by omega, hf⟩
  · rintro ((t | c) | (i | i)) ((t' | c') | (i' | i')) h <;> simp_all
  · exact fun φ hφ u hu => (cap_iff u).2 (T.own φ hφ u hu)
  · exact fun φ => (sides (by omega) (T.sideA φ)).1
  · exact fun φ => (sides (by omega) (T.sideB φ)).1
  · exact T.cube
  · exact fun φ φ' t c J h h' => T.uniq φ φ' t c J ((corner_iff T ..).1 h) ((corner_iff T ..).1 h')
  · intro t; simp only [v]; exact q4 _ (T.col t)
  · intro c; simp only [v]; exact q4 _ (T.row c)
  · exact T.sideA_le
  · exact T.sideB_le
  · intro u hu; obtain ⟨j, rfl⟩ := (cap_iff u).1 hu; exact T.cap j
  · intro t; simp only [em]; rw [T.endA, z0]; exact and_congr Iff.rfl (not_congr (last_iff t))
  · intro c; simp only [em]; rw [T.endB, z0]; exact and_congr Iff.rfl (not_congr (last_iff c))
  · intro t ht; simp only [em]; exact q2 _ (T.highA t (by omega))
  · intro c hc; simp only [em]; exact q2 _ (T.highB c (by omega))
  · intro t ht; simp only [em]; exact T.lowA t ht
  · intro c hc; simp only [em]; exact T.lowB c hc
  · intro i; simp only [v]; exact T.lev i
  · obtain ⟨φ, h1, h2⟩ := T.simp ⟨1, by omega⟩ one_pos (by show 1 < N; omega) ∅
    refine ⟨0, ⟨1, by omega⟩, φ, (corner_iff T ..).2 h1, fun u hu => ?_⟩
    obtain ⟨j, rfl⟩ := (cap_iff u).1 hu; exact h2 j
end

/-! ## Hosts in the printed form -/

theorem facetForms_eq {n : ℕ} {I K : Type} (h : Fin n → ℝ) (p : I → Fin n → ℝ) (q : K → Fin n → ℝ) : facetForms h p q = fct h p q := by
  funext φ; rcases φ with (_ | i) | k <;> rfl

/-- hosts in the form of the library are hosts in the printed form -/
theorem hosts_of {r : ℕ} {ν : Type} {E H : Finset (MvPolynomial ν ℚ)} {I U K : Type} [Fintype I] [Fintype U] [Fintype K] {h : PT4.Ari.Basic E H → EV (r + 5)} {p : PT4.Ari.Basic E H → I → EV (r + 5)}
    {x : PT4.Ari.Basic E H → U → EV (r + 5)} {q : PT4.Ari.Basic E H → K → EV (r + 5)} {Z : Option I ⊕ K → U → Prop} (T : PL.HostP.HostsT E H h p x q Z) : IsHostFamily (S := PT4.Ari.Basic E H) (r + 4) h p x q Z := by
  obtain ⟨rg, P, tab, h2, h2', h3⟩ := T
  refine ⟨fun y => ?_, fun y φ a => ?_, fun a => ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩, fun y k z a b => h2 y z a b k, h2', fun W _ _ hW w t ht => ?_⟩
  · rw [facetForms_eq]; exact cone_pol.2 (P y)
  · rw [facetForms_eq]; exact tab y φ a
  · simp only [one_mul]; exact rg a i
  · have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
    let e : W ≃ₗ[ℝ] EV (r + 5) := LinearEquiv.ofFinrankEq _ _ (by rw [hW, finrank_fin_fun])
    have hd : ∀ k a, PT4.Dm.dv (t k ∘ₗ e.symm.toLinearMap) ⬝ᵥ e (w a) = t k (w a) := fun k a => by
      rw [PT4.Dm.dv_dot]; show t k (e.symm (e (w a))) = _; rw [LinearEquiv.symm_apply_apply]
    obtain ⟨y, Ψ, c, hc, -⟩ := h3 (fun a => e (w a)) (fun k => PT4.Dm.dv (t k ∘ₗ e.symm.toLinearMap)) fun k a => by rw [hd]; exact ht k a
    refine ⟨y, Ψ.trans e.symm, fun a => (c a)⁻¹, fun a => ⟨inv_pos.2 (hc a).1, ?_⟩⟩
    show e.symm (Ψ (x y a)) = _
    rw [LinearEquiv.symm_apply_eq, map_smul, (hc a).2, smul_smul, inv_mul_cancel₀ (hc a).1.ne', one_smul]

/-- the stars of the host proposition have hosts of every large size -/
theorem large_of_strat {r : ℕ} {I : Type} [Fintype I] {h0 : EV (r + 5)} {p0 : I → EV (r + 5)} (G : PL.HostP.StratGood h0 p0) : HasHostsOfEveryLargeSize r h0 p0 := by
  obtain ⟨S0, ε, ε0, G⟩ := G
  refine ⟨star_isStar (by omega) S0, ε, ε0, fun ν _ S hS hne h p hp => ?_⟩
  obtain ⟨E, H, rfl⟩ := hS
  obtain ⟨-, r1, r2, n1, n2⟩ := hp
  obtain ⟨f, k, N0, f1, g⟩ := G ν E H hne h p r1 r2 n1 n2
  refine ⟨f, k, max N0 2, f1, fun N hN => ?_⟩
  obtain ⟨K, S, _, _, x, q, Z, big, T, st⟩ := g N ((le_max_left _ _).trans hN)
  exact ⟨_, S, inferInstance, inferInstance, x, q, Z, hosts_of T, big, _, _, _, _, layout_of st ((le_max_right _ _).trans hN) f1⟩

/-- **Proposition A.2 (i).** -/
theorem proposition_A_2_i : Proposition_A_2_i := by
  intro r I _ h p0 c hc hs O hO
  have key := PL.HostP.host_prop r I h p0 c hc (isStar_star hs)
  obtain ⟨p, p1, p2⟩ := mem_closure_iff_nhds.1 key (interior O) (interior_mem_nhds.2 hO)
  exact ⟨interior O ∩ interior _, fun _ q => interior_subset q.1, isOpen_interior.inter isOpen_interior, ⟨p, p1, p2⟩, fun p' q => large_of_strat (interior_subset q.2)⟩

/-- Such a star is good. -/
theorem HasHostsOfEveryLargeSize.good {r : ℕ} {I : Type} {h0 : Fin (r + 3 + 2) → ℝ} {p0 : I → Fin (r + 3 + 2) → ℝ} (G : HasHostsOfEveryLargeSize r h0 p0) : IsGood r h0 p0 := by
  obtain ⟨S0, ε, ε0, G⟩ := G
  refine ⟨S0, ε, ε0, fun ν _ S hS hne h p hp N => ?_⟩
  obtain ⟨f, k, N0, -, g⟩ := G ν S hS hne h p hp
  obtain ⟨U, K, fU, fK, x, q, Z, hh, big, -⟩ := g (max N N0) (le_max_right _ _)
  exact ⟨U, K, fU, fK, x, q, Z, hh, (le_max_left _ _).trans big.le⟩

/-! ## Stability -/

theorem IsNearFamily.near {ν I : Type} {S : Set (ν → ℝ)} {D : ℕ} {ε δ : ℝ} {h0 h1 : Fin (D + 2) → ℝ} {p0 p1 : I → Fin (D + 2) → ℝ} {h : S → Fin (D + 2) → ℝ} {p : S → I → Fin (D + 2) → ℝ}
    (F : IsNearFamily D ε h1 p1 h p) (a : ∀ j, |h1 j - h0 j| < δ) (b : ∀ i j, |p1 i j - p0 i j| < δ) : IsNearFamily D (ε + δ) h0 p0 h p := by
  have tri : ∀ x y z : ℝ, |x - y| < ε → |y - z| < δ → |x - z| < ε + δ := fun x y z h1 h2 => by
    rw [abs_lt] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨F.1, F.2.1, F.2.2.1, fun y j => tri _ _ _ (F.2.2.2.1 y j) (a j), fun y i j => tri _ _ _ (F.2.2.2.2 y i j) (b i j)⟩

/-- the image of hosts under a rational linear bijection, for forms with positive factors -/
theorem IsHostFamily.image {ν I U K : Type} [Fintype ν] [Fintype U] {S : Set (ν → ℝ)} (hS : IsBasic S) {d : ℕ} {h h' : S → EV (d + 1)} {p p' : S → I → EV (d + 1)} {x : S → U → EV (d + 1)} {q : S → K → EV (d + 1)}
    {Z : Option I ⊕ K → U → Prop} (T : IsHostFamily d h p x q Z) (L : EV (d + 1) ≃ₗ[ℝ] EV (d + 1)) (hL : ∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) {β : I → ℝ} (β0 : ∀ i, 0 < β i)
    (hh : ∀ y z, h' y ⬝ᵥ L z = h y ⬝ᵥ z) (hp : ∀ y i z, p' y i ⬝ᵥ L z = β i * (p y i ⬝ᵥ z)) :
    IsHostFamily d h' p' (fun y a => L (x y a)) (fun y k => PT4.Dm.dv (form (q y k) ∘ₗ L.symm.toLinearMap)) Z := by
  let fa : Option I ⊕ K → ℝ := Sum.elim (fun o => o.elim 1 β) fun _ => 1
  have fa0 : ∀ φ, 0 < fa φ := by rintro ((_ | i) | k); exacts [one_pos, β0 i, one_pos]
  have qd : ∀ y k z, PT4.Dm.dv (form (q y k) ∘ₗ L.symm.toLinearMap) ⬝ᵥ L z = q y k ⬝ᵥ z := fun y k z => by
    rw [PT4.Dm.dv_dot]; show q y k ⬝ᵥ L.symm (L z) = _; rw [LinearEquiv.symm_apply_apply]
  have val : ∀ y φ z, facetForms (h' y) (p' y) (fun k => PT4.Dm.dv (form (q y k) ∘ₗ L.symm.toLinearMap)) φ ⬝ᵥ L z = fa φ * (facetForms (h y) (p y) (q y) φ ⬝ᵥ z) := by
    rintro y ((_ | i) | k) z
    · show (-h' y) ⬝ᵥ L z = 1 * ((-h y) ⬝ᵥ z); rw [neg_dotProduct, neg_dotProduct, hh, one_mul]
    · exact hp y i z
    · exact (qd y k z).trans (one_mul _).symm
  refine ⟨fun y => ?_, fun y φ a => ?_, fun a => ?_, fun y k z z1 z2 => ?_, T.alone, fun W _ _ hW w t ht => ?_⟩
  · refine (T.cone y).pushf L.toLinearMap L.injective fa0 fun φ z => val y φ z
  · rw [val, mul_eq_zero, or_iff_right (fa0 φ).ne']; exact T.table y φ a
  · obtain ⟨κ, κ0, hκ⟩ := T.regular a
    refine ⟨κ, κ0, fun i => ?_⟩
    obtain ⟨E, H, rfl⟩ := hS
    choose z hz using hL
    have e : ∀ y, κ y * L (x y a) i = ∑ j, (z i j : ℝ) * (κ y * x y a j) := fun y => by
      have : x y a = ∑ j, x y a j • (Pi.single j 1 : EV (d + 1)) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have R : Reg E H fun y => ∑ j, (z i j : ℝ) * (κ y * x y a j) := PT4.Fp.Reg.sum _ fun j => (PT4.Fm.reg_rat ⟨z i j, rfl⟩).mul (hκ j)
    exact (funext e : (fun y => κ y * L (x y a) i) = _) ▸ R
  · have e : z = L (L.symm z) := (L.apply_symm_apply z).symm
    rw [e] at z1 z2 ⊢
    rw [qd]; rw [hh] at z1
    exact T.outside y k _ z1 fun i => by have := z2 i; rw [hp] at this; exact nonneg_of_mul_nonneg_right this (β0 i)
  · obtain ⟨y, Ψ, c, hc⟩ := T.lock W hW w t ht
    exact ⟨y, L.symm.trans Ψ, c, fun a => ⟨(hc a).1, by show Ψ (L.symm (L (x y a))) = _; rw [LinearEquiv.symm_apply_apply]; exact (hc a).2⟩⟩

/-- **Proposition A.2 (ii).** -/
theorem proposition_A_2_ii : Proposition_A_2_ii := by
  intro r I _ h p G
  obtain ⟨S0, ε, ε0, G⟩ := G
  refine ⟨⟨ε / 2, half_pos ε0, fun h' p' S' a b => ⟨S', ε / 2, half_pos ε0, fun ν _ S hS hne hj pj F => G ν S hS hne hj pj ?_⟩⟩, fun L β hL β0 h' p' hh hp => ?_⟩
  · have := F.near a b; rwa [add_halves] at this
  have β0' : ∀ i, (0 : ℝ) < β i := fun i => by exact_mod_cast β0 i
  have S' : Star h' p' := PLM3.star_map (isStar_star S0) L one_pos β0' (fun y => by rw [hh, one_mul]) hp
  -- the forms that are carried back
  let bk : EV (r + 3 + 2) → EV (r + 3 + 2) := fun z j => z ⬝ᵥ L (Pi.single j 1)
  have bkd : ∀ z y, bk z ⬝ᵥ y = z ⬝ᵥ L y := fun z y => by
    have : y = ∑ j, y j • (Pi.single j 1 : EV (r + 3 + 2)) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have bkc : Continuous bk := continuous_pi fun j => by show Continuous fun z : EV (r + 3 + 2) => ∑ i, z i * L (Pi.single j 1) i; fun_prop
  have bh : bk h' = h := dotProduct_eq _ _ fun y => by rw [bkd, hh]
  have bp : ∀ i, (β i : ℝ)⁻¹ • bk (p' i) = p i := fun i => dotProduct_eq _ _ fun y => by rw [smul_dotProduct, bkd, hp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (β0' i).ne', one_mul]
  have n1 : ∀ᶠ z in 𝓝 h', ∀ j, |bk z j - h j| < ε := by
    refine Filter.eventually_all.2 fun j => ?_
    have := Metric.tendsto_nhds.1 (((continuous_apply j).comp bkc).tendsto h') ε ε0
    simp only [Function.comp, bh] at this; exact this
  have n2 : ∀ᶠ z in 𝓝 p', ∀ i j, |((β i : ℝ)⁻¹ • bk (z i)) j - p i j| < ε := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have c : Continuous fun z : I → EV (r + 3 + 2) => ((β i : ℝ)⁻¹ • bk (z i)) j := (continuous_apply j).comp ((bkc.comp (continuous_apply i)).const_smul (β i : ℝ)⁻¹ : Continuous fun z : I → EV (r + 3 + 2) => (β i : ℝ)⁻¹ • bk (z i))
    have := Metric.tendsto_nhds.1 (c.tendsto p') ε ε0
    simp only [bp] at this; exact this
  obtain ⟨ε1, e1, B1⟩ := Metric.eventually_nhds_iff.1 n1
  obtain ⟨ε2, e2, B2⟩ := Metric.eventually_nhds_iff.1 n2
  refine ⟨star_isStar (by omega) S', min ε1 ε2, lt_min e1 e2, fun ν _ S hS hne hj pj F => ?_⟩
  obtain ⟨F0, F1, F2, F3, F4⟩ := F
  choose z hz using hL
  have rb : ∀ g : S → EV (r + 3 + 2), (∀ j, IsRegularOn S fun y => g y j) → ∀ j, IsRegularOn S fun y => bk (g y) j := fun g hg j => by
    obtain ⟨E, H, rfl⟩ := hS
    have R : Reg E H fun y => ∑ i, g y i * (z i j : ℝ) := PT4.Fp.Reg.sum _ fun i => (show Reg E H _ from hg i).mul (PT4.Fm.reg_rat ⟨z i j, rfl⟩)
    have e : (fun y => bk (g y) j) = fun y => ∑ i, g y i * (z i j : ℝ) := funext fun y => Finset.sum_congr rfl fun i _ => by rw [hz]
    exact e ▸ R
  have rc : ∀ (i : I) (g : S → ℝ), IsRegularOn S g → IsRegularOn S fun y => (β i : ℝ)⁻¹ * g y := fun i g hg => by
    obtain ⟨E, H, rfl⟩ := hS
    exact (PT4.Fm.reg_rat ⟨(β i)⁻¹, by push_cast; rfl⟩ : Reg E H fun _ => (β i : ℝ)⁻¹).mul hg
  have near : IsNearFamily (r + 3) ε h p (fun y => bk (hj y)) (fun y i => (β i : ℝ)⁻¹ • bk (pj y i)) := by
    refine ⟨fun y => star_isStar (by omega) ?_, rb _ F1, fun i j => rc i _ (rb _ (F2 i) j), fun y => B1 ?_, fun y => B2 ?_⟩
    · refine PLM3.star_map (isStar_star (F0 y)) L.symm one_pos (fun i => inv_pos.2 (β0' i)) (fun z => ?_) fun i z => ?_
      · rw [bkd, LinearEquiv.apply_symm_apply, one_mul]
      · rw [smul_dotProduct, bkd, LinearEquiv.apply_symm_apply, smul_eq_mul]
    · exact (dist_pi_lt_iff e1).2 fun j => (F3 y j).trans_le (min_le_left _ _)
    · exact (dist_pi_lt_iff e2).2 fun i => (dist_pi_lt_iff e2).2 fun j => (F4 y i j).trans_le (min_le_right _ _)
  obtain ⟨f, k, N0, f1, g⟩ := G ν S hS hne _ _ near
  refine ⟨f, k, N0, f1, fun N hN => ?_⟩
  obtain ⟨U, K, fU, fK, x, q, Z, hh', big, lay⟩ := g N hN
  refine ⟨U, K, fU, fK, _, _, Z, hh'.image hS L (fun i j => ⟨z i j, hz i j⟩) β0' (fun y z => (bkd _ _).symm) (fun y i z => ?_), big, lay⟩
  rw [smul_dotProduct, bkd, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (β0' i).ne', one_mul]

/-! ## The facet in (L8) -/

/-- (L8), second sentence: the facet contains exactly the `d = r + 4` vertices `a (t - 1)`, `a t`, `b (c - 1)`, `b c`, `s 1, …, s r`. -/
theorem IsLargeLayout.exact {Φ U : Type} {r N k f : ℕ} {own : Φ → Prop} {Z : Φ → U → Prop} {a : Fin (N + 101 + f) → U} {b : Fin (N + 101) → U} {s s' : Fin r → U} (T : IsLargeLayout own Z N k f a b s s') :
    ∃ t c φ, ContainsCorner Z a b s s' φ t c ∅ ∧ {u | Z φ u} = {a (t - 1), a t, b (c - 1), b c} ∪ Set.range s ∧ {u | Z φ u}.ncard = r + 4 := by
  obtain ⟨t, c, φ, h, hc⟩ := T.L8
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have two : ∀ {n : ℕ} [NeZero n] (hn : 3 ≤ n) {P : Fin n → Prop} {t : Fin n}, {t | P t}.ncard ≤ 2 → P (t - 1) → P t → ∀ i, P i → i = t - 1 ∨ i = t := fun {n} _ hn {P t} h a b i hi => by
    by_contra q; push Not at q
    have : ({i, t - 1, t} : Set (Fin n)).ncard ≤ 2 := (Set.ncard_le_ncard (by rintro _ (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)).trans h
    rw [Set.ncard_insert_of_notMem (by simp [q.1, q.2]), Set.ncard_pair (one_ne hn t)] at this; omega
  have e : {u | Z φ u} = {a (t - 1), a t, b (c - 1), b c} ∪ Set.range s := by
    ext u
    constructor
    · intro hu
      by_cases k1 : ∃ i, u = a i
      · obtain ⟨i, rfl⟩ := k1
        rcases two (by omega) (T.L3a φ).1 h1 h2 i hu with rfl | rfl <;> simp
      by_cases k2 : ∃ i, u = b i
      · obtain ⟨i, rfl⟩ := k2
        rcases two (by omega) (T.L3b φ).1 h3 h4 i hu with rfl | rfl <;> simp
      by_cases k3 : ∃ i, u = s i
      · obtain ⟨i, rfl⟩ := k3; exact Or.inr ⟨i, rfl⟩
      by_cases k4 : ∃ i, u = s' i
      · obtain ⟨i, rfl⟩ := k4; exact absurd ⟨h5 i (Finset.notMem_empty i), hu⟩ (T.L3s φ i)
      push Not at k1 k2 k3 k4
      exact absurd hu (hc u ⟨k1, k2, k3, k4⟩)
    · rintro ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩)
      exacts [h1, h2, h3, h4, h5 i (Finset.notMem_empty i)]
  have ia : Function.Injective a := fun i j q => Sum.inl.inj (Sum.inl.inj (T.L1 (a₁ := .inl (.inl i)) (a₂ := .inl (.inl j)) q))
  have ib : Function.Injective b := fun i j q => Sum.inr.inj (Sum.inl.inj (T.L1 (a₁ := .inl (.inr i)) (a₂ := .inl (.inr j)) q))
  have is : Function.Injective s := fun i j q => Sum.inl.inj (Sum.inr.inj (T.L1 (a₁ := .inr (.inl i)) (a₂ := .inr (.inl j)) q))
  have ab : ∀ i j, a i ≠ b j := fun i j q => by have := T.L1 (a₁ := .inl (.inl i)) (a₂ := .inl (.inr j)) q; simp at this
  have as : ∀ i j, a i ≠ s j := fun i j q => by have := T.L1 (a₁ := .inl (.inl i)) (a₂ := .inr (.inl j)) q; simp at this
  have bs : ∀ i j, b i ≠ s j := fun i j q => by have := T.L1 (a₁ := .inl (.inr i)) (a₂ := .inr (.inl j)) q; simp at this
  refine ⟨t, c, φ, ⟨h1, h2, h3, h4, h5, fun i hi => absurd hi (Finset.notMem_empty i)⟩, e, ?_⟩
  rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.finite_range s)]
  · have n1 : a (t - 1) ≠ a t := fun q => one_ne (by omega) t (ia q)
    have n2 : b (c - 1) ≠ b c := fun q => one_ne (by omega) c (ib q)
    rw [Set.ncard_insert_of_notMem (by simp [n1, ab]), Set.ncard_insert_of_notMem (by simp [ab]), Set.ncard_pair n2, ← Set.image_univ, Set.ncard_image_of_injective _ is, Set.ncard_univ, Nat.card_fin]; omega
  · rw [Set.disjoint_left]
    rintro _ (rfl | rfl | rfl | rfl) ⟨i, q⟩
    exacts [as _ _ q.symm, as _ _ q.symm, bs _ _ q.symm, bs _ _ q.symm]

/-- (L8), last words: a facet with exactly `d` vertices is a simplex, that is, its vertex vectors are linearly independent. -/
theorem IsHostFamily.simplex {ν I U K : Type} [Fintype I] [Fintype U] [Fintype K] {S : Set (ν → ℝ)} {d : ℕ} {h : S → Fin (d + 1) → ℝ} {p : S → I → Fin (d + 1) → ℝ} {x : S → U → Fin (d + 1) → ℝ} {q : S → K → Fin (d + 1) → ℝ}
    {Z : Option I ⊕ K → U → Prop} (T : IsHostFamily d h p x q Z) {φ : Option I ⊕ K} (hφ : {u | Z φ u}.ncard = d) (y : S) : LinearIndependent ℝ fun u : {u | Z φ u} => x y u.1 := by
  classical
  have P := cone_pol.1 (T.cone y)
  let L : EV (d + 1) →ₗ[ℝ] ({u | Z φ u} → ℝ) := LinearMap.pi fun u => form (x y u.1)
  have kL : finrank ℝ (LinearMap.ker L) ≤ 1 := by
    refine (Submodule.finrank_mono (show LinearMap.ker L ≤ ℝ ∙ facetForms (h y) (p y) (q y) φ from fun z hz => ?_)).trans ((finrank_span_le_card _).trans (by simp))
    obtain ⟨t, ht⟩ := P.kf φ z fun u hu => by rw [dotProduct_comm]; exact congrFun hz ⟨u, (T.table y φ u).1 hu⟩
    exact Submodule.mem_span_singleton.2 ⟨t, ht.symm⟩
  have sur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have r := L.finrank_range_add_finrank_ker
    have r2 := Submodule.finrank_le (LinearMap.range L)
    have cd : Fintype.card {u | Z φ u} = d := by rw [← hφ, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [finrank_fin_fun] at r
    rw [finrank_pi, cd] at r2 ⊢
    omega
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  obtain ⟨z, hz⟩ := sur (Pi.single u 1)
  have := congrArg (· ⬝ᵥ z) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at this
  have e : ∀ v : {u | Z φ u}, x y v.1 ⬝ᵥ z = if v = u then 1 else 0 := fun v => (congrFun hz v).trans (by simp [Pi.single_apply])
  simpa only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using this

/-- Proposition A.2 is not empty: for each `d = r + 4` there is a star with hosts of every large size. -/
theorem exists_large (r : ℕ) : ∃ (h : Fin (r + 3 + 2) → ℝ) (p : Fin (r + 4) → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p := by
  obtain ⟨p, hp⟩ := PL.HostP.strat_ex r
  exact ⟨_, p, large_of_strat hp⟩

end MarkedFacets.LargeLayouts
