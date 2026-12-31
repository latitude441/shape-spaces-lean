/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.RemarkTetrahedral
public import NamelessShapes.ShortProofs.OrbitQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. Regular maps. Let f = (p_j/q_j) be regular on the basic set S. Then f is continuous, and its graph is the set of the (y, w) with y in S and w_j q_j(y) = p_j(y). So it is basic, and no map e is needed. A polynomial is regular with the denominator 1.
2. The square root. The graph of y -> sqrt(y) over {y > 0} is {(y, w) : w^2 = y, w > 0}.
3. Polynomial actions. By 1 an action by polynomial maps is an action by basic maps. A group with fewer than d elements is isomorphic to a subgroup of O(d-1). So Theorem C applies.
4. A point. The set R^0 is a basic set with one point, and G acts on it trivially and by basic maps. Theorem C gives P with Aut(P) = G and a shape space with one point. So all realizations are projectively equivalent, and P is projectively unique.
5. After Lemma 2.2. The inverse of iota is regular, and a composition of regular functions is regular. Let p be a polynomial with coefficients in Q(kappa_1). As kappa_1 is algebraic, each coefficient is r(kappa_1) for a rational polynomial r in one variable. Put the coordinate x_j, which is kappa_1 on T, in the place of kappa_1.
   The group permutes the coordinates, so it does not change the sum of their squares.

=== FIDELITY
Printed (abstract): "Every action of a finite group by polynomial maps with rational coefficients on one of the above solution sets is, up to homeomorphism, the action of the automorphism group of some polytope on its realization space."
Lean: `polynomial_action`, for each d >= 4 with |G| < d and each number N of vertices. S is a non-empty basic set. "Is, up to homeomorphism, the action" is: a homeomorphism from the shape space with names to S that takes the action of Aut(P) to the action of G.
Printed (Section 1.3): "polynomial maps with rational coefficients are examples". Lean: `polynomial_isBasicMap`.
Printed (Section 2.2): "Regular maps are basic. So is y -> sqrt y on {y>0}." Lean: `regular_isBasicMap`, `sqrt_isBasicMap`.
Printed (after Theorem C): "The action need not be faithful: with the trivial action on a point we get a polytope whose realizations are all projectively equivalent and whose group is G."
Lean: `trivial_action_on_a_point`, for each d >= 4 and G isomorphic to a subgroup of O(d-1), as in Theorem C. Projectively equivalent is with the names; this gives projectively unique in the sense of `ProjectivelyUnique` too.
Printed (after Lemma 2.2): "A regular function f on S becomes the regular function f o iota^(-1) on S^. A polynomial with coefficients in the field Q(kappa_1) is on S^ equal to a polynomial with rational coefficients, because kappa_1 is a coordinate."
Printed (Section 3.2): "|gy|=|y| (g in G, y in S), and polynomials with coefficients in K are regular on S."
Lean: `model_with_functions` states Lemma 2.2 again with these clauses for the same S^ and iota. The norm clause is written with squares and holds for all x in R^n.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `polynomial_action` STRONGER: for each d >= 4 with |G| < d and each N; the print says that one polytope exists. `polynomial_isBasicMap` SAME. `trivial_action_on_a_point` STRONGER: for each N, and unique also for isomorphisms that change the names.
`regular_isBasicMap` SAME. `sqrt_isBasicMap` SAME. `model_with_functions` SAME.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge NamelessShapes.Solution MvPolynomial

/-! ## Examples of basic maps -/

/-- **Section 2.2.** Regular maps on a basic set are basic. -/
theorem regular_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : IsBasic S) {f : S → μ → ℝ} (hf : ∀ j, Challenge.IsRegular fun y => f y j) : IsBasicMap f :=
  Short4.A.reg_basic hS hf

/-- **Section 1.3.** Polynomial maps with rational coefficients, on a basic set, are basic. -/
theorem polynomial_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : IsBasic S) (p : μ → MvPolynomial ν ℚ) :
    IsBasicMap fun (y : S) j => aeval (y : ν → ℝ) (p j) :=
  regular_isBasicMap hS fun j => ⟨p j, 1, fun y => by simp⟩

/-- The set `{y > 0}` of the real line. -/
def positive : Set (Fin 1 → ℝ) := {y | 0 < y 0}

theorem positive_isBasic : IsBasic positive := ⟨∅, {X 0}, by ext y; simp [positive]⟩

/-- **Section 2.2.** The map `y ↦ √y` on `{y > 0}` is basic. -/
theorem sqrt_isBasicMap : IsBasicMap fun (y : positive) (_ : Fin 1) => √((y : Fin 1 → ℝ) 0) := by
  refine ⟨continuous_pi fun _ => Real.continuous_sqrt.comp ((continuous_apply 0).comp continuous_subtype_val), Empty, inferInstance, fun _ => Empty.elim, continuous_const,
    {X (.inr (.inr 0)) ^ 2 - X (.inl 0)}, {X (.inr (.inr 0))}, ?_⟩
  ext x
  simp only [Set.mem_range, Finset.mem_singleton, forall_eq, Set.mem_setOf_eq, map_sub, map_pow, aeval_X]
  constructor
  · rintro ⟨y, rfl⟩
    have h : 0 < (y : Fin 1 → ℝ) 0 := y.2
    exact ⟨sub_eq_zero.2 (Real.sq_sqrt h.le), Real.sqrt_pos.2 h⟩
  · rintro ⟨h1, h2⟩
    have h1 := sub_eq_zero.1 h1
    refine ⟨⟨fun i => x (.inl i), show 0 < x (.inl 0) by rw [← h1]; positivity⟩, funext fun i => ?_⟩
    rcases i with i | i | i
    · rfl
    · exact i.elim
    · obtain rfl := Subsingleton.elim i 0
      show √(x (.inl 0)) = _
      rw [← h1, Real.sqrt_sq h2.le]

/-! ## A sentence of the abstract: actions of finite groups -/

/-- `G` acts on `S` by polynomial maps with rational coefficients. -/
def ActsByPolynomials (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] : Prop :=
  ∀ g : G, ∃ p : ν → MvPolynomial ν ℚ, ∀ (y : S) i, ((g • y : S) : ν → ℝ) i = aeval (y : ν → ℝ) (p i)

theorem ActsByPolynomials.basic {G : Type} [Group G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hS : IsBasic S) (h : ActsByPolynomials G S) : ActsByBasicMaps G S := fun g => by
  obtain ⟨p, hp⟩ := h g
  have e : (fun y : S => ((g • y : S) : ν → ℝ)) = fun (y : S) i => aeval (y : ν → ℝ) (p i) := funext fun y => funext fun i => hp y i
  rw [e]; exact polynomial_isBasicMap hS p

/-- **Abstract, actions of finite groups.** Let a finite group `G` act on a non-empty basic set `S` by polynomial maps with rational coefficients. For each `d ≥ 4` with `|G| < d` and each `N` there are a
`d`-polytope with more than `N` vertices, an isomorphism `s` from `G` to the group of the automorphisms of its face lattice, and a homeomorphism `Θ` from its shape space with names to `S` with `Θ(s(g) c) = g Θ(c)`. -/
theorem polynomial_action {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hG : ActsByPolynomials G S)
    (d : ℕ) (hd : 4 ≤ d) (hGd : Nat.card G < d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w) := by
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, h3, -⟩ := theorem_C.1 d hd G (theorem_C.2 d G hGd) ν S hS hn (hG.basic hS) N
  exact ⟨V, fV, v, s, Θ, h1, h2, h3⟩

/-! ## Theorem C over a point -/

/-- **After Theorem C.** Let `d ≥ 4` and let `G` be a finite group that is isomorphic to a subgroup of `O(d-1)`. The trivial action of `G` on a point gives, for each `N`, a `d`-polytope with more than `N` vertices
whose group of automorphisms is `G` and whose realizations are all projectively equivalent, with their names; so it is projectively unique. -/
theorem trivial_action_on_a_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (hG : ∃ ρ : G →* O (d - 1), Function.Injective ρ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (G ≃* Aut v) ∧ (∀ w w' : Realization v, IsProjIso w.1 w'.1 (Equiv.refl V)) ∧ ProjectivelyUnique v := by
  let S : Set (Fin 0 → ℝ) := Set.univ
  let _ : MulAction G S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hS : IsBasic S := ⟨∅, ∅, by ext x; simp [S]⟩
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, -, -⟩ := theorem_C.1 d hd G hG (Fin 0) S hS ⟨0, trivial⟩ (ActsByPolynomials.basic hS fun g => ⟨fun i => i.elim0, fun _ i => i.elim0⟩) N
  have sub : Subsingleton (ShapeSpace v) := ⟨fun a b => Θ.injective (Subsingleton.elim _ _)⟩
  exact ⟨V, fV, v, h1, h2, ⟨s⟩, fun w w' => cls_eq.1 (Subsingleton.elim _ _), unique_of_one_class h2 sub⟩

/-! ## The text after Lemma 2.2 -/

/-- **Lemma 2.2 with the text after it, and the equation (3.2) with the text after it.** The space `T` is `Ŝ`. (1) to (5) are Lemma 2.2. (6) For a regular function `f` on `S` the function `f ∘ ι⁻¹` is regular on `T`.
(7) A polynomial with coefficients in `ℚ(κ₁)` is on `T` equal to a polynomial with rational coefficients. (8) `|g x| = |x|` for `x` in `T`. -/
theorem model_with_functions {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hG : ActsByBasicMaps G S) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : S ≃ₜ T), IsBasic T ∧ IsClosed T ∧ (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ ((∀ k : ν, Challenge.IsRegular fun x : T => (ι.symm x).1 k) ∧ ∃ j, ∀ x ∈ T, x j = κ₁) ∧
      (∀ f : S → ℝ, Challenge.IsRegular f → Challenge.IsRegular fun x : T => f (ι.symm x)) ∧
      (∀ p : MvPolynomial (Fin n) ℝ, (∀ m, p.coeff m ∈ IntermediateField.adjoin ℚ {κ₁}) → ∃ q : MvPolynomial (Fin n) ℚ, ∀ x ∈ T, eval x p = aeval x q) ∧
      ∀ (g : G) (x : Fin n → ℝ), ∑ i, x ((π g).symm i) ^ 2 = ∑ i, x i ^ 2 := by
  obtain ⟨n, T, π, ι, h1, h2, h3, h4, h5, j, hj⟩ := NamelessShapes.lem_model (S := S) hG κ₁ hκ
  refine ⟨n, T, π, ι, h1, h2, h3, h4, ⟨h5, j, hj⟩, fun f hf => PT4.G.Reg.comp' (co' := (Subtype.val : S → ν → ℝ)) (m := fun x : T => ι.symm x) h5 hf, fun p hp => ?_, fun g x => Equiv.sum_comp (π g).symm fun i => x i ^ 2⟩
  have hc : ∀ m, ∃ r : Polynomial ℚ, Polynomial.aeval κ₁ r = p.coeff m := fun m => by
    have h := hp m
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hκ, Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  choose r hr using hc
  refine ⟨∑ m ∈ p.support, Polynomial.aeval (X j) (r m) * monomial m 1, fun x hx => ?_⟩
  rw [map_sum, eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← hr m, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  congr 1
  rw [← Polynomial.aeval_algHom_apply, aeval_X, hj x hx]

end NamelessShapes.Remarks
