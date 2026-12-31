/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SpacesWithoutNames.WeakInequalities

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem A (ii).

complex_sol. For a finite complex K on the names 1, .., m whose members have at most n + 1 elements and a subcomplex L, the set |K| - |L| is given by these conditions: the sum of the x_i is 1; the product of the x_i over F is 0 for each non-empty set F outside K; the elementary symmetric sums e_2(x), .., e_(n+1)(x) are >= 0; and the sum over the F in K outside L of the products of the x_i^2 is > 0. Let x satisfy them. The set F0 of the names with x_i not 0 is not empty and is in K, so it has at most n + 1 members, and e_j(x) = 0 for j > n + 1. For t > 0 the product of the x_i + t is the sum of the e_j(x) t^(m-j), which is positive, so no x_i is negative. Some F in K outside L is contained in F0. If F0 were in L, F would be in L. So x is in |K| - |L|. The other direction is clear.
complex_spaces. These are equations, one strict inequality and the n weak inequalities e_2 >= 0, .., e_(n+1) >= 0. Use the theorem on systems with n weak inequalities.

=== STATEMENTS
* complex_spaces : Theorem A (ii): for finite complexes L in K, with at most n + 1 elements in each member of K and with |K| not equal to |L|, for d >= 4 and d >= n + 1 and for each N there is a d-polytope with more than N vertices whose space of the classes without names is homeomorphic to |K| - |L|.
* complex_sol : For finite complexes L in K with at most n + 1 elements in each member of K the set |K| - |L| is the set of the solutions of the system above, with n weak inequalities.
* corollaries_G : The conjunction of the theorem on systems with weak inequalities and of complex_spaces.
-/

/-! # Spaces without names

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

/-! ## Corollary G2: finite complexes without a subcomplex -/
/-- a finite simplicial complex on the names ι -/
def Cx {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K

/-- the space of K -/
def Sp {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}

section

variable {ι : Type} [Fintype ι]

/-- the elementary symmetric sums of x -/
def el (x : ι → ℝ) (j : ℕ) : ℝ := ∑ t ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ t, x i

/-- if all elementary symmetric sums are >= 0, then all numbers are >= 0 -/
theorem nonneg_of_el {x : ι → ℝ} (h : ∀ j, 0 ≤ el x j) (i : ι) : 0 ≤ x i := by
  classical
  by_contra hi
  have ht : 0 < -x i := by linarith [not_le.1 hi]
  set t := -x i with ht'
  have h1 : ∏ a, (x a + t) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ht']; ring)
  have h2 : ∏ a, (x a + t) = ∑ m ∈ Finset.range (Fintype.card ι + 1), el x m * t ^ (Fintype.card ι - m) := by
    rw [Finset.prod_add, Finset.sum_powerset, Finset.card_univ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [el, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ T), (Finset.mem_powersetCard.1 hT).2, Finset.card_univ]
  have h3 : 0 < ∑ m ∈ Finset.range (Fintype.card ι + 1), el x m * t ^ (Fintype.card ι - m) := by
    refine Finset.sum_pos' (fun m _ => mul_nonneg (h m) (pow_nonneg ht.le _)) ⟨0, by simp, ?_⟩
    have : el x 0 = 1 := by simp [el]
    rw [this, one_mul]; exact pow_pos ht _
  rw [← h2, h1] at h3
  exact lt_irrefl _ h3

variable (K L : Set (Finset ι)) (n : ℕ)

open Classical in
/-- the equations: the sum is 1, and the product over each set outside K is 0 -/
noncomputable def cE : Finset (MvPolynomial ι ℚ) := insert (∑ i, X i - 1) ((Finset.univ.filter fun F : Finset ι => F.Nonempty ∧ F ∉ K).image fun F => ∏ i ∈ F, X i)

/-- the n weak inequalities -/
noncomputable def cg (j : Fin n) : MvPolynomial ι ℚ := ∑ t ∈ Finset.powersetCard (j.1 + 2) Finset.univ, ∏ i ∈ t, X i

open Classical in
/-- the strict inequality -/
noncomputable def cP : Finset (MvPolynomial ι ℚ) := {∑ F ∈ Finset.univ.filter fun F : Finset ι => F ∈ K ∧ F ∉ L, ∏ i ∈ F, X i ^ 2}

/-- |K| - |L| is given by equations, n weak inequalities and one strict inequality, n = dim K -/
theorem complex_sol (hK : Cx K) (hL : Cx L) (hdim : ∀ F ∈ K, F.card ≤ n + 1) : Sol (cE K) (cg n) (cP K L) = Sp K \ Sp L := by
  classical
  ext x
  have e1 : (∀ f ∈ cE K, aeval x f = 0) ↔ ∑ i, x i = 1 ∧ ∀ F : Finset ι, F.Nonempty → F ∉ K → ∏ i ∈ F, x i = 0 := by
    simp only [cE, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, forall_eq_or_imp, map_sub, map_sum, map_one, aeval_X, sub_eq_zero]
    refine and_congr_right fun _ => ⟨fun h F h1 h2 => ?_, ?_⟩
    · have h3 := h _ ⟨F, ⟨h1, h2⟩, rfl⟩
      simpa only [map_prod, aeval_X] using h3
    · rintro h _ ⟨F, ⟨h1, h2⟩, rfl⟩
      simpa only [map_prod, aeval_X] using h F h1 h2
  have e2 : ∀ j, aeval x (cg (ι := ι) n j) = el x (j.1 + 2) := fun j => by simp only [cg, el, map_sum, map_prod, aeval_X]
  have e3 : (∀ h ∈ cP K L, 0 < aeval x h) ↔ 0 < ∑ F ∈ Finset.univ.filter (fun F : Finset ι => F ∈ K ∧ F ∉ L), ∏ i ∈ F, x i ^ 2 := by
    simp only [cP, Finset.mem_singleton, forall_eq, map_sum, map_prod, map_pow, aeval_X]
  show (_ ∧ _ ∧ _) ↔ _
  rw [e1, e3]
  simp only [e2]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    let F0 : Finset ι := Finset.univ.filter fun i => x i ≠ 0
    have m0 : ∀ i, i ∈ F0 ↔ x i ≠ 0 := fun i => by simp [F0]
    have ne : F0.Nonempty := by
      by_contra he
      have : ∀ i, x i = 0 := fun i => by
        by_contra hi
        exact he ⟨i, (m0 i).2 hi⟩
      simp [this] at h1
    have k0 : F0 ∈ K := by
      by_contra hk
      exact Finset.prod_ne_zero_iff.2 (fun i hi => (m0 i).1 hi) (h2 F0 ne hk)
    have pos : ∀ i, 0 ≤ x i := nonneg_of_el fun j => by
      rcases j with _ | _ | j
      · simp [el]
      · have : el x 1 = ∑ i, x i := by simp [el, Finset.powersetCard_one]
        rw [zero_add, this, h1]; exact zero_le_one
      · by_cases hj : j < n
        · exact h3 ⟨j, hj⟩
        · refine le_of_eq (Finset.sum_eq_zero fun T hT => ?_).symm
          have hc := (Finset.mem_powersetCard.1 hT).2
          have : ¬ T ⊆ F0 := fun hs => by
            have := Finset.card_le_card hs
            have := hdim F0 k0
            omega
          obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 this
          exact Finset.prod_eq_zero hi (by simpa [m0] using hi')
    refine ⟨⟨pos, h1, F0, k0, m0⟩, ?_⟩
    rintro ⟨-, -, F, hF, hm⟩
    obtain ⟨F1, hF1, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4.ne'
    have hF1' := (Finset.mem_filter.1 hF1).2
    refine hF1'.2 ((hL F hF).2 F1 (fun i hi => (hm i).2 fun h0 => hp (Finset.prod_eq_zero hi (by rw [h0]; norm_num))) (hK F1 hF1'.1).1)
  · rintro ⟨⟨h1, h2, F, hF, hm⟩, h3⟩
    refine ⟨⟨h2, fun F' ne hn => ?_⟩, fun j => Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => h1 i, ?_⟩
    · by_contra hp
      exact hn ((hK F hF).2 F' (fun i hi => (hm i).2 (Finset.prod_ne_zero_iff.1 hp i hi)) ne)
    · have nL : F ∉ L := fun h => h3 ⟨h1, h2, F, h, hm⟩
      refine Finset.sum_pos' (fun T _ => Finset.prod_nonneg fun i _ => sq_nonneg _) ⟨F, by simp [hF, nL], ?_⟩
      exact Finset.prod_pos fun i hi => by have := (hm i).1 hi; positivity

end

/-- G2 -/
def ComplexSpaces : Prop :=
  ∀ (d n : ℕ), 4 ≤ d → n + 1 ≤ d → ∀ (ι : Type) [Fintype ι] (K L : Set (Finset ι)), Cx K → Cx L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → (Sp K \ Sp L).Nonempty → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (Sp K \ Sp L : Set (ι → ℝ)))

theorem complex_spaces : ComplexSpaces := by
  intro d n hd hk ι _ K L hK hL _ hdim hn N
  rw [← complex_sol K L n hK hL hdim] at hn ⊢
  exact weak_systems d n hd hk ι _ _ _ hn N

/-- G1 AND G2 -/
theorem corollaries_G : WeakSystems ∧ ComplexSpaces := ⟨weak_systems, complex_spaces⟩

end PT4.Cor
