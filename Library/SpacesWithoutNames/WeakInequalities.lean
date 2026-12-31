/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.EveryGroupActionOccurs.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem A (i).

Let R be the set of the pairs (x, z), z in R^k, such that x satisfies the equations and strict inequalities and z_j^2 = g_j(x) for all j. It is a basic set. The group of the sign vectors u of length k acts by z_j -> u_j z_j. These maps are polynomial. The group is isomorphic to a group of diagonal matrices of size d - 1 >= k. Theorem C gives a polytope whose space of the classes without names is R modulo the signs. The map (x, z) -> x gives a continuous map from this quotient to X. Its inverse takes x to the orbit of (x, sqrt g_1(x), .., sqrt g_k(x)). It is continuous, because the root is continuous, and it is the inverse, because sqrt(z_j^2) = |z_j|, which is z_j up to a sign.

=== STATEMENTS
* weak_systems : Theorem A (i): let X be the set of the solutions in R^n of finitely many equations f = 0, k inequalities g_j >= 0 and finitely many inequalities h > 0, all polynomials with rational coefficients, and let X not be empty. For d >= 4, d >= k + 1 and each N there is a d-polytope with more than N vertices whose space of the classes without names is homeomorphic to X.
* flip_orb : The set of the pairs (x, z) above, modulo the changes of the signs of the z_j, is homeomorphic to X.
-/

/-! # Spaces without names: weak inequalities

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Syd (Ed usq)

/-! ## 1. Signs -/
/-- the signs as diagonal matrices -/
noncomputable def sg (n : ℕ) : (Fin n → ℤˣ) →* (Ed n ≃ₗᵢ[ℝ] Ed n) where
  toFun u :=
    { toFun := fun x => WithLp.toLp 2 fun i => ((u i : ℤ) : ℝ) * x i
      invFun := fun x => WithLp.toLp 2 fun i => ((u i : ℤ) : ℝ) * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm]
      left_inv := fun x => by ext i; simp [← mul_assoc, ← pow_two, usq]
      right_inv := fun x => by ext i; simp [← mul_assoc, ← pow_two, usq]
      norm_map' := fun x => by
        have h : ‖(WithLp.toLp 2 fun i => ((u i : ℤ) : ℝ) * x i : Ed n)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, usq, one_mul]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h }
  map_one' := by ext x i; show ((((1 : ℤˣ) : ℤ)) : ℝ) * x i = x i; simp
  map_mul' u w := by ext x i; show ((((u i * w i : ℤˣ) : ℤ)) : ℝ) * x i = ((u i : ℤ) : ℝ) * (((w i : ℤ) : ℝ) * x i); push_cast; ring

theorem sg_inj (n : ℕ) : Function.Injective (sg n) := fun u w h => funext fun i => by
  have h1 : sg n u (EuclideanSpace.single i 1) = sg n w (EuclideanSpace.single i 1) := by rw [h]
  have h2 : ((u i : ℤ) : ℝ) * (EuclideanSpace.single i (1 : ℝ) : Ed n) i = ((w i : ℤ) : ℝ) * (EuclideanSpace.single i (1 : ℝ) : Ed n) i := congrArg (fun x : Ed n => x i) h1
  have h3 : (EuclideanSpace.single i (1 : ℝ) : Ed n) i = 1 := by simp
  rw [h3, mul_one, mul_one] at h2
  exact Units.ext (by exact_mod_cast h2)

/-- k signs in n places, k <= n -/
def fill (k n : ℕ) : (Fin k → ℤˣ) →* (Fin n → ℤˣ) where
  toFun u i := if h : i.1 < k then u ⟨i, h⟩ else 1
  map_one' := by ext i; by_cases h : i.1 < k <;> simp [h]
  map_mul' u w := by ext i; by_cases h : i.1 < k <;> simp [h]

theorem fill_inj {k n : ℕ} (h : k ≤ n) : Function.Injective (fill k n) := fun u w e => funext fun i => by
  have h1 := congrFun e ⟨i.1, by omega⟩
  simpa [fill] using h1

/-! ## 2. Polynomial maps are basic -/
theorem poly_basic {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : Basic S) (p : μ → MvPolynomial ν ℚ) {f : S → μ → ℝ} (hf : ∀ y j, f y j = aeval y.1 (p j)) : PT4.Equi.BasicMap f := by
  refine ⟨continuous_pi fun j => ?_, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  · simp only [hf]
    have h1 : Continuous fun x : ν → ℝ => aeval x (p j) := by
      simp only [aeval_def, eval₂_eq_eval_map]; exact MvPolynomial.continuous_eval _
    exact h1.comp continuous_subtype_val
  have q : ∀ j : μ, Basic {x : ν ⊕ (PEmpty ⊕ μ) → ℝ | x (.inr (.inr j)) = aeval (fun i => x (.inl i)) (p j)} := fun j =>
    ⟨{X (.inr (.inr j)) - rename .inl (p j)}, ∅, by ext x; simp [sub_eq_zero, aeval_rename, Function.comp_def]⟩
  refine (congrArg Basic ?_).mp (PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hS fun i => (.inl i : ν ⊕ (PEmpty ⊕ μ))) (PT4.Equi.Basic.iInter q))
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨_, h1⟩, funext fun i => ?_⟩
    rcases i with i | i | i
    · rfl
    · exact i.elim
    · exact (hf _ _).trans (h2 i).symm
  · rintro ⟨y, rfl⟩
    exact ⟨y.2, fun j => hf y j⟩

/-! ## 3. Corollary G1 -/
/-- the solutions of equations, k weak inequalities and strict inequalities over Q -/
def Sol {ν : Type} {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) : Set (ν → ℝ) :=
  {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h}

section

variable {ν : Type} {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ))

/-- the same with a square root of each g_j -/
def Rt : Set (ν ⊕ Fin k → ℝ) := {y | (∀ f ∈ E, aeval (fun i => y (.inl i)) f = 0) ∧ (∀ h ∈ P, 0 < aeval (fun i => y (.inl i)) h) ∧ ∀ j, y (.inr j) ^ 2 = aeval (fun i => y (.inl i)) (g j)}

theorem Rt_basic : Basic (Rt E g P) := by
  have h1 : Basic {x : ν → ℝ | (∀ f ∈ E, aeval x f = 0) ∧ ∀ h ∈ P, 0 < aeval x h} := ⟨E, P, rfl⟩
  have q : ∀ j : Fin k, Basic {y : ν ⊕ Fin k → ℝ | y (.inr j) ^ 2 = aeval (fun i => y (.inl i)) (g j)} := fun j =>
    ⟨{X (.inr j) ^ 2 - rename .inl (g j)}, ∅, by ext x; simp [sub_eq_zero, aeval_rename, Function.comp_def]⟩
  refine (congrArg Basic ?_).mp (PT4.Equi.Basic.inter (PT4.Equi.Basic.pull h1 fun i => (.inl i : ν ⊕ Fin k)) (PT4.Equi.Basic.iInter q))
  ext y
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- the signs change the roots -/
@[instance_reducible] noncomputable def flip : MulAction (Fin k → ℤˣ) (Rt E g P) where
  smul u y := ⟨Sum.elim (fun i => y.1 (.inl i)) fun j => ((u j : ℤ) : ℝ) * y.1 (.inr j), y.2.1, y.2.2.1, fun j => by
    show (((u j : ℤ) : ℝ) * y.1 (.inr j)) ^ 2 = _
    rw [mul_pow, usq, one_mul]; exact y.2.2.2 j⟩
  one_smul y := Subtype.ext (funext fun i => by
    rcases i with i | j
    · rfl
    · show ((((1 : ℤˣ) : ℤ)) : ℝ) * y.1 (.inr j) = _; simp)
  mul_smul u w y := Subtype.ext (funext fun i => by
    rcases i with i | j
    · rfl
    · show ((((u j * w j : ℤˣ) : ℤ)) : ℝ) * y.1 (.inr j) = ((u j : ℤ) : ℝ) * (((w j : ℤ) : ℝ) * y.1 (.inr j)); push_cast; ring)

/-- the quotient by the signs is the set with the weak inequalities -/
theorem flip_orb [Finite ν] : let _ := flip E g P; Nonempty (Orb (Fin k → ℤˣ) (Rt E g P) ≃ₜ Sol E g P) := by
  let _ := flip E g P
  have s1 : ∀ (u : Fin k → ℤˣ) (y : Rt E g P) i, (u • y).1 (.inl i) = y.1 (.inl i) := fun _ _ _ => rfl
  have s2 : ∀ (u : Fin k → ℤˣ) (y : Rt E g P) j, (u • y).1 (.inr j) = ((u j : ℤ) : ℝ) * y.1 (.inr j) := fun _ _ _ => rfl
  let p : Rt E g P → Sol E g P := fun y => ⟨fun i => y.1 (.inl i), y.2.1, fun j => by rw [← y.2.2.2 j]; exact sq_nonneg _, y.2.2.1⟩
  have c0 : ∀ i : ν, Continuous fun y : Rt E g P => y.1 (.inl i) := fun i => (continuous_apply (A := fun _ => ℝ) (Sum.inl i)).comp continuous_subtype_val
  have cp : Continuous p := Continuous.subtype_mk (continuous_pi c0) _
  let r : Sol E g P → Rt E g P := fun x => ⟨Sum.elim x.1 fun j => √(aeval x.1 (g j)), x.2.1, x.2.2.2, fun j => Real.sq_sqrt (x.2.2.1 j)⟩
  have cr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases i with i | j
    · exact (continuous_apply i).comp continuous_subtype_val
    · have h1 : Continuous fun x : ν → ℝ => aeval x (g j) := by
        simp only [aeval_def, eval₂_eq_eval_map]; exact MvPolynomial.continuous_eval _
      exact Real.continuous_sqrt.comp (h1.comp continuous_subtype_val)
  have pr : ∀ x, p (r x) = x := fun x => rfl
  have rp : ∀ y, ∃ u : Fin k → ℤˣ, u • y = r (p y) := by
    intro y
    refine ⟨fun j => if 0 ≤ y.1 (.inr j) then 1 else -1, Subtype.ext (funext fun i => ?_)⟩
    rcases i with i | j
    · rfl
    · rw [s2]
      show _ = √(aeval (fun i => y.1 (.inl i)) (g j))
      rw [← y.2.2.2 j, Real.sqrt_sq_eq_abs]
      by_cases h : 0 ≤ y.1 (.inr j)
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.1 h)]
  let f : Orb (Fin k → ℤˣ) (Rt E g P) → Sol E g P := Quot.lift p fun y y' => by rintro ⟨u, rfl⟩; rfl
  refine ⟨⟨⟨f, fun x => Quot.mk _ (r x), fun o => ?_, fun x => pr x⟩, continuous_quot_lift _ cp, continuous_quot_mk.comp cr⟩⟩
  obtain ⟨y, rfl⟩ := Quot.exists_rep o
  exact (Quot.sound (rp y)).symm

end

/-- G1 -/
def WeakSystems : Prop :=
  ∀ (d k : ℕ), 4 ≤ d → k + 1 ≤ d → ∀ (ν : Type) [Finite ν] (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)), (Sol E g P).Nonempty → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Sol E g P)

theorem weak_systems : WeakSystems := by
  intro d k hd hk ν _ E g P hn N
  let _ := flip E g P
  obtain ⟨h⟩ := flip_orb E g P
  have hne : (Rt E g P).Nonempty := by
    obtain ⟨o, -⟩ := h.surjective ⟨_, hn.some_mem⟩
    exact ⟨_, (Quot.exists_rep o).choose.2⟩
  have hb : ∀ u : Fin k → ℤˣ, PT4.Equi.BasicMap (S := Rt E g P) fun y => ((u • y : Rt E g P) : ν ⊕ Fin k → ℝ) := fun u =>
    poly_basic (Rt_basic E g P) (Sum.elim (fun i => X (.inl i)) fun j => C ((u j : ℤ) : ℚ) * X (.inr j)) fun y i => by
      rcases i with i | j
      · simp; rfl
      · simp; rfl
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, -, -⟩ := abstract_group d hd (Fin k → ℤˣ) ((sg (d - 1)).comp (fill k (d - 1))) ((sg_inj _).comp (fill_inj (by omega))) _ (Rt E g P) (Rt_basic E g P) hne hb N
  exact ⟨V, fV, v, h1, h2, ⟨Θ₀.trans h⟩⟩

end PT4.Cor
