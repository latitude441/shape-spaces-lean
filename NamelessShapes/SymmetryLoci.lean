/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionFreeGroups
public import NamelessShapes.ShortProofs.WeakSystems

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Prescribed loci of symmetric classes

=== HAND PROOF
Let `X = {f = 0, h > 0, g_1 ≥ 0, …, g_k ≥ 0}`. Let `S` be the set of the `(x, t)` with `x ∈ X` and `t_j² = g_j(x)`. It is a basic set, and `{1, -1}^k` acts by signs on `t`. The map `(x, t) ↦ x` is onto and proper, and its fibres are the orbits; so it gives a homeomorphism `S/{1,-1}^k ≅ X`. The group `{1,-1}^k` is a subgroup of `O(k)`, and `k ≤ d - 1`; so Theorem C
and Theorem D give a `d`-polytope `P` with `Aut(P) = {1,-1}^k` and `M(P) ≅ S`. The stabilizer of `(x, t)` is the set of the `u` with `u_j t_j = t_j` for all `j`, that is `g_j(x) = t_j² = 0` for each `j` with `u_j = -1`.

=== FIDELITY
`X` is the set of all real solutions of finitely many equations, `k` weak inequalities `g_j ≥ 0` and finitely many strict inequalities with rational coefficients, not empty; `d ≥ max(4, k + 1)`. There is a `d`-polytope with more than `N` vertices, an isomorphism of `{1,-1}^k` to `Aut(P)`, and a homeomorphism `M_0(P) ≅ X`, such that for each class over `x` the
group of the automorphisms that are projective symmetries of it is `{u : g_j(x) = 0 for each j with u_j = -1}`. The realizations `W` carry these symmetries as isometries.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `symmetry_loci` WEAKER: missing: that EACH class with names contains a realization on which its stabilizer acts by isometries; the theorem gives one realization for each point of `X`. All else is the same.
-/


open Set Topology MvPolynomial

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

section
open PT4.Cor

/-- the quotient by the signs, with its formula -/
theorem sign_quotient_formula {n k : ℕ} (E : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (P : Finset (MvPolynomial (Fin n) ℚ)) :
    let _ := flip E g P; ∃ h : OrbitSpace (Fin k → ℤˣ) (Rt E g P) ≃ₜ Sol E g P, ∀ y : Rt E g P, (h (Quot.mk _ y)).1 = fun i => y.1 (.inl i) := by
  let _ := flip E g P
  have s2 : ∀ (u : Fin k → ℤˣ) (y : Rt E g P) j, (u • y).1 (.inr j) = ((u j : ℤ) : ℝ) * y.1 (.inr j) := fun _ _ _ => rfl
  let p : Rt E g P → Sol E g P := fun y => ⟨fun i => y.1 (.inl i), y.2.1, fun j => by rw [← y.2.2.2 j]; exact sq_nonneg _, y.2.2.1⟩
  have cp : Continuous p := Continuous.subtype_mk (continuous_pi fun i => (continuous_apply (A := fun _ => ℝ) (Sum.inl i)).comp continuous_subtype_val) _
  let r : Sol E g P → Rt E g P := fun x => ⟨Sum.elim x.1 fun j => √(aeval x.1 (g j)), x.2.1, x.2.2.2, fun j => Real.sq_sqrt (x.2.2.1 j)⟩
  have cr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases i with i | j
    · exact (continuous_apply i).comp continuous_subtype_val
    · have h1 : Continuous fun x : Fin n → ℝ => aeval x (g j) := by
        simp only [aeval_def, eval₂_eq_eval_map]; exact MvPolynomial.continuous_eval _
      exact Real.continuous_sqrt.comp (h1.comp continuous_subtype_val)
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
  let f : OrbitSpace (Fin k → ℤˣ) (Rt E g P) → Sol E g P := Quot.lift p fun y y' => by rintro ⟨u, rfl⟩; rfl
  refine ⟨⟨⟨f, fun x => Quot.mk _ (r x), fun o => ?_, fun x => rfl⟩, continuous_quot_lift _ cp, continuous_quot_mk.comp cr⟩, fun y => rfl⟩
  obtain ⟨y, rfl⟩ := Quot.exists_rep o
  exact (Quot.sound (rp y)).symm

end

/-- **Prescribed symmetry loci.** Let `X ≠ ∅` be given by equations `f = 0`, inequalities `h > 0` and `k` inequalities `g_j ≥ 0` with rational coefficients, and let `d ≥ max(4, k+1)`. For each `N` there are a `d`-polytope `P` with more than
`N` vertices, an isomorphism `s` from `{±1}^k` to `Aut(P)` and a homeomorphism `Φ` from the shape space without names to `X` such that `s(u)` fixes a class over the point `x` if and only if `g_j(x) = 0` for all `j` with `u_j = -1`.
Over each `x` there is a realization on which exactly these automorphisms are induced by isometries of `ℝ^d`. -/
theorem symmetry_loci (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
    (hX : X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h}) (hn : X.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ (w : Realization v) (u : Fin k → ℤˣ), (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ ∀ j, u j ≠ 1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
      ∀ x : X, ∃ w : Realization v, Φ (cls₀ w) = x ∧ ∀ u : Fin k → ℤˣ, (∃ r : O d, ∀ a, r (point (w.1 a)) = point (w.1 ((s u : Equiv.Perm V) a))) ↔ ∀ j, u j ≠ 1 → aeval x.1 (g j) = 0 := by
  have hX : X = PT4.Cor.Sol E g P := hX
  subst hX
  let _ := PT4.Cor.flip E g P
  obtain ⟨h, hh⟩ := sign_quotient_formula E g P
  have hne : (PT4.Cor.Rt E g P).Nonempty := by
    obtain ⟨o, -⟩ := h.surjective ⟨_, hn.some_mem⟩
    exact ⟨_, (Quot.exists_rep o).choose.2⟩
  have hb : ActsByBasicMaps (Fin k → ℤˣ) (PT4.Cor.Rt E g P) := fun u =>
    PT4.Cor.poly_basic (PT4.Cor.Rt_basic E g P) (Sum.elim (fun i => X (.inl i)) fun j => C ((u j : ℤ) : ℚ) * X (.inr j)) fun y i => by
      rcases i with i | j
      · simp; rfl
      · simp; rfl
  have nr : ∀ u, ¬ IsReflection (((PT4.Cor.sg d).comp (Short4.A.dg k d)) u) := fun u => Short4.A.sg_noref (Short4.A.dg_prod ((le_max_right _ _).trans hd) u)
  obtain ⟨V, fV, v, s, Θ, W, h1, h2, h3⟩ := theorem_D_no_marks ((le_max_left _ _).trans hd) ((PT4.Cor.sg d).comp (Short4.A.dg k d))
    ((PT4.Cor.sg_inj _).comp (Short4.A.dg_inj (by have := (le_max_right _ _).trans hd; omega))) (PT4.Cor.Rt E g P) (PT4.Cor.Rt_basic E g P) hne hb (fun u hu => absurd hu (nr u)) N
  obtain ⟨Θ₀, h4⟩ := orbit_homeo s Θ h3.equivariant
  -- the stabilizers in S
  have stab : ∀ (y : PT4.Cor.Rt E g P) (u : Fin k → ℤˣ), u • y = y ↔ ∀ j, u j ≠ 1 → aeval (h (Quot.mk _ y)).1 (g j) = 0 := fun y u => by
    rw [hh]
    have s2 : ∀ j, (u • y).1 (.inr j) = ((u j : ℤ) : ℝ) * y.1 (.inr j) := fun _ => rfl
    constructor
    · intro e j hj
      have h1 := s2 j
      rw [e, (Int.units_eq_one_or (u j)).resolve_left hj] at h1
      have h2 : y.1 (.inr j) = 0 := by push_cast at h1; linarith
      rw [← y.2.2.2 j, h2]; ring
    · intro H
      refine Subtype.ext (funext fun i => ?_)
      rcases i with i | j
      · rfl
      · rw [s2]
        by_cases hj : u j = 1
        · rw [hj]; simp
        · have h1 := H j hj
          rw [← y.2.2.2 j] at h1
          rw [pow_eq_zero_iff two_ne_zero |>.1 h1, mul_zero]
  have key : ∀ (w : Realization v) (u : Fin k → ℤˣ), (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ u • Θ (cls w) = Θ (cls w) := fun w u => by
    constructor
    · intro H
      obtain ⟨w', hw', -⟩ := exists_renamed (s u) w
      rw [← h3.equivariant u w w' hw', H w' hw']
    · intro e w' hw'
      exact Θ.injective ((h3.equivariant u w w' hw').trans e)
  have val : ∀ w : Realization v, (Θ₀.trans h) (cls₀ w) = h (Quot.mk _ (Θ (cls w))) := fun w => congrArg h (h4 w)
  refine ⟨V, fV, v, s, Θ₀.trans h, h1, h2, fun w u => ?_, fun x => ?_⟩
  · rw [key, stab, val]
  · obtain ⟨o, ho⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := Quot.exists_rep o
    have e : Θ (cls (W y)) = y := (congrArg Θ (h3.inClass y)).trans (Θ.apply_symm_apply y)
    refine ⟨W y, by rw [val, e]; exact ho, fun u => ?_⟩
    rw [← ho, ← stab]
    constructor
    · rintro ⟨r, hr⟩
      have c := corollary_1_2 (Fin k → ℤˣ) d _ _ V v s Θ W h3 y r.toLinearEquiv.toLinearMap.toAffineMap
      obtain ⟨u', h5, h6⟩ := c.1 (by
        ext z; constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (hr a).symm⟩
        · rintro ⟨a, rfl⟩
          exact ⟨_, ⟨(s u : Equiv.Perm V).symm a, rfl⟩, (hr _).trans (by rw [Equiv.apply_symm_apply])⟩)
      have h7 : (s u : Equiv.Perm V) = (s u' : Equiv.Perm V) := Equiv.ext fun a => (W y).2.1.2.injective (by
        have h8 := h3.isometry u' y a
        rw [h5] at h8
        exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective ((hr a).symm.trans ((h6 _).trans h8)))
      rw [s.injective (Subtype.ext h7)]; exact h5
    · intro e2
      exact ⟨_, fun a => (h3.isometry u y a).trans (by rw [e2])⟩

end NamelessShapes.Reflections
