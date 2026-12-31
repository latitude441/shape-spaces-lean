/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.End

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

From the strong form to Theorem A, for every d >= 4; and the facets of P(C) as points of Q(C).

`alg_facet_form`: let R be a facet of a polytope G with coordinates in AA, the real algebraic numbers, and f a form for it. The forms that are 0 at R are the multiples of f (rank). Scale f so that one coefficient is 1. Let rho : R -> AA be AA-linear with rho = 1 on AA (AA is a field). The equations f(1,G_i) = 0, i in R, are linear over AA in the coefficients of f, so the form with the coefficients rho(f_k) satisfies them too; one coefficient is rho(1) = 1, so it is not 0. It is a multiple c f, c /= 0; change the sign if c < 0.
`flat_flower`: put G into the hyperplane "last coordinate = 0" and extend these forms by the coefficient 0. This is a flower with algebraic data.
`theoremA_of_lock`: G is projectively equivalent to G' over AA. The strong form for the flat flower of G' gives v, e; `restr_of_lock` gives uniqueness and the restriction G' in every realization of every class; the map from G to G' carries it to G.

PROOF OF THEOREM A. G is projectively equivalent to a polytope over AA. Let F be its vertex vectors, in the hyperplane ker h of a space E of dimension d+1, and choose any g_R over AA. Theorem 4 gives P. In a realization P* the isomorphism Phi of (1.5) carries the facet T(q0) of P, that is J(F), to the facet of P* with the same names.

6. The form of a facet R of a polytope over AA can be taken over AA: scale one coefficient to 1 and apply an AA-linear map R -> AA that is 1 on AA. This gives a flower with algebraic data; `restr_of_lock` does the rest.

Notes on the statements. `facet_iff_point`: a form T on FF r with T(1) = 1 is the evaluation at the point y with the coordinates T(x), T(X), T(z), T(Z), T(s_j); T >= 0 on LL says that y is in Q(C), `Vtx` that it is a vertex. The hypothesis on 1 says that Q(C) is bounded; for the list LL it is not proved here (it is not used for Theorem A). No cited theorem.

=== STATEMENTS
* alg_facet_form : Each facet R of a d-polytope with algebraic coordinates has a linear form with algebraic coefficients that is >= 0 at the vertices and 0 exactly at those of R.
* flat_flower : Each (r+3)-polytope with algebraic coordinates, put into the hyperplane "last coordinate = 0", meets all hypotheses of the strong form, for some forms g_R.
* theoremA_of_lock : The strong form in the dimension r + 4 gives `TheoremA (r + 4)`.
* theoremADim_of_data : If `EndData` is not empty for each flower and each r >= 0, then `TheoremADim` holds, and `TheoremALock d` for all d >= 4.
* retract : a linear map ℝ → AA over AA that is the identity on AA
-/

/-! # Facet all dim: thm

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim

open Module

open PU6 (IsPolytope IsFace IsProjIso ProjectivelyUnique)

open PT4Fin (IsFacet)

open PT4.G (Cls Restr FaceAs cl)

/-! ## 1. A facet of a polytope with algebraic coordinates has an algebraic form -/
/-- the real algebraic numbers -/
noncomputable abbrev AA : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- a linear map ℝ → AA over AA that is the identity on AA -/
theorem retract : ∃ ρ : ℝ →ₗ[AA] AA, ∀ a : AA, ρ (a : ℝ) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap AA ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap AA ℝ).injective)
  exact ⟨g, fun a => LinearMap.congr_fun hg a⟩

/-- the form with given coefficients -/
noncomputable def formOf {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Dual ℝ (ℝ × (Fin d → ℝ)) :=
  b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, a k • (LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ))

theorem formOf_apply {d : ℕ} (b : ℝ) (a : Fin d → ℝ) (p : ℝ × (Fin d → ℝ)) : formOf b a p = b * p.1 + ∑ k, a k * p.2 k := by
  simp [formOf, LinearMap.sum_apply]

/-- each facet of a polytope with algebraic coordinates is the zero set of a form with algebraic coefficients, positive at the other vertices -/
theorem alg_facet_form {I : Type} [Fintype I] {d : ℕ} (G : I → Fin d → ℝ) (hG : IsPolytope G) (hA : ∀ i a, IsAlgebraic ℚ (G i a)) {R : Set I} (hR : IsFacet G R) :
    ∃ f : Dual ℝ (ℝ × (Fin d → ℝ)), AlgForm f ∧ ∀ i, 0 ≤ f (1, G i) ∧ (f (1, G i) = 0 ↔ i ∈ R) := by
  obtain ⟨hF, hr⟩ := (PT4Fin.isFacet_iff G hG R).1 hR
  obtain ⟨f0, p0, z0⟩ := (PT4Fin.face_iff G R).1 hF
  have z : ∀ i, f0 (1, G i) = 0 ↔ i ∈ R := fun i => by rw [z0]; exact Iff.rfl
  have n0 : f0 ≠ 0 := by
    rintro rfl
    exact hR.2.1 (Set.eq_univ_of_forall fun i => (z i).1 rfl)
  obtain ⟨ρ, hρ⟩ := retract
  -- one coefficient, divided out
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * f0 (1, 0) = 1 ∨ ∃ k, s * f0 (0, Pi.single k 1) = 1 := by
    by_cases h1 : f0 (1, 0) = 0
    · by_cases h2 : ∀ k, f0 (0, Pi.single k 1) = 0
      · exact absurd (LinearMap.ext fun p => by rw [show p = (p.1, p.2) from rfl, PU6.dual_coord, h1]; simp only [h2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, LinearMap.zero_apply]) n0
      · push Not at h2
        obtain ⟨k, hk⟩ := h2
        exact ⟨(f0 (0, Pi.single k 1))⁻¹, .inr ⟨k, inv_mul_cancel₀ hk⟩⟩
    · exact ⟨(f0 (1, 0))⁻¹, .inl (inv_mul_cancel₀ h1)⟩
  let f1 : Dual ℝ (ℝ × (Fin d → ℝ)) := formOf (ρ (s * f0 (1, 0)) : ℝ) fun k => (ρ (s * f0 (0, Pi.single k 1)) : ℝ)
  have hone : ((ρ (1 : ℝ) : AA) : ℝ) = 1 := by have := hρ 1; simpa using congrArg (Subtype.val) this
  have a1 : f1 (1, 0) = ρ (s * f0 (1, 0)) := by simp [f1, formOf_apply]
  have a2 : ∀ k, f1 (0, Pi.single k 1) = ρ (s * f0 (0, Pi.single k 1)) := fun k => by simp [f1, formOf_apply, Pi.single_apply]
  have alg : AlgForm f1 := ⟨by rw [a1]; exact mem_algebraicClosure_iff.1 (ρ _).2, fun k => by rw [a2]; exact mem_algebraicClosure_iff.1 (ρ _).2⟩
  have n1 : f1 ≠ 0 := by
    intro h
    rcases hs with h1 | ⟨k, h1⟩
    · rw [h, h1, hone] at a1; exact zero_ne_one a1
    · have := a2 k; rw [h, h1, hone] at this; exact zero_ne_one this
  have k1 : ∀ i ∈ R, f1 (1, G i) = 0 := by
    intro i hi
    let y : Fin d → AA := fun k => ⟨G i k, mem_algebraicClosure_iff.2 (hA i k)⟩
    have e0 : s * f0 (1, 0) + ∑ k, y k • (s * f0 (0, Pi.single k 1)) = 0 := by
      have := (z i).2 hi
      rw [PU6.dual_coord] at this
      have e : ∑ k, y k • (s * f0 (0, Pi.single k 1)) = s * ∑ k, f0 (0, Pi.single k 1) * G i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [Algebra.smul_def]; show G i k * _ = _; ring
      rw [e, ← mul_add]
      rw [one_mul] at this
      rw [this, mul_zero]
    have e1 := congrArg (fun t => ((ρ t : AA) : ℝ)) e0
    simp only [map_add, map_sum, map_smul, map_zero] at e1
    rw [formOf_apply]
    push_cast at e1
    rw [mul_one]
    refine Eq.trans ?_ e1
    congr 1
    exact Finset.sum_congr rfl fun k _ => by show _ * G i k = G i k * _; ring
  obtain ⟨c, hc⟩ := PT4Fin.form_unique _ hr f0 f1 n0 (PT4Fin.zero_on_span G R _ fun i hi => (z i).2 hi) (PT4Fin.zero_on_span G R _ k1)
  have c0 : c ≠ 0 := by rintro rfl; exact n1 (by rw [hc, zero_smul])
  have v : ∀ i, f1 (1, G i) = c * f0 (1, G i) := fun i => by rw [hc]; rfl
  rcases lt_or_gt_of_ne c0 with c1 | c1
  · refine ⟨-f1, ⟨alg.1.neg, fun k => (alg.2 k).neg⟩, fun i => ?_⟩
    have q : (-f1) (1, G i) = -c * f0 (1, G i) := by rw [LinearMap.neg_apply, v]; ring
    rw [q]
    exact ⟨mul_nonneg (by linarith) (p0 i), by rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 c0), z]⟩
  · refine ⟨f1, alg, fun i => ?_⟩
    rw [v]
    exact ⟨mul_nonneg c1.le (p0 i), by rw [mul_eq_zero, or_iff_right c0, z]⟩

section

variable (r : ℕ)

/-- (t,u) ↦ (t; u, 0) -/
noncomputable def flat : (ℝ × (Fin (r + 3) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)) where
  toFun p := (p.1, Fin.snoc (α := fun _ => ℝ) p.2 0)
  map_add' p q := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c p := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- (t; w) ↦ (t; w without the last coordinate) -/
noncomputable def drop : (ℝ × (Fin (r + 4) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 3) → ℝ)) where
  toFun p := (p.1, fun i => p.2 i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem drop_flat (p : ℝ × (Fin (r + 3) → ℝ)) : drop r (flat r p) = p := by
  refine Prod.ext rfl (funext fun i => ?_)
  show Fin.snoc (α := fun _ => ℝ) p.2 0 i.castSucc = _
  simp

/-- the last coordinate -/
noncomputable def lastF : Dual ℝ (ℝ × (Fin (r + 4) → ℝ)) := LinearMap.proj (Fin.last (r + 3)) ∘ₗ LinearMap.snd ℝ ℝ _

theorem lastF_flat (p : ℝ × (Fin (r + 3) → ℝ)) : lastF r (flat r p) = 0 := by
  show Fin.snoc (α := fun _ => ℝ) p.2 0 (Fin.last (r + 3)) = _
  simp

theorem alg_ite (P : Prop) [Decidable P] : IsAlgebraic ℚ (if P then (1 : ℝ) else 0) := by
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- (1.4): each polytope with algebraic coordinates has an algebraic flower -/
theorem flat_flower {I : Type} [Fintype I] (G : I → Fin (r + 3) → ℝ) (hG : IsPolytope G) (hA : ∀ i a, IsAlgebraic ℚ (G i a)) :
    ∃ g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ)), IsFlower r G (flat r) (lastF r) g := by
  classical
  have ex : ∀ R, ∃ f : Dual ℝ (ℝ × (Fin (r + 3) → ℝ)), IsFacet G R → AlgForm f ∧ ∀ i, 0 ≤ f (1, G i) ∧ (f (1, G i) = 0 ↔ i ∈ R) := fun R => by
    by_cases hR : IsFacet G R
    · obtain ⟨f, h⟩ := alg_facet_form G hG hA hR
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose f hf using ex
  refine ⟨fun R => f R ∘ₗ drop r, hG, hA, fun p q h => ?_, fun i => ⟨isAlgebraic_one, fun a => ?_⟩, fun h => ?_, ⟨?_, fun a => ?_⟩, lastF_flat r, fun R hR => ⟨⟨?_, fun a => ?_⟩, fun i => ?_⟩⟩
  · rw [← drop_flat r p, h, drop_flat]
  · show IsAlgebraic ℚ (Fin.snoc (α := fun _ => ℝ) (G i) 0 a)
    refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [Fin.snoc_last]; exact isAlgebraic_zero
    · rw [Fin.snoc_castSucc]; exact hA i a
  · have := LinearMap.congr_fun h (0, Pi.single (Fin.last (r + 3)) 1)
    simp [lastF] at this
  · simpa [lastF] using isAlgebraic_zero
  · have : lastF r (0, Pi.single a 1) = if Fin.last (r + 3) = a then 1 else 0 := by simp [lastF, Pi.single_apply]
    rw [this]; exact alg_ite _
  · exact (hf R hR).1.1
  · show IsAlgebraic ℚ (f R (0, fun i => (Pi.single a 1 : Fin (r + 4) → ℝ) i.castSucc))
    refine Fin.lastCases ?_ (fun a => ?_) a
    · have : (fun i : Fin (r + 3) => (Pi.single (Fin.last (r + 3)) 1 : Fin (r + 4) → ℝ) i.castSucc) = 0 := by
        funext i; simp [(Fin.castSucc_lt_last i).ne]
      rw [this]
      have : f R (0, 0) = 0 := map_zero (f R)
      rw [this]; exact isAlgebraic_zero
    · have : (fun i : Fin (r + 3) => (Pi.single a.castSucc 1 : Fin (r + 4) → ℝ) i.castSucc) = Pi.single a 1 := by
        funext i; simp [Pi.single_apply]
      rw [this]; exact (hf R hR).1.2 a
  · show 0 ≤ f R (drop r (flat r (1, G i))) ∧ (f R (drop r (flat r (1, G i))) = 0 ↔ _)
    rw [drop_flat]; exact (hf R hR).2 i

end

/-! ## 3. Theorem A -/
/-- the strong form gives Theorem A in the same dimension -/
theorem theoremA_of_lock (r : ℕ) (h : TheoremALock (r + 4)) : TheoremA (r + 4) := by
  intro I _ G ⟨_, G', hG', hp, hA⟩
  obtain ⟨g, W⟩ := flat_flower r G' hG' hA
  obtain ⟨V, fV, v, e, J, k, h1, h2, h3, h4, -, -, h7⟩ := h I G' (flat r) (lastF r) g W.poly W.algG W.inj W.algφ W.h0 W.algh W.hφ W.hg
  obtain ⟨u, q⟩ := restr_of_lock W.inj h2 h3 h4 h7
  exact ⟨V, fV, v, e, h1, u, h3, fun c w hw => (q c w hw).source hp⟩

/-- THEOREM A for all d >= 4 from the data for each flower -/
theorem theoremADim_of_data (H : ∀ (r : ℕ) (I : Type) [Fintype I] (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
      (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))), IsFlower r G φ h g → Nonempty (EndData r G φ h g)) :
    TheoremADim ∧ ∀ d, 4 ≤ d → TheoremALock d := by
  have key : ∀ r, TheoremALock (r + 4) := fun r => lock_of_data r (H r)
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact theoremA_of_lock r (key r)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact key r

end PT4.Dim
