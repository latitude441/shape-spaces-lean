/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.NamelessIntro

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem A (i) and (ii) of "Projective realization spaces of unlabeled polytopes and equivariant universality": weak inequalities and complexes

=== HAND PROOF
Printed: Theorem A, parts (i) and (ii). (i) A non-empty set X ⊂ ℝⁿ that is given by equations, strict inequalities and k inequalities g_i ≥ 0 over ℚ is a shape space without names, in each dimension d ≥ max(4, k + 1) and with more than N vertices. (ii) The same holds for |𝒦| - |ℒ|, for d ≥ max(4, n + 1) with n ≥ dim 𝒦.

(i) Replace each g_i(x) ≥ 0 by an equation z_i² = g_i(x). This gives a non-empty basic set S of pairs (x, z). The group G = {1, -1}^k changes the signs of the z_i. The fibres of the projection S → X are the orbits of G, and x ↦ [(x, √g_1(x), ..., √g_k(x))] is a continuous inverse of S/G → X. So S/G is homeomorphic to X. Since d ≥ k + 1, the matrices diag(q_1, ..., q_k, q_1⋯q_k, 1, ..., 1) represent G faithfully in O(d). Their determinants are 1, so none of them is a reflection. The theorem on prescribed groups and marked faces, used with no marked face, gives a d-polytope P with more than N vertices, an isomorphism from G to Aut(P) and an equivariant homeomorphism from the shape space with names to S. The shape space without names is the quotient by Aut(P). So it is homeomorphic to S/G and to X.

(ii) For a finite set F put x_F = Π x_i over i in F, and let σ_m be the elementary symmetric functions of the x_i. Take the conditions: σ_1 = 1; x_F = 0 for each non-empty F outside 𝒦; σ_m ≥ 0 for 2 ≤ m ≤ n + 1; and the sum of the x_F² over F in 𝒦 but not in ℒ is positive. By the equations the support F₀ of x is in 𝒦. So F₀ has at most n + 1 elements, and all higher σ_m are zero. So the polynomial Π (t + x_i) has no negative coefficient and no positive zero, and all x_i ≥ 0. The sum is positive exactly when F₀ is not in ℒ, because ℒ contains all non-empty subsets of its members. Conversely each point of |𝒦| - |ℒ| satisfies the conditions. There are n weak inequalities, so (i) applies.

=== STATEMENTS
* weak_spaces : part (i). `Sol E g P` is the set X with the equations E, the weak inequalities g and the strict inequalities P. `Cls0 v` is the shape space without names of the polytope v.
* complex_space : part (ii). `Cx K` says that K is a complex, and `Sp K` is its space |K|.
* sign_quotient : S/G is homeomorphic to X. complex_system : |K| - |L| is the solution set of the conditions in (ii).
The complete statement is in the module on Theorem A.
Difference: the text takes n = dim 𝒦; here n is any number with dim 𝒦 ≤ n, as in the printed theorem.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): `complex_system` SAME as the last sentence of Section 1.7. `dg_inj`, `dg_prod` and `sg_noref` WEAKER than the sentence there on the embedding of the group of the signs: each is one step of it. `signs_embed_explicit` in SignsWithoutReflections.lean has the whole sentence.
-/

open Module PT4.G Set Topology MvPolynomial
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror)
open PT4.Grp (combAut)

namespace Short4.A

/-- the signs q_1, .., q_k, then their product, then 1 -/
def dg (k n : ℕ) : (Fin k → ℤˣ) →* (Fin n → ℤˣ) where
  toFun u i := if h : i.1 < k then u ⟨i, h⟩ else if i.1 = k then ∏ j, u j else 1
  map_one' := by ext i; by_cases h : i.1 < k <;> by_cases h' : i.1 = k <;> simp [h, h']
  map_mul' u w := by ext i; by_cases h : i.1 < k <;> by_cases h' : i.1 = k <;> simp [h, h', Finset.prod_mul_distrib]

theorem dg_inj {k n : ℕ} (h : k ≤ n) : Function.Injective (dg k n) := fun u w e => funext fun i => by
  have h1 := congrFun e ⟨i.1, by omega⟩
  simpa [dg] using h1

/-- the product of all entries is 1 -/
theorem dg_prod {k n : ℕ} (h : k + 1 ≤ n) (u : Fin k → ℤˣ) : ∏ i, dg k n u i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin k, dg k (k + 1 + m) u (Fin.castAdd m i.castSucc) = u i := fun i => by simp [dg]
  have h2 : dg k (k + 1 + m) u (Fin.castAdd m (Fin.last k)) = ∏ j, u j := by simp [dg]
  have h3 : ∀ i : Fin m, dg k (k + 1 + m) u (Fin.natAdd (k + 1) i) = 1 := fun i => by
    have a : ¬ (k + 1 + i.1 < k) := by omega
    have b : ¬ (k + 1 + i.1 = k) := by omega
    simp [dg, a, b]
  simp only [h1, h2, h3, Finset.prod_const_one, mul_one]
  exact Int.units_mul_self _

/-- the determinant of a diagonal matrix of signs -/
theorem det_sg (n : ℕ) (u : Fin n → ℤˣ) : LinearMap.det (PT4.Cor.sg n u).toLinearEquiv.toLinearMap = ∏ i, ((u i : ℤ) : ℝ) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  show ((u i : ℤ) : ℝ) * ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) i = _
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, h]

/-- a diagonal matrix of signs with determinant 1 is no reflection -/
theorem sg_noref {n : ℕ} {u : Fin n → ℤˣ} (h : ∏ i, u i = 1) : ¬ IsMirror (PT4.Cor.sg n u) := by
  rintro ⟨v, hv, h1⟩
  have h2 := det_sg n u
  have h3 : (∏ i, ((u i : ℤ) : ℝ)) = 1 := by
    have := congrArg (fun z : ℤˣ => ((z : ℤ) : ℝ)) h
    simpa using this
  rw [h3, h1] at h2
  have h4 := (Submodule.span ℝ {v})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h4
  have h5 := h4.symm.trans h2
  norm_num at h5

section
open PT4.Cor

/-- The projection `S → X`, `(x, z) ↦ x`: its fibres are the orbits of the signs, and `x ↦ [(x, √(g_i x))]` is the continuous inverse. -/
theorem sign_quotient {ν : Type} [Finite ν] {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) : let _ := flip E g P; Nonempty (Orb (Fin k → ℤˣ) (Rt E g P) ≃ₜ Sol E g P) := by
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

/-- All elementary symmetric sums are `≥ 0`: the product `∏ (t + x_i)` has no positive zero, so all `x_i ≥ 0`. -/
theorem nonneg_of_symm {ι : Type} [Fintype ι] {x : ι → ℝ} (h : ∀ j, 0 ≤ el x j) (i : ι) : 0 ≤ x i := by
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

/-- `|K| - |L|` is given by the equations, the `n` weak inequalities and the strict inequality of the text. -/
theorem complex_system {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ) (hK : Cx K) (hL : Cx L) (hdim : ∀ F ∈ K, F.card ≤ n + 1) : Sol (cE K) (cg n) (cP K L) = Sp K \ Sp L := by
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
    have pos : ∀ i, 0 ≤ x i := nonneg_of_symm fun j => by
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

/-- (i): the spaces given by equations, k weak and any strict inequalities -/
theorem weak_spaces (d k : ℕ) (hd : 4 ≤ d) (hk : k + 1 ≤ d) (ν : Type) [Finite ν] (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ))
    (hn : (PT4.Cor.Sol E g P).Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ PT4.Cor.Sol E g P) := by
  let _ := PT4.Cor.flip E g P
  -- S/G → X is a homeomorphism
  obtain ⟨h⟩ := sign_quotient E g P
  have hne : (PT4.Cor.Rt E g P).Nonempty := by
    obtain ⟨o, -⟩ := h.surjective ⟨_, hn.some_mem⟩
    exact ⟨_, (Quot.exists_rep o).choose.2⟩
  have hb : ∀ u : Fin k → ℤˣ, PT4.Equi.BasicMap (S := PT4.Cor.Rt E g P) fun y => ((u • y : PT4.Cor.Rt E g P) : ν ⊕ Fin k → ℝ) := fun u =>
    PT4.Cor.poly_basic (PT4.Cor.Rt_basic E g P) (Sum.elim (fun i => X (.inl i)) fun j => C ((u j : ℤ) : ℚ) * X (.inr j)) fun y i => by
      rcases i with i | j
      · simp; rfl
      · simp; rfl
  let ρ : (Fin k → ℤˣ) →* (Ed d ≃ₗᵢ[ℝ] Ed d) := (PT4.Cor.sg d).comp (dg k d)
  have hρ : Function.Injective ρ := (PT4.Cor.sg_inj _).comp (dg_inj (by omega))
  have nr : ∀ u, ¬ IsMirror (ρ u) := fun u => sg_noref (dg_prod hk u)
  let _ : MulAction (Fin k → ℤˣ) Empty := { smul := fun _ j => j, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  obtain ⟨V, fV, v, s, Θ, W, -, h1, h2, h3, -⟩ := PL.N1.thm_A d hd (Fin k → ℤˣ) ρ hρ _ (PT4.Cor.Rt E g P) (PT4.Cor.Rt_basic E g P) hne hb (fun g hg => absurd hg (nr g))
    Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  -- M_0(P) = M(P)/Aut(P) = S/G
  obtain ⟨H, -⟩ := PL.N1.lem_forget (v := v)
  let e : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ PT4.Cor.Orb (Fin k → ℤˣ) (PT4.Cor.Rt E g P) :=
    { toFun := Quotient.lift (s := MulAction.orbitRel _ _) (fun c => Quot.mk _ (Θ c)) fun a b hab => by
        obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
        obtain ⟨q, rfl⟩ := s.surjective g
        exact (Quot.sound ⟨q, by rw [← h3.equi]; exact congrArg Θ hg⟩).symm
      invFun := Quot.lift (fun y => Quotient.mk (MulAction.orbitRel _ _) (Θ.symm y)) fun a b ⟨q, hq⟩ => (Quotient.sound (MulAction.orbitRel_apply.2 ⟨s q, by
        show s q • Θ.symm a = Θ.symm b
        rw [Homeomorph.eq_symm_apply, h3.equi, Θ.apply_symm_apply, hq]⟩)).symm
      left_inv := fun x => by
        obtain ⟨c, rfl⟩ := Quotient.exists_rep x
        show Quotient.mk (MulAction.orbitRel _ _) (Θ.symm (Θ c)) = _
        rw [Θ.symm_apply_apply]
      right_inv := fun x => by
        obtain ⟨y, rfl⟩ := Quot.exists_rep x
        show Quot.mk _ (Θ (Θ.symm y)) = _
        rw [Θ.apply_symm_apply]
      continuous_toFun := Continuous.quotient_lift (continuous_quot_mk.comp Θ.continuous) _
      continuous_invFun := continuous_quot_lift _ (continuous_quotient_mk'.comp Θ.symm.continuous) }
  exact ⟨V, fV, v, h1, h2, ⟨(H.symm.trans e).trans h⟩⟩

/-- (ii): the complexes without a subcomplex -/
theorem complex_space (d n : ℕ) (hd : 4 ≤ d) (hn : n + 1 ≤ d) (ι : Type) [Fintype ι] (K L : Set (Finset ι)) (hK : PT4.Cor.Cx K) (hL : PT4.Cor.Cx L) (hdim : ∀ F ∈ K, F.card ≤ n + 1)
    (hne : (PT4.Cor.Sp K \ PT4.Cor.Sp L).Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ))) := by
  rw [← complex_system K L n hK hL hdim] at hne ⊢
  exact weak_spaces d n hd hn ι _ _ _ hne N

end Short4.A
