/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShortProofs.OrbitQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The invariants of a finite group of permutations of coordinates

=== HAND PROOF
Let a finite group `A` permute the coordinates of `ℝ^n`, and let `T = {E = 0, P > 0}` be an invariant basic set. The list of the invariants has: the coefficients of the orbit polynomial `Π_a (t - Σ_i x_(a i) u_i)`; for each `i` the coefficients of `Π_a (t - x_(a i))`; the coefficients of `Π_g (t + D_g)`, over the elements `g` of even order, `D_g = Σ_i (x_i - x_(g i))²`; for each `h` in `P` the coefficients of `Π_a (t + h(a x))`. Each is invariant.
`sep_field`: over each field of characteristic 0 the orbit polynomial determines the orbit, by unique factorization.
`lift_points`: the polynomial ring is integral over the ring of the invariants of the list, since `x_i` is a zero of `Π_a (t - x_(a i))`. A homomorphism to `ℂ` whose kernel contains the contraction of the ideal of `E` extends, by lying over and since `ℂ` is algebraically closed. So the image of the complex zeros of `E` is given by equations `E'` over `ℚ`, finitely many by the basis theorem.
`image_basic`: let `c` be a real point with `E'(c) = 0` such that the coefficients of the last two products are positive. It is the image of a complex zero `z` of `E`. The conjugate of `z` has the same invariants, so it is `g z` for some `g` in `A`; then `g² z = z`, and the conjugate is `g^m z` for each odd `m`. Take `m` such that `g^m` has the order `2^k`. If `k ≥ 1`, then `D` at `g^m` is `Σ (z_i - conj z_i)² = -4 Σ (Im z_i)² ≤ 0`. But a product of
factors `t + D_g` with positive coefficients has no real zero `t ≥ 0`, so a real `D_g` is positive. So `k = 0`, and `z` is real. In the same way `h(z) > 0`. Conversely positive numbers `D_g`, `h(a x)` give positive coefficients. So the part of the image of `T` with `D_g > 0` for all `g` of even order is basic. At a real point `D_g > 0` says that `g` does not fix the point (`pos_iff`).

=== FIDELITY
Internal lemmas, not printed word for word. `Basic R`: `R` is the set of all real solutions of finitely many equations and strict inequalities with rational coefficients. `image_basic`: the set of the values of the invariants at the points of `T` that no element of even order fixes is `Basic`. `val_proper`: the map of the invariants is proper.

Fidelity. The lemmas of this file are steps of the proof of `odd_part_basic` and no printed statements.
-/


open Set Topology MvPolynomial

namespace NamelessShapes.Reflections

/-! ### points of an integral extension -/

theorem hom_ev {st K : Type} [Field K] [CharZero K] (μ : MvPolynomial st ℚ →+* K) (s : MvPolynomial st ℚ) : μ s = aeval (fun i => μ (X i)) s := by
  have : μ = (aeval (fun i => μ (X i)) : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom := MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_rat (μ.comp C) ((aeval (fun i => μ (X i)) : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom.comp C)) r) fun i => by simp
  exact RingHom.congr_fun this s

/-- a homomorphism to `ℂ` extends along an integral map -/
theorem extend_hom {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (hφ : φ.IsIntegral) (ψ : R →+* ℂ) (h : RingHom.ker φ ≤ RingHom.ker ψ) : ∃ μ : B →+* ℂ, μ.comp φ = ψ := by
  let p : Ideal R := RingHom.ker ψ
  have hp : p.IsPrime := RingHom.ker_isPrime ψ
  let _ : Algebra R B := φ.toAlgebra
  have int : Algebra.IsIntegral R B := ⟨fun x => hφ x⟩
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) fun r hr => h hr
  have lo : Q.LiesOver p := ⟨hQp.symm⟩
  let _ : Algebra (R ⧸ p) ℂ := (Ideal.Quotient.lift p ψ fun _ h => h).toAlgebra
  have fa : FaithfulSMul (R ⧸ p) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective ψ)
  have i1 : Algebra.IsIntegral (R ⧸ p) (B ⧸ Q) := inferInstance
  have i2 : Algebra.IsAlgebraic (R ⧸ p) (B ⧸ Q) := inferInstance
  have dR : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have dB : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  have tf : Module.IsTorsionFree (R ⧸ p) (B ⧸ Q) := (Module.isTorsionFree_iff_algebraMap_injective (R := R ⧸ p) (A := B ⧸ Q)).2 ((faithfulSMul_iff_algebraMap_injective _ _).1 (Ideal.Quotient.instFaithfulSMul Q p))
  let l : (B ⧸ Q) →ₐ[R ⧸ p] ℂ := IsAlgClosed.lift
  exact ⟨l.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => l.commutes (Ideal.Quotient.mk p r)⟩

/-- **Elimination.** For an integral map `φ : ℚ[N] → ℚ[st]` the image of the complex zeros of `E` is given by finitely many equations over `ℚ`. -/
theorem lift_points {N st : Type} [Finite N] (F : N → MvPolynomial st ℚ) (hF : (aeval F : MvPolynomial N ℚ →ₐ[ℚ] MvPolynomial st ℚ).toRingHom.IsIntegral) (E : Finset (MvPolynomial st ℚ)) :
    ∃ E' : Finset (MvPolynomial N ℚ), ∀ c : N → ℂ, (∀ f ∈ E', aeval c f = 0) ↔ ∃ z : st → ℂ, (∀ f ∈ E, aeval z f = 0) ∧ ∀ n, aeval z (F n) = c n := by
  let φ : MvPolynomial N ℚ →+* MvPolynomial st ℚ := (aeval F : MvPolynomial N ℚ →ₐ[ℚ] MvPolynomial st ℚ).toRingHom
  let I : Ideal (MvPolynomial st ℚ) := Ideal.span (E : Set (MvPolynomial st ℚ))
  let J : Ideal (MvPolynomial N ℚ) := I.comap φ
  obtain ⟨E', hE'⟩ : J.FG := IsNoetherian.noetherian J
  refine ⟨E', fun c => ⟨fun h => ?_, ?_⟩⟩
  · let ψ : MvPolynomial N ℚ →+* ℂ := (aeval c : MvPolynomial N ℚ →ₐ[ℚ] ℂ).toRingHom
    have hJ : J ≤ RingHom.ker ψ := by rw [← hE']; exact Ideal.span_le.2 h
    obtain ⟨μ', hμ⟩ := extend_hom ((Ideal.Quotient.mk I).comp φ) (RingHom.IsIntegral.trans φ _ hF (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)) ψ
      fun r hr => hJ (show φ r ∈ I from Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk I (φ r) = 0 from hr))
    let μ : MvPolynomial st ℚ →+* ℂ := μ'.comp (Ideal.Quotient.mk I)
    refine ⟨fun i => μ (X i), fun f hf => ?_, fun n => ?_⟩
    · rw [← hom_ev]
      show μ' (Ideal.Quotient.mk I f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf : f ∈ I), map_zero]
    · rw [← hom_ev]
      have h1 : F n = φ (X n) := by show _ = aeval F (X n); rw [aeval_X]
      rw [h1]
      exact (RingHom.congr_fun hμ (X n)).trans (aeval_X c n)
  · rintro ⟨z, hz, hc⟩ f hf
    have h1 : f ∈ J := by rw [← hE']; exact Ideal.subset_span hf
    have h2 : I ≤ RingHom.ker (aeval z : MvPolynomial st ℚ →ₐ[ℚ] ℂ).toRingHom := Ideal.span_le.2 hz
    have h3 : aeval z (φ f) = 0 := h2 h1
    have h4 := hom_ev ((aeval z : MvPolynomial st ℚ →ₐ[ℚ] ℂ).toRingHom.comp φ) f
    have h5 : (fun i => ((aeval z : MvPolynomial st ℚ →ₐ[ℚ] ℂ).toRingHom.comp φ) (X i)) = c := funext fun n => by
      show aeval z (aeval F (X n)) = _; rw [aeval_X]; exact hc n
    rw [h5] at h4
    rw [← h4]; exact h3

/-! ### signs and coefficients -/

/-- positive numbers give positive coefficients -/
theorem coeff_pos {α : Type} (s : Finset α) (r : α → ℝ) (h : ∀ a ∈ s, 0 < r a) :
    (∀ k, 0 ≤ (∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))).coeff k) ∧ ∀ k ≤ s.card, 0 < (∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
    · have : k = 0 := by simpa using hk
      rw [Finset.prod_empty, this]; simp
  | insert b s hb ih =>
    obtain ⟨i1, i2⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    have r0 := h b (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
    set Q := ∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))
    have e0 : ((Polynomial.X + Polynomial.C (r b)) * Q).coeff 0 = r b * Q.coeff 0 := by rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_add]
    have e1 : ∀ k, ((Polynomial.X + Polynomial.C (r b)) * Q).coeff (k + 1) = Q.coeff k + r b * Q.coeff (k + 1) := fun k => by rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    constructor
    · rintro (_ | k)
      · rw [e0]; exact mul_nonneg r0.le (i1 _)
      · rw [e1]; exact add_nonneg (i1 _) (mul_nonneg r0.le (i1 _))
    · rintro (_ | k) hk
      · rw [e0]; exact mul_pos r0 (i2 _ (Nat.zero_le _))
      · rw [e1]; exact add_pos_of_pos_of_nonneg (i2 _ (by omega)) (mul_nonneg r0.le (i1 _))

/-- positive coefficients exclude real factors `r ≤ 0` -/
theorem pos_of_coeff {α : Type} (s : Finset α) (r : α → ℂ) (c : ℕ → ℝ) (hc : ∀ k ≤ s.card, 0 < c k) (h : ∀ k ≤ s.card, (∏ a ∈ s, (Polynomial.X + Polynomial.C (r a))).coeff k = (c k : ℂ)) (a : α) (ha : a ∈ s) (t : ℝ)
    (ht : r a = t) : 0 < t := by
  classical
  by_contra q
  push Not at q
  set Q := ∏ a ∈ s, (Polynomial.X + Polynomial.C (r a)) with hQ
  have dg : Q.natDegree < s.card + 1 := by
    rw [hQ, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_add_C _]; simp
  have z : Q.eval ((-t : ℝ) : ℂ) = 0 := by
    rw [hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha (by simp [ht])
  rw [Polynomial.eval_eq_sum_range' dg] at z
  have z2 : ((∑ k ∈ Finset.range (s.card + 1), c k * (-t) ^ k : ℝ) : ℂ) = 0 := by
    rw [← z]; push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (by have := Finset.mem_range.1 hk; omega)]
  have z3 : ∑ k ∈ Finset.range (s.card + 1), c k * (-t) ^ k = 0 := by exact_mod_cast z2
  have : 0 < ∑ k ∈ Finset.range (s.card + 1), c k * (-t) ^ k := by
    refine Finset.sum_pos' (fun k hk => mul_nonneg (hc k (by have := Finset.mem_range.1 hk; omega)).le (pow_nonneg (by linarith) _)) ⟨0, by simp, ?_⟩
    rw [pow_zero, mul_one]; exact hc 0 (Nat.zero_le _)
  linarith

/-! ### separation of the orbits over a field -/
section sep

variable {A st : Type} [Group A] [Fintype A] [Fintype st] (π : A →* Equiv.Perm st)

theorem sep_field {K : Type} [Field K] [CharZero K] {x y : st → K} (h : ∀ m ∈ (Short4.A.oP π).support, aeval x ((Short4.A.oP π).coeff m) = aeval y ((Short4.A.oP π).coeff m)) : ∃ a : A, ∀ i, y i = x ((π a).symm i) := by
  classical
  let oR : (st → K) → MvPolynomial (Option st) K := fun x => ∏ a : A, (X none - ∑ i : st, C (x ((π a).symm i)) * X (some i))
  have hm : ∀ x : st → K, map (aeval x : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom (Short4.A.oP π) = oR x := fun x => by simp [Short4.A.oP, oR, map_prod, map_sum]
  have h0 : oR x = oR y := by
    rw [← hm, ← hm]; ext m
    rw [coeff_map, coeff_map]
    by_cases q : m ∈ (Short4.A.oP π).support
    · exact h m q
    · rw [notMem_support_iff.1 q, map_zero, map_zero]
  have h1 : (X none - ∑ i : st, C (y ((π 1).symm i)) * X (some i) : MvPolynomial (Option st) K) ∣ oR x := h0 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ (1 : A))
  have h2 := map_dvd (aeval (fun o : Option st => o.elim (∑ i, C (y i) * X i) X) : MvPolynomial (Option st) K →ₐ[K] MvPolynomial st K) h1
  have h3 : (aeval (fun o : Option st => o.elim (∑ i, C (y i) * X i) X) : MvPolynomial (Option st) K →ₐ[K] MvPolynomial st K) (X none - ∑ i : st, C (y ((π 1).symm i)) * X (some i)) = 0 := by
    have h5 : ∀ i, (Equiv.symm (π 1)) i = i := fun i => by rw [map_one]; rfl
    simp [algebraMap_eq, h5, -map_one]
  rw [h3, zero_dvd_iff, map_prod] at h2
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h2
  refine ⟨a, fun i => ?_⟩
  have h4 := congrArg (fun p : MvPolynomial st K => p.coeff (Finsupp.single i 1)) ha
  simp [algebraMap_eq, coeff_C_mul, coeff_X, Finsupp.single_left_inj] at h4
  exact sub_eq_zero.1 h4

end sep

/-! ### the invariants -/
section inv

variable {A st : Type} [Group A] [Fintype A] [Fintype st] (π : A →* Equiv.Perm st)

/-- the sum of the squares of the differences `x_i - x_{g i}` -/
noncomputable def Dg (g : A) : MvPolynomial st ℚ := ∑ i, (X i - X (π g i)) ^ 2

open Classical in
/-- the elements of even order -/
noncomputable def Ev (A : Type) [Group A] [Fintype A] : Finset A := Finset.univ.filter fun g => Even (orderOf g)

noncomputable def P1 (i : st) : Polynomial (MvPolynomial st ℚ) := ∏ a : A, (Polynomial.X - Polynomial.C (X (π a i)))
noncomputable def P2 : Polynomial (MvPolynomial st ℚ) := ∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (Dg π g))
noncomputable def P3 (h : MvPolynomial st ℚ) : Polynomial (MvPolynomial st ℚ) := ∏ a ∈ (Finset.univ : Finset A), (Polynomial.X + Polynomial.C (rename (π a) h))

omit [Fintype A] in
theorem Dg_ren (b g : A) : rename (π b) (Dg π g) = Dg π (b * g * b⁻¹) := by
  simp only [Dg, map_sum, map_pow, map_sub, rename_X]
  refine Fintype.sum_equiv (π b) _ _ fun i => ?_
  rw [map_mul, map_mul, map_inv]; simp

omit [Fintype st] in
theorem P1_ren (b : A) (i : st) : (P1 π i).map (rename (π b)).toRingHom = P1 π i := by
  rw [P1, Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft b) _ _ fun a => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  show Polynomial.X - Polynomial.C (rename (π b) (X (π a i))) = Polynomial.X - Polynomial.C (X (π (b * a) i))
  rw [rename_X, map_mul]; rfl

theorem P2_ren (b : A) : (P2 π).map (rename (π b)).toRingHom = P2 π := by
  classical
  rw [P2, Polynomial.map_prod]
  have oc : ∀ g : A, orderOf (b * g * b⁻¹) = orderOf g := fun g => by
    have := (MulAut.conj b).orderOf_eq g
    rwa [MulAut.conj_apply] at this
  refine Finset.prod_bij (fun g _ => b * g * b⁻¹) (fun g hg => ?_) (fun g _ g' _ e => by simpa using e) (fun g hg => ⟨b⁻¹ * g * b, ?_, by group⟩) fun g _ => ?_
  · simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; rwa [oc]
  · simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← oc, show b * (b⁻¹ * g * b) * b⁻¹ = g by group]; exact hg
  · rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    show Polynomial.X + Polynomial.C (rename (π b) (Dg π g)) = _
    rw [Dg_ren]

omit [Fintype st] in
theorem P3_ren (b : A) (h : MvPolynomial st ℚ) : (P3 π h).map (rename (π b)).toRingHom = P3 π h := by
  rw [P3, Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft b) _ _ fun a => ?_
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  show Polynomial.X + Polynomial.C (rename (π b) (rename (π a) h)) = Polynomial.X + Polynomial.C (rename (π (b * a)) h)
  rw [rename_rename, map_mul]; rfl

open Classical in
/-- the finite list of invariants -/
noncomputable def Inv (P : Finset (MvPolynomial st ℚ)) : Finset (MvPolynomial st ℚ) :=
  ((Short4.A.oP π).support.image fun m => (Short4.A.oP π).coeff m) ∪ (Finset.univ.biUnion fun i => (Finset.range (Fintype.card A + 1)).image fun k => (P1 π i).coeff k) ∪
    ((Finset.range ((Ev A).card + 1)).image fun k => (P2 π).coeff k) ∪ P.biUnion fun h => (Finset.range (Fintype.card A + 1)).image fun k => (P3 π h).coeff k

variable (P : Finset (MvPolynomial st ℚ))

theorem inv0 {m} (h : m ∈ (Short4.A.oP π).support) : (Short4.A.oP π).coeff m ∈ Inv π P := by
  simp only [Inv, Finset.mem_union, Finset.mem_image]; exact .inl (.inl (.inl ⟨m, h, rfl⟩))
theorem inv1 (i : st) {k} (h : k ≤ Fintype.card A) : (P1 π i).coeff k ∈ Inv π P := by
  simp only [Inv, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  exact .inl (.inl (.inr ⟨i, Finset.mem_univ _, k, Finset.mem_range.2 (by omega), rfl⟩))
theorem inv2 {k} (h : k ≤ (Ev A).card) : (P2 π).coeff k ∈ Inv π P := by
  simp only [Inv, Finset.mem_union, Finset.mem_image]; exact .inl (.inr ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
theorem inv3 {h : MvPolynomial st ℚ} (hh : h ∈ P) {k} (hk : k ≤ Fintype.card A) : (P3 π h).coeff k ∈ Inv π P := by
  simp only [Inv, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]; exact .inr ⟨h, hh, k, Finset.mem_range.2 (by omega), rfl⟩

theorem oP_ren (b : A) : MvPolynomial.map (rename (π b)).toRingHom (Short4.A.oP π) = Short4.A.oP π := by
  rw [Short4.A.oP, map_prod]
  refine Fintype.prod_equiv (Equiv.mulRight b⁻¹) _ _ fun a => ?_
  rw [map_sub, map_X, map_sum]
  refine congrArg (X none - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, map_X, map_C]
  show C (rename (π b) (X ((π a).symm i))) * _ = C (X ((π (a * b⁻¹)).symm i)) * _
  rw [rename_X, map_mul, map_inv]; rfl

theorem inv_ren {f : MvPolynomial st ℚ} (hf : f ∈ Inv π P) (b : A) : rename (π b) f = f := by
  simp only [Inv, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hf
  rcases hf with ((⟨m, -, rfl⟩ | ⟨i, -, k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨h, -, k, -, rfl⟩
  · have := congrArg (fun q => q.coeff m) (oP_ren π b)
    simp only [coeff_map] at this; exact this
  · have := congrArg (fun q => q.coeff k) (P1_ren π b i)
    simp only [Polynomial.coeff_map] at this; exact this
  · have := congrArg (fun q => q.coeff k) (P2_ren π b)
    simp only [Polynomial.coeff_map] at this; exact this
  · have := congrArg (fun q => q.coeff k) (P3_ren π b h)
    simp only [Polynomial.coeff_map] at this; exact this

/-- the values of the invariants -/
noncomputable def val (x : st → ℝ) : Inv π P → ℝ := fun f => aeval x f.1

theorem val_inv (x : st → ℝ) (a : A) : val π P (fun i => x ((π a).symm i)) = val π P x := funext fun f => by
  have h := inv_ren π P f.2 a⁻¹
  show aeval _ f.1 = aeval x f.1
  conv_rhs => rw [← h, aeval_rename]
  rw [map_inv]; rfl

theorem val_sep {x y : st → ℝ} (h : val π P x = val π P y) : ∃ a : A, ∀ i, y i = x ((π a).symm i) :=
  sep_field π fun _ hm => congrFun h ⟨_, inv0 π P hm⟩

theorem val_cont : Continuous (val π P) := continuous_pi fun _ => PT4.G.aeval_cont _

theorem val_proper : IsProperMap (val π P) := by
  let g : (Inv π P → ℝ) → (Short4.A.oP π).support → ℝ := fun c m => c ⟨_, inv0 π P m.2⟩
  have h : g ∘ val π P = Short4.A.oq π := rfl
  refine isProperMap_of_comp_of_t2 (val_cont π P) (continuous_pi fun _ => continuous_apply _) (g := g) ?_
  rw [h, isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨Short4.A.oq_cont π, Short4.A.oq_closed π, fun c => ?_⟩
  by_cases e : ∃ x, Short4.A.oq π x = c
  · obtain ⟨x, rfl⟩ := e
    refine (Set.finite_range fun a : A => fun i => x ((π a).symm i)).subset (fun y hy => ?_) |>.isCompact
    obtain ⟨a, ha⟩ := Short4.A.oq_sep π (Eq.symm hy : Short4.A.oq π x = Short4.A.oq π y)
    exact ⟨a, (funext ha).symm⟩
  · rw [show Short4.A.oq π ⁻¹' {c} = ∅ from Set.eq_empty_of_forall_notMem fun x hx => e ⟨x, hx⟩]; exact isCompact_empty

theorem val_integral : (aeval (fun f : Inv π P => f.1) : MvPolynomial (Inv π P) ℚ →ₐ[ℚ] MvPolynomial st ℚ).toRingHom.IsIntegral := by
  set φ := (aeval (fun f : Inv π P => f.1) : MvPolynomial (Inv π P) ℚ →ₐ[ℚ] MvPolynomial st ℚ).toRingHom
  have hX : ∀ i, φ.IsIntegralElem (X i) := fun i => by
    have mon : (P1 π i).Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
    have dg : (P1 π i).natDegree = Fintype.card A := by
      rw [P1, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]; simp
    have li : P1 π i ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      by_cases hk : k ≤ Fintype.card A
      · exact ⟨X ⟨_, inv1 π P i hk⟩, by show aeval _ (X _) = _; rw [aeval_X]⟩
      · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
    obtain ⟨q, q1, -, q3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic li mon
    refine ⟨q, q3, ?_⟩
    rw [← Polynomial.eval_map, q1, P1, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : A)) (by simp)
  intro s
  induction s using MvPolynomial.induction_on with
  | C r =>
    have : (C r : MvPolynomial st ℚ) = φ (C r) := by show _ = aeval _ (C r); rw [aeval_C]; rfl
    rw [this]; exact φ.isIntegralElem_map
  | add p q hp hq => exact hp.add φ hq
  | mul_X p i hp => exact hp.mul φ (hX i)

/-- the values with positive coefficients of the second product -/
def Pos : Set (Inv π P → ℝ) := {c | ∀ k (h : k ≤ (Ev A).card), 0 < c ⟨_, inv2 π P h⟩}

omit [Fintype st] in
theorem aeval_coeff {K : Type} [Field K] [CharZero K] (z : st → K) (Q : Polynomial (MvPolynomial st ℚ)) (k : ℕ) : aeval z (Q.coeff k) = (Q.map (aeval z : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom).coeff k := by
  rw [Polynomial.coeff_map]; rfl

theorem P2_map {K : Type} [Field K] [CharZero K] (z : st → K) : (P2 π).map (aeval z : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom = ∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (∑ i, (z i - z (π g i)) ^ 2)) := by
  rw [P2, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  show Polynomial.X + Polynomial.C (aeval z (Dg π g)) = _
  simp [Dg]

omit [Fintype st] in
theorem P3_map {K : Type} [Field K] [CharZero K] (z : st → K) (h : MvPolynomial st ℚ) : (P3 π h).map (aeval z : MvPolynomial st ℚ →ₐ[ℚ] K).toRingHom = ∏ a ∈ (Finset.univ : Finset A), (Polynomial.X + Polynomial.C (aeval (fun i => z (π a i)) h)) := by
  rw [P3, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  show Polynomial.X + Polynomial.C (aeval z (rename (π a) h)) = _
  rw [aeval_rename]; rfl

omit [Fintype st] in
theorem ev_real (x : st → ℝ) (f : MvPolynomial st ℚ) : aeval (fun i => (x i : ℂ)) f = ((aeval x f : ℝ) : ℂ) := by
  have := hom_ev (Complex.ofRealHom.comp (aeval x : MvPolynomial st ℚ →ₐ[ℚ] ℝ).toRingHom) f
  simp only [RingHom.comp_apply] at this
  have e : (fun i => Complex.ofRealHom ((aeval x : MvPolynomial st ℚ →ₐ[ℚ] ℝ).toRingHom (X i))) = fun i => (x i : ℂ) := funext fun i => by
    show ((aeval x (X i) : ℝ) : ℂ) = _; rw [aeval_X]
  rw [e] at this; exact this.symm

omit [Fintype st] in
theorem ev_conj (z : st → ℂ) (f : MvPolynomial st ℚ) : aeval (fun i => (starRingEnd ℂ) (z i)) f = (starRingEnd ℂ) (aeval z f) := by
  have := hom_ev ((starRingEnd ℂ).comp (aeval z : MvPolynomial st ℚ →ₐ[ℚ] ℂ).toRingHom) f
  simp only [RingHom.comp_apply] at this
  have e : (fun i => (starRingEnd ℂ) ((aeval z : MvPolynomial st ℚ →ₐ[ℚ] ℂ).toRingHom (X i))) = fun i => (starRingEnd ℂ) (z i) := funext fun i => by
    show (starRingEnd ℂ) (aeval z (X i)) = _; rw [aeval_X]
  rw [e] at this; exact this.symm

/-- the condition on the signs says: no element of even order fixes the point -/
theorem pos_iff (x : st → ℝ) : val π P x ∈ Pos π P ↔ ∀ g : A, Even (orderOf g) → ∃ i, x (π g i) ≠ x i := by
  have co : ∀ k (h : k ≤ (Ev A).card), val π P x ⟨_, inv2 π P h⟩ = (∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (∑ i, (x i - x (π g i)) ^ 2))).coeff k := fun k h => by
    show aeval x _ = _; rw [aeval_coeff, P2_map]
  constructor
  · intro h g hg
    by_contra q
    push Not at q
    have h1 := pos_of_coeff (Ev A) (fun g => ((∑ i, (x i - x (π g i)) ^ 2 : ℝ) : ℂ)) (fun k => (∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (∑ i, (x i - x (π g i)) ^ 2))).coeff k)
      (fun k hk => by rw [← co k hk]; exact h k hk) (fun k _ => by
        have : (∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (((∑ i, (x i - x (π g i)) ^ 2 : ℝ)) : ℂ))) = (∏ g ∈ Ev A, (Polynomial.X + Polynomial.C (∑ i, (x i - x (π g i)) ^ 2))).map Complex.ofRealHom := by
          rw [Polynomial.map_prod]; exact Finset.prod_congr rfl fun g _ => by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
        rw [this, Polynomial.coeff_map]; rfl) g (by simp [Ev, hg]) _ rfl
    have : ∑ i, (x i - x (π g i)) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [q i]; ring
    linarith
  · intro h k hk
    rw [co k hk]
    refine (coeff_pos (Ev A) _ fun g hg => ?_).2 k hk
    obtain ⟨i, hi⟩ := h g (by simpa [Ev] using hg)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have := sub_ne_zero.2 hi.symm; positivity⟩

/-- **The odd part of the image is a basic set.** -/
theorem image_basic (E : Finset (MvPolynomial st ℚ)) (T : Set (st → ℝ)) (hT : T = {x | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f}) (inv : ∀ (g : A) (x : st → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) :
    PT4.G.Basic (val π P '' T ∩ Pos π P) := by
  classical
  obtain ⟨E', hE'⟩ := lift_points (fun f : Inv π P => f.1) (val_integral π P) E
  let H1 : Fin ((Ev A).card + 1) → MvPolynomial (Inv π P) ℚ := fun k => X ⟨_, inv2 π P (Nat.lt_succ_iff.1 k.2)⟩
  let H2 : P × Fin (Fintype.card A + 1) → MvPolynomial (Inv π P) ℚ := fun p => X ⟨_, inv3 π P p.1.2 (Nat.lt_succ_iff.1 p.2.2)⟩
  let H : Finset (MvPolynomial (Inv π P) ℚ) := Finset.univ.image H1 ∪ Finset.univ.image H2
  have hH : ∀ c : Inv π P → ℝ, (∀ f ∈ H, 0 < aeval c f) ↔ c ∈ Pos π P ∧ ∀ h (hh : h ∈ P) k (hk : k ≤ Fintype.card A), 0 < c ⟨_, inv3 π P hh hk⟩ := fun c => by
    constructor
    · intro q
      refine ⟨fun k hk => ?_, fun h hh k hk => ?_⟩
      · have := q (H1 ⟨k, Nat.lt_succ_iff.2 hk⟩) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        rwa [aeval_X] at this
      · have := q (H2 (⟨h, hh⟩, ⟨k, Nat.lt_succ_iff.2 hk⟩)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        rwa [aeval_X] at this
    · rintro ⟨q1, q2⟩ f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hf
        rw [aeval_X]; exact q1 _ (Nat.lt_succ_iff.1 k.2)
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hf
        rw [aeval_X]; exact q2 _ k.1.2 _ (Nat.lt_succ_iff.1 k.2.2)
  have eE : ∀ c : Inv π P → ℝ, (∀ f ∈ E', aeval c f = 0) ↔ ∃ z : st → ℂ, (∀ f ∈ E, aeval z f = 0) ∧ ∀ n : Inv π P, aeval z n.1 = (c n : ℂ) := fun c => by
    rw [← hE' fun n => (c n : ℂ)]
    refine forall₂_congr fun f _ => ?_
    rw [ev_real]; exact_mod_cast Iff.rfl
  refine ⟨E', H, Set.ext fun c => ?_⟩
  show c ∈ val π P '' T ∩ Pos π P ↔ (∀ f ∈ E', aeval c f = 0) ∧ ∀ f ∈ H, 0 < aeval c f
  rw [hH, eE]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    have hx' : (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f := by rw [hT] at hx; exact hx
    refine ⟨⟨fun i => (x i : ℂ), fun f hf => by rw [ev_real, hx'.1 f hf]; simp, fun n => ev_real x n.1⟩, hp, fun h hh k hk => ?_⟩
    show 0 < aeval x ((P3 π h).coeff k)
    rw [aeval_coeff, P3_map]
    refine (coeff_pos Finset.univ _ fun a _ => ?_).2 k (by simpa using hk)
    have h1 := (inv a⁻¹ x).1 hx
    rw [hT] at h1
    have h2 := h1.2 h hh
    rw [map_inv] at h2; exact h2
  · rintro ⟨⟨z, hz, hc⟩, hp, hq⟩
    -- the point is real
    obtain ⟨g, hg⟩ : ∃ g : A, ∀ i, (starRingEnd ℂ) (z i) = z ((π g).symm i) := sep_field π fun m hm => by
      have h1 := hc ⟨_, inv0 π P hm⟩
      have h1 : aeval z ((Short4.A.oP π).coeff m) = ((c ⟨_, inv0 π P hm⟩ : ℝ) : ℂ) := h1
      rw [ev_conj, h1, Complex.conj_ofReal]
    have hg2 : ∀ i, z ((π g).symm ((π g).symm i)) = z i := fun i => by rw [← hg, ← hg, Complex.conj_conj]
    have hodd : ∀ n i, z ((π (g ^ (2 * n + 1))).symm i) = (starRingEnd ℂ) (z i) := fun n => by
      induction n with
      | zero => intro i; rw [mul_zero, zero_add, pow_one]; exact (hg i).symm
      | succ n ih =>
        intro i
        have : g ^ (2 * (n + 1) + 1) = g ^ (2 * n + 1) * (g * g) := by rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, sq]
        rw [this, map_mul, map_mul]
        show z ((π g).symm ((π g).symm ((π (g ^ (2 * n + 1))).symm i))) = _
        rw [hg2, ih]
    have real : ∀ i, (starRingEnd ℂ) (z i) = z i := by
      obtain ⟨k, m, ⟨n, hm⟩, ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
      have o2 : orderOf (g ^ m) = 2 ^ k := by
        rw [orderOf_pow, ho, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : g ^ m = 1 := orderOf_eq_one_iff.1 (by rw [o2, pow_zero])
        intro i
        have h1 := hodd n i
        rw [← hm, this, map_one] at h1; exact h1.symm
      · exfalso
        have ev : Even (orderOf (g ^ m)⁻¹) := by rw [orderOf_inv, o2]; exact Nat.even_pow.2 ⟨even_two, hk.ne'⟩
        have h1 := pos_of_coeff (Ev A) (fun g => ∑ i, (z i - z (π g i)) ^ 2) (fun k => if h : k ≤ (Ev A).card then c ⟨_, inv2 π P h⟩ else 0)
          (fun k hk => by simp only [hk, dite_true]; exact hp k hk) (fun k hk => by
            simp only [hk, dite_true]; rw [← hc, aeval_coeff, P2_map]) (g ^ m)⁻¹ (by simpa only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] using ev) (∑ i, -(4 * (z i).im ^ 2)) (by
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            have h2 := hodd n i
            rw [← hm] at h2
            have h3 : z (π (g ^ m)⁻¹ i) = (starRingEnd ℂ) (z i) := by rw [map_inv]; exact h2
            rw [h3, Complex.sub_conj]
            push_cast; rw [mul_pow, mul_pow, Complex.I_sq]; ring)
        have h2 : ∑ i, -(4 * (z i).im ^ 2) ≤ 0 := Finset.sum_nonpos fun i _ => by nlinarith [sq_nonneg (z i).im]
        linarith
    obtain ⟨x, rfl⟩ : ∃ x : st → ℝ, z = fun i => (x i : ℂ) := ⟨fun i => (z i).re, funext fun i => (Complex.conj_eq_iff_re.1 (real i)).symm⟩
    have hc' : val π P x = c := funext fun n => by
      have := hc n
      rw [ev_real] at this; exact_mod_cast this
    refine ⟨⟨x, ?_, hc'⟩, hp⟩
    rw [hT]
    refine ⟨fun f hf => ?_, fun h hh => ?_⟩
    · have := hz f hf
      rw [ev_real] at this; exact_mod_cast this
    · have h1 := pos_of_coeff (Finset.univ : Finset A) (fun a => aeval (fun i => (x (π a i) : ℂ)) h) (fun k => if hk : k ≤ Fintype.card A then c ⟨_, inv3 π P hh hk⟩ else 0)
        (fun k hk => by have hk : k ≤ Fintype.card A := hk; simp only [hk, dite_true]; exact hq h hh k hk) (fun k hk => by
          have hk : k ≤ Fintype.card A := hk
          simp only [hk, dite_true]; rw [← hc, aeval_coeff, P3_map]) 1 (Finset.mem_univ _) (aeval x h) (by
            rw [← ev_real, map_one]; rfl)
      exact h1

end inv

end NamelessShapes.Reflections
