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
Written from the Lean proof. No published theorem is used but the theorem of the primitive element, which is in Mathlib.

struct. Let I be the kernel of phi : R[X] -> L, and let K be the field of fractions of the polynomials in the parameters T_s, where T_s goes to phi(t_s). The field L is generated over K by the finitely many integral elements x_j = phi(X_j), so L = K(y) by the theorem of the primitive element. Multiply y by a denominator; then y = phi(g) for a polynomial g. Let f be the minimal polynomial of y over K. It is separable, so u f + v f' = 1 with polynomials u, v over K. Write x_j = a_j(y). There is a polynomial b, not 0, in the parameters such that f, u, v and all a_j have their coefficients in the ring O of the fractions with a power of b as denominator (clear). At a point tau with b(tau) not 0 each element of O has a value. As f is monic, a polynomial over O that is 0 at y is a multiple of f over O.
If eta is a real root of f_tau, then the point x with x_j = a_(j,tau)(eta) is a zero of I, with t(x) = tau and g(x) = eta: each of these identities holds at y in L, so it is a multiple of f. If x is a zero of I and tau = t(x) has b(tau) not 0, then g(x) is a root of f_tau and x_j = a_(j,tau)(g(x)): clear the denominators in the identity in L; it is then an identity modulo I between polynomials in X, and it can be evaluated at x. The polynomial f_tau is monic of the degree of f, and u f + v f' = 1 shows that its roots are simple. All values are quotients of polynomials in tau with a power of b(tau) below, so they are continuous.

=== STATEMENTS
* struct : Let phi be a ring homomorphism from the real polynomials in finitely many variables X_j to a field L, let t_s be such polynomials, let K be a field of fractions of the polynomial ring in the T_s, and let L be a field over K in which T_s goes to phi(t_s). If each phi(X_j) is integral over K and these elements generate L over K, then there are a non-zero polynomial b in the T_s, a number m, a polynomial g in the X_j, and for each point tau real polynomials F_tau and a_(j,tau), such that: if b(tau) is not 0, F_tau is monic of degree m without a multiple real root; if x is a common real zero of the kernel of phi and b is not 0 at tau = t(x), then g(x) is a root of F_tau and x_j = a_(j,tau)(g(x)) for all j; if b(tau) is not 0 and eta is a real root of F_tau, then the point with the coordinates a_(j,tau)(eta) is a common zero of the kernel, with t(x) = tau and g(x) = eta; and F_tau(eta), its derivative and a_(j,tau)(eta) are continuous in (tau, eta) where b(tau) is not 0.
-/

/-! # Class parity: alg

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Spc

open Set

section

variable {σ ν : Type} {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial σ ℝ) K] [IsFractionRing (MvPolynomial σ ℝ) K] [Algebra K L]

/-- finitely many polynomials over K have a common denominator -/
theorem desc {S : Set (Polynomial K)} (hS : S.Finite) : ∃ b : MvPolynomial σ ℝ, b ≠ 0 ∧ ∀ p ∈ S, ∀ n, ∃ c : MvPolynomial σ ℝ, algebraMap _ K c = algebraMap _ K b * p.coeff n := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial σ ℝ)) (hS.toFinset.biUnion fun p => p.support.image p.coeff)
  refine ⟨b.1, nonZeroDivisors.ne_zero b.2, fun p hp n => ?_⟩
  by_cases q : p.coeff n = 0
  · exact ⟨0, by rw [q]; simp⟩
  · obtain ⟨c, hc⟩ := hb (p.coeff n) (Finset.mem_biUnion.2 ⟨p, hS.mem_toFinset.2 hp, Finset.mem_image.2 ⟨n, Polynomial.mem_support_iff.2 q, rfl⟩⟩)
    exact ⟨c, by rw [hc, Algebra.smul_def]⟩

variable (b : MvPolynomial σ ℝ)

/-- the value at a point where b is not 0 -/
noncomputable def ev (τ : σ → ℝ) (h : MvPolynomial.eval τ b ≠ 0) : Localization.Away b →+* ℝ := IsLocalization.Away.lift b (g := MvPolynomial.eval τ) (isUnit_iff_ne_zero.2 h)

theorem ev_map (τ : σ → ℝ) (h : MvPolynomial.eval τ b ≠ 0) (p : MvPolynomial σ ℝ) : ev b τ h (algebraMap _ _ p) = MvPolynomial.eval τ p := IsLocalization.Away.lift_eq _ _ _

open Classical in
/-- the polynomial at the parameter point τ -/
noncomputable def at' (p : Polynomial (Localization.Away b)) (τ : σ → ℝ) : Polynomial ℝ := if h : MvPolynomial.eval τ b ≠ 0 then p.map (ev b τ h) else 0

theorem at_eq (p : Polynomial (Localization.Away b)) {τ : σ → ℝ} (h : MvPolynomial.eval τ b ≠ 0) : at' b p τ = p.map (ev b τ h) := dite_eq_left h

theorem at_cont (p : Polynomial (Localization.Away b)) : ContinuousOn (fun q : (σ → ℝ) × ℝ => (at' b p q.1).eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} := by
  have k : ∀ i, ∃ (n : ℕ) (a : MvPolynomial σ ℝ), ∀ (τ : σ → ℝ) (h : MvPolynomial.eval τ b ≠ 0), ev b τ h (p.coeff i) = MvPolynomial.eval τ a / MvPolynomial.eval τ b ^ n := fun i => by
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj b (p.coeff i)
    refine ⟨n, a, fun τ h => ?_⟩
    rw [eq_div_iff (pow_ne_zero _ h), ← ev_map b τ h a, ← e, map_mul, map_pow, ev_map]
  choose n a h using k
  have c : ∀ r : MvPolynomial σ ℝ, Continuous fun q : (σ → ℝ) × ℝ => MvPolynomial.eval q.1 r := fun r => (MvPolynomial.continuous_eval r).comp continuous_fst
  have : ContinuousOn (fun q : (σ → ℝ) × ℝ => ∑ i ∈ Finset.range (p.natDegree + 1), MvPolynomial.eval q.1 (a i) / MvPolynomial.eval q.1 b ^ n i * q.2 ^ i) {q | MvPolynomial.eval q.1 b ≠ 0} :=
    continuousOn_finsetSum _ fun i _ => ((c _).continuousOn.div ((c _).pow _).continuousOn fun q hq => pow_ne_zero _ hq).mul (continuous_snd.pow i).continuousOn
  refine this.congr fun q hq => ?_
  show (at' b p q.1).eval q.2 = _
  rw [at_eq b p hq, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- clear the denominators of a polynomial over O -/
theorem clear (e : Polynomial (Localization.Away b)) : ∃ (n : ℕ) (E : Polynomial (MvPolynomial σ ℝ)), E.map (algebraMap _ (Localization.Away b)) = Polynomial.C (algebraMap _ _ b ^ n) * e := by
  induction e using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, E, h1⟩ := hp
    obtain ⟨m, F, h2⟩ := hq
    refine ⟨n + m, Polynomial.C (b ^ m) * E + Polynomial.C (b ^ n) * F, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, h1, h2]
    simp only [map_pow, pow_add, map_mul]; ring
  | monomial i z =>
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj b z
    refine ⟨n, Polynomial.monomial i a, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, ← h, mul_comm]

/-- GENERIC POINTS OF A PRIME IDEAL -/
theorem struct [Finite ν] (φ : MvPolynomial ν ℝ →+* L) (t : σ → MvPolynomial ν ℝ) (hc : ∀ p : MvPolynomial σ ℝ, algebraMap K L (algebraMap _ K p) = φ (MvPolynomial.aeval t p))
    (hint : ∀ j, IsIntegral K (φ (MvPolynomial.X j))) (hgen : Algebra.adjoin K (range fun j => φ (MvPolynomial.X j)) = ⊤) :
    ∃ (b : MvPolynomial σ ℝ) (m : ℕ) (F : (σ → ℝ) → Polynomial ℝ) (a : ν → (σ → ℝ) → Polynomial ℝ) (g : MvPolynomial ν ℝ), b ≠ 0 ∧
      (∀ τ, MvPolynomial.eval τ b ≠ 0 → (F τ).Monic ∧ (F τ).natDegree = m ∧ ∀ η, (F τ).eval η = 0 → (F τ).derivative.eval η ≠ 0) ∧
      (∀ x : ν → ℝ, (∀ p, φ p = 0 → MvPolynomial.eval x p = 0) → MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) b ≠ 0 →
        (F fun s => MvPolynomial.eval x (t s)).eval (MvPolynomial.eval x g) = 0 ∧ ∀ j, (a j fun s => MvPolynomial.eval x (t s)).eval (MvPolynomial.eval x g) = x j) ∧
      (∀ τ η, MvPolynomial.eval τ b ≠ 0 → (F τ).eval η = 0 → (∀ p, φ p = 0 → MvPolynomial.eval (fun j => (a j τ).eval η) p = 0) ∧
        (∀ s, MvPolynomial.eval (fun j => (a j τ).eval η) (t s) = τ s) ∧ MvPolynomial.eval (fun j => (a j τ).eval η) g = η) ∧
      ContinuousOn (fun q : (σ → ℝ) × ℝ => (F q.1).eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} ∧
      ContinuousOn (fun q : (σ → ℝ) × ℝ => (F q.1).derivative.eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} ∧
      ∀ j, ContinuousOn (fun q : (σ → ℝ) × ℝ => (a j q.1).eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} := by
  have := Fintype.ofFinite ν
  have injK : Function.Injective (algebraMap (MvPolynomial σ ℝ) K) := IsFractionRing.injective _ _
  have : CharZero K := charZero_of_injective_algebraMap injK
  have fin : Module.Finite K L := by
    have h := fg_adjoin_of_finite (R := K) (finite_range fun j => φ (MvPolynomial.X j)) (by rintro _ ⟨j, rfl⟩; exact hint j)
    rw [hgen] at h
    exact ⟨by simpa using h⟩
  -- each element of L is a polynomial over a denominator
  have clr : ∀ l : L, ∃ (c : MvPolynomial σ ℝ) (g : MvPolynomial ν ℝ), c ≠ 0 ∧ algebraMap K L (algebraMap _ K c) * l = φ g := fun l => by
    have hl : l ∈ Algebra.adjoin K (range fun j => φ (MvPolynomial.X j)) := by rw [hgen]; trivial
    induction hl using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨1, MvPolynomial.X j, one_ne_zero, by simp⟩
    | algebraMap r =>
      obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ ℝ) r
      have hd' := nonZeroDivisors.ne_zero hd
      refine ⟨d, MvPolynomial.aeval t n, hd', ?_⟩
      rw [← hc, ← map_mul, mul_div_cancel₀ _ (fun h => hd' (injK (by rw [h, map_zero])))]
    | add x y _ _ hx hy =>
      obtain ⟨c, g, h1, h2⟩ := hx
      obtain ⟨c', g', h1', h2'⟩ := hy
      refine ⟨c * c', MvPolynomial.aeval t c' * g + MvPolynomial.aeval t c * g', mul_ne_zero h1 h1', ?_⟩
      rw [map_add, map_mul φ, map_mul φ, ← h2, ← h2', ← hc, ← hc, map_mul, map_mul]; ring
    | mul x y _ _ hx hy =>
      obtain ⟨c, g, h1, h2⟩ := hx
      obtain ⟨c', g', h1', h2'⟩ := hy
      refine ⟨c * c', g * g', mul_ne_zero h1 h1', ?_⟩
      rw [map_mul φ, ← h2, ← h2', map_mul, map_mul]; ring
  -- a primitive element that is a polynomial
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨c, g, hc0, hg⟩ := clr α
  have hα' : Algebra.adjoin K {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), hα]; rfl
  have gen : ∀ l : L, ∃ p : Polynomial K, Polynomial.aeval (φ g) p = l := fun l => by
    have h1 : α ∈ Algebra.adjoin K {φ g} := by
      have e : α = (algebraMap _ K c)⁻¹ • φ g := by
        have h0 : algebraMap (MvPolynomial σ ℝ) K c ≠ 0 := fun h => hc0 (injK (by rw [h, map_zero]))
        rw [← hg, Algebra.smul_def, map_inv₀, ← mul_assoc, inv_mul_cancel₀ (by simpa using h0), one_mul]
      rw [e]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _
    have h2 : (⊤ : Subalgebra K L) ≤ Algebra.adjoin K {φ g} := by rw [← hα']; exact Algebra.adjoin_le (by simpa using h1)
    have h3 : l ∈ Algebra.adjoin K {φ g} := h2 trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h3
    exact h3
  have iy : IsIntegral K (φ g) := Algebra.IsIntegral.isIntegral _
  obtain ⟨u0, v0, huv⟩ := (minpoly.irreducible iy).separable
  choose a0 ha0 using fun j => gen (φ (MvPolynomial.X j))
  obtain ⟨b, hb0, hb⟩ := desc (σ := σ) (S := {minpoly K (φ g), u0, v0} ∪ range a0) ((by simp : ({minpoly K (φ g), u0, v0} : Set (Polynomial K)).Finite).union (finite_range a0))
  have bK : algebraMap (MvPolynomial σ ℝ) K b ≠ 0 := fun h => hb0 (injK (by rw [h, map_zero]))
  let ι : Localization.Away b →+* K := IsLocalization.Away.lift b (g := algebraMap _ K) (isUnit_iff_ne_zero.2 bK)
  have ι_map : ∀ p, ι (algebraMap _ _ p) = algebraMap _ K p := fun p => IsLocalization.Away.lift_eq _ _ _
  have ι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj b z
    have : a = 0 := injK (by rw [← ι_map, ← e, map_mul, hz, zero_mul, map_zero])
    rw [this, map_zero] at e
    exact ((IsLocalization.Away.algebraMap_isUnit b).pow n).mul_left_eq_zero.1 e
  have low : ∀ p ∈ ({minpoly K (φ g), u0, v0} ∪ range a0 : Set (Polynomial K)), ∃ q : Polynomial (Localization.Away b), q.map ι = p := fun p hp => by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := hb p hp n
    obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).exists_right_inv
    refine ⟨algebraMap _ _ c * w, ?_⟩
    have hw' := congrArg ι hw
    rw [map_mul, ι_map, map_one] at hw'
    rw [map_mul, ι_map, hc, mul_right_comm, hw', one_mul]
  obtain ⟨f, hf⟩ := low _ (.inl (.inl rfl))
  obtain ⟨u, hu⟩ := low u0 (.inl (.inr (.inl rfl)))
  obtain ⟨v, hv⟩ := low v0 (.inl (.inr (.inr rfl)))
  choose a ha using fun j => low (a0 j) (.inr ⟨j, rfl⟩)
  have fm : f.Monic := Polynomial.monic_of_injective ι_inj (by rw [hf]; exact minpoly.monic iy)
  have sep : u * f + v * Polynomial.derivative f = 1 := Polynomial.map_injective ι ι_inj (by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, hf, hu, hv, Polynomial.map_one]; exact huv)
  let ψ : Localization.Away b →+* L := (algebraMap K L).comp ι
  have ψ_map : ∀ p, ψ (algebraMap _ _ p) = φ (MvPolynomial.aeval t p) := fun p => by rw [← hc, ← ι_map]; rfl
  have val : ∀ e : Polynomial (Localization.Away b), e.eval₂ ψ (φ g) = Polynomial.aeval (φ g) (e.map ι) := fun e => by rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have dvd : ∀ e : Polynomial (Localization.Away b), e.eval₂ ψ (φ g) = 0 → f ∣ e := fun e he => by
    rw [← Polynomial.map_dvd_map ι ι_inj fm, hf]
    exact minpoly.dvd _ _ (by rw [← val]; exact he)
  let Φ : MvPolynomial ν ℝ →+* Polynomial (Localization.Away b) := MvPolynomial.eval₂Hom (Polynomial.C.comp ((algebraMap (MvPolynomial σ ℝ) (Localization.Away b)).comp MvPolynomial.C)) a
  have hΦ : ∀ p, (Φ p).eval₂ ψ (φ g) = φ p := fun p => by
    have : (Polynomial.eval₂RingHom ψ (φ g)).comp Φ = φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
      · simp only [Φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ψ_map, MvPolynomial.aeval_C]; rfl
      · simp only [Φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_eval₂RingHom]
        rw [val, ha, ha0]
    exact congrArg (fun F : MvPolynomial ν ℝ →+* L => F p) this
  have evΦ : ∀ τ (h : MvPolynomial.eval τ b ≠ 0) (η : ℝ) p, ((Φ p).map (ev b τ h)).eval η = MvPolynomial.eval (fun j => ((a j).map (ev b τ h)).eval η) p := fun τ h η p => by
    have : (Polynomial.eval₂RingHom (ev b τ h) η).comp Φ = MvPolynomial.eval (fun j => ((a j).map (ev b τ h)).eval η) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
      · simp only [Φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ev_map, MvPolynomial.eval_C]
      · simp only [Φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_eval₂RingHom, MvPolynomial.eval_X, Polynomial.eval_map]
    rw [Polynomial.eval_map]
    exact congrArg (fun F : MvPolynomial ν ℝ →+* ℝ => F p) this
  have root0 : ∀ τ (h : MvPolynomial.eval τ b ≠ 0) (η : ℝ), (f.map (ev b τ h)).eval η = 0 → ∀ e : Polynomial (Localization.Away b), e.eval₂ ψ (φ g) = 0 → (e.map (ev b τ h)).eval η = 0 := fun τ h η h0 e he => by
    obtain ⟨q, rfl⟩ := dvd e he
    rw [Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
  -- (R1): an identity in L holds at each zero of the ideal
  have pt : ∀ x : ν → ℝ, (∀ p, φ p = 0 → MvPolynomial.eval x p = 0) → ∀ (h : MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) b ≠ 0) (e : Polynomial (Localization.Away b)) (z : MvPolynomial ν ℝ),
      e.eval₂ ψ (φ g) = φ z → (e.map (ev b _ h)).eval (MvPolynomial.eval x g) = MvPolynomial.eval x z := fun x hx h e z he => by
    obtain ⟨n, E, hE⟩ := clear b e
    have tx : ∀ p : MvPolynomial σ ℝ, MvPolynomial.eval x (MvPolynomial.aeval t p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) p := fun p => by
      have : (MvPolynomial.eval x).comp (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom = MvPolynomial.eval fun s => MvPolynomial.eval x (t s) :=
        MvPolynomial.ringHom_ext (fun r => by simp) fun s => by simp
      exact congrArg (fun F : MvPolynomial σ ℝ →+* ℝ => F p) this
    have k1 : φ (E.eval₂ (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom g - MvPolynomial.aeval t b ^ n * z) = 0 := by
      have q : φ (E.eval₂ (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom g) = (E.map (algebraMap _ (Localization.Away b))).eval₂ ψ (φ g) := by
        rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
        congr 1
        exact RingHom.ext fun p => (ψ_map p).symm
      rw [map_sub, q, hE, Polynomial.eval₂_mul, Polynomial.eval₂_C, he, map_mul, map_pow, map_pow, ψ_map, sub_self]
    have k2 := hx _ k1
    have q : MvPolynomial.eval x (E.eval₂ (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom g) = ((E.map (algebraMap _ (Localization.Away b))).map (ev b _ h)).eval (MvPolynomial.eval x g) := by
      rw [Polynomial.hom_eval₂, Polynomial.eval_map, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun p => by rw [RingHom.comp_apply, RingHom.comp_apply, ev_map]; exact tx p
    rw [map_sub, q, hE, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C, map_pow, ev_map, map_mul, map_pow, tx, ← mul_sub, mul_eq_zero, sub_eq_zero] at k2
    exact k2.resolve_left (pow_ne_zero _ h)
  refine ⟨b, f.natDegree, at' b f, fun j => at' b (a j), g, hb0, fun τ h => ?_, fun x hx h => ?_, fun τ η h h0 => ?_, at_cont b f, ?_, fun j => at_cont b (a j)⟩
  · rw [at_eq b f h]
    refine ⟨fm.map _, fm.natDegree_map _, fun η h0 h1 => ?_⟩
    have := congrArg (fun e => (e.map (ev b τ h)).eval η) sep
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, h0, ← Polynomial.derivative_map, h1, Polynomial.map_one, Polynomial.eval_one] at this
    norm_num at this
  · refine ⟨?_, fun j => ?_⟩
    · rw [at_eq b f h, pt x hx h f 0 (by rw [val, hf, minpoly.aeval, map_zero]), map_zero]
    · show (at' b (a j) _).eval _ = _
      rw [at_eq b _ h, pt x hx h (a j) (MvPolynomial.X j) (by rw [val, ha, ha0]), MvPolynomial.eval_X]
  · rw [at_eq b f h] at h0
    simp only [at_eq b _ h]
    refine ⟨fun p hp => ?_, fun s => ?_, ?_⟩
    · rw [← evΦ]; exact root0 τ h η h0 _ (by rw [hΦ, hp])
    · have := root0 τ h η h0 (Φ (t s) - Polynomial.C (algebraMap _ _ (MvPolynomial.X s))) (by rw [Polynomial.eval₂_sub, hΦ, Polynomial.eval₂_C, ψ_map, MvPolynomial.aeval_X, sub_self])
      rw [Polynomial.map_sub, Polynomial.eval_sub, evΦ, Polynomial.map_C, Polynomial.eval_C, ev_map, MvPolynomial.eval_X, sub_eq_zero] at this
      exact this
    · have := root0 τ h η h0 (Φ g - Polynomial.X) (by rw [Polynomial.eval₂_sub, hΦ, Polynomial.eval₂_X, sub_self])
      rw [Polynomial.map_sub, Polynomial.eval_sub, evΦ, Polynomial.map_X, Polynomial.eval_X, sub_eq_zero] at this
      exact this
  · refine (at_cont b (Polynomial.derivative f)).congr fun q hq => ?_
    show (Polynomial.derivative (at' b f q.1)).eval q.2 = _
    show _ = (at' b (Polynomial.derivative f) q.1).eval q.2
    rw [at_eq b _ hq, at_eq b _ hq, Polynomial.derivative_map]

end

end PT4.Spc
