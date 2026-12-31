/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.NamelessIntro
public import Library.NamelessSpaces.BasicModel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem A (iii) of "Projective realization spaces of unlabeled polytopes and equivariant universality": the shape space without names as a bounded set

=== HAND PROOF
Printed: Theorem A, part (iii). For each polytope P the shape space without names is locally compact and homeomorphic to a bounded semialgebraic set over ℚ that is open in its closure.

1. A closed model. By the description with slack matrices, the shape space with names is homeomorphic to a basic set S, and the finite group A = Aut(P) acts on S by regular maps. So S is equivariantly homeomorphic to a closed basic set Ŝ ⊂ ℝⁿ on which A permutes the coordinates. The shape space without names is the quotient by A, so it is homeomorphic to Ŝ/A.

2. The orbit polynomial. For y in Ŝ let q(y) be the list of the coefficients of the product, over all α in A, of t - Σ u_i (αy)_i. This is a polynomial in t and u_1, ..., u_n. It is the same for all points of an orbit. By unique factorization it determines its factors, so it determines the orbit. The coefficients also determine the sum of the squares of the numbers (αy)_i over α in A, for each i.

3. q is closed. Let y_j be points in a closed subset of Ŝ such that q(y_j) converges. By part 2 the y_j are bounded. So a subsequence converges to a point y of the closed subset, and q(y) is the limit. So q is a closed map, and it induces a homeomorphism from Ŝ/A to the closed set q(Ŝ).

4. The ball. The map x ↦ x / √(1 + |x|²) is a homeomorphism from ℝ^m to the open unit ball. It takes q(Ŝ) to a set B that is closed in the open ball. By the theorem of Tarski and Seidenberg q(Ŝ) and B are semialgebraic over ℚ. So B is bounded, locally compact and open in its closure.

=== STATEMENTS
* closed_model : parts 1 to 3. The shape space without names is homeomorphic to a closed set in some ℝ^m that is semialgebraic over ℚ.
* ball_model : part 4 for each closed set that is semialgebraic over ℚ.
* oq_sep, oq_sq, oq_closed : the three properties of q.
Differences between the proof above and Lean: (1) Lean shows that q is closed by "the preimage of a compact set is compact". (2) Lean reads the sum of the squares from the coefficients of the polynomial for t = 1. So the group with one element needs no separate case.
-/

open Module PT4.G Set Topology MvPolynomial
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Sa (SemiAlg)
open PT4.Grp (combAut)

namespace Short4.A

/-! ### regular maps are basic maps -/
theorem reg_basic {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : Basic S) {f : S → μ → ℝ} (hf : ∀ j, Reg (Subtype.val : S → ν → ℝ) fun y => f y j) : PT4.Equi.BasicMap f := by
  choose p q h using hf
  refine ⟨continuous_pi fun j => PT4.G.Reg.continuous continuous_subtype_val ⟨p j, q j, h j⟩, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  have b : ∀ j : μ, Basic {x : ν ⊕ (PEmpty ⊕ μ) → ℝ | x (.inr (.inr j)) * aeval (fun i => x (.inl i)) (q j) = aeval (fun i => x (.inl i)) (p j)} := fun j =>
    ⟨{X (.inr (.inr j)) * rename .inl (q j) - rename .inl (p j)}, ∅, by ext x; simp [sub_eq_zero, aeval_rename, Function.comp_def]⟩
  refine (congrArg Basic ?_).mp (PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hS fun i => (.inl i : ν ⊕ (PEmpty ⊕ μ))) (PT4.Equi.Basic.iInter b))
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨_, h1⟩, funext fun i => ?_⟩
    rcases i with i | i | i
    · rfl
    · exact i.elim
    · exact ((h i ⟨_, h1⟩).2).trans ((div_eq_iff (h i ⟨_, h1⟩).1).2 (h2 i).symm)
  · rintro ⟨y, rfl⟩
    exact ⟨y.2, fun j => (eq_div_iff (h j y).1).1 (h j y).2⟩

/-! ### the orbit polynomial -/
section orb
variable {A st : Type} [Group A] [Fintype A] [Fintype st] (π : A →* Equiv.Perm st)

/-- the product of the t - sum_i u_i (a x)_i over a in A; t = X none, u_i = X (some i), and the coefficients are polynomials in x -/
noncomputable def oP : MvPolynomial (Option st) (MvPolynomial st ℚ) := ∏ a : A, (X none - ∑ i : st, C (X ((π a).symm i)) * X (some i))

/-- the orbit polynomial of the point x -/
noncomputable def oR (x : st → ℝ) : MvPolynomial (Option st) ℝ := ∏ a : A, (X none - ∑ i : st, C (x ((π a).symm i)) * X (some i))

theorem oP_map (x : st → ℝ) : map (aeval x : MvPolynomial st ℚ →ₐ[ℚ] ℝ).toRingHom (oP π) = oR π x := by
  simp [oP, oR, map_prod, map_sum]

/-- q(x): the list of the coefficients -/
noncomputable def oq (x : st → ℝ) : (oP π).support → ℝ := fun m => aeval x ((oP π).coeff m.1)

theorem oq_coeff (x : st → ℝ) (m : (oP π).support) : oq π x m = (oR π x).coeff m.1 := by rw [← oP_map, coeff_map]; rfl

theorem oR_sum (x : st → ℝ) : oR π x = ∑ m : (oP π).support, monomial m.1 (oq π x m) := by
  classical
  rw [← oP_map]
  ext m
  rw [coeff_sum]
  simp only [coeff_monomial, coeff_map]
  by_cases hm : m ∈ (oP π).support
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : (oP π).support) (fun b _ hb => ite_eq_right fun h => hb (Subtype.ext h)) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]; rfl
  · rw [notMem_support_iff.1 hm, map_zero]
    exact (Finset.sum_eq_zero fun b _ => ite_eq_right fun (h : b.1 = m) => hm (h ▸ b.2)).symm

theorem oq_cont : Continuous (oq π) := continuous_pi fun _ => PT4.G.aeval_cont _

/-- the polynomial is invariant -/
theorem oq_inv (x : st → ℝ) (g : A) : oq π (fun i => x ((π g).symm i)) = oq π x := by
  funext m
  rw [oq_coeff, oq_coeff]
  refine congrArg (fun q : MvPolynomial (Option st) ℝ => q.coeff m.1) ?_
  refine Fintype.prod_equiv (Equiv.mulRight g) _ _ fun a => ?_
  show _ = X none - ∑ i : st, C (x ((π (a * g)).symm i)) * X (some i)
  rw [map_mul]; rfl

/-- unique factorization recovers the orbit -/
theorem oq_sep {x y : st → ℝ} (h : oq π x = oq π y) : ∃ a : A, ∀ i, y i = x ((π a).symm i) := by
  classical
  have h0 : oR π x = oR π y := by rw [oR_sum, oR_sum, h]
  have h1 : (X none - ∑ i : st, C (y ((π 1).symm i)) * X (some i) : MvPolynomial (Option st) ℝ) ∣ oR π x := h0 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ (1 : A))
  -- put t = the linear form of y
  have h2 := map_dvd (aeval (fun o : Option st => o.elim (∑ i, C (y i) * X i) X) : MvPolynomial (Option st) ℝ →ₐ[ℝ] MvPolynomial st ℝ) h1
  have h3 : (aeval (fun o : Option st => o.elim (∑ i, C (y i) * X i) X) : MvPolynomial (Option st) ℝ →ₐ[ℝ] MvPolynomial st ℝ) (X none - ∑ i : st, C (y ((π 1).symm i)) * X (some i)) = 0 := by
    have h5 : ∀ i, (Equiv.symm (π 1)) i = i := fun i => by rw [map_one]; rfl
    simp [algebraMap_eq, h5, -map_one]
  rw [h3, zero_dvd_iff, oR, map_prod] at h2
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h2
  refine ⟨a, fun i => ?_⟩
  have h4 := congrArg (fun p : MvPolynomial st ℝ => p.coeff (Finsupp.single i 1)) ha
  simp [algebraMap_eq, coeff_C_mul, coeff_X, Finsupp.single_left_inj] at h4
  linarith

/-- the first coefficients of the product of the 1 - z_a T -/
theorem coeffs12 {α : Type} [DecidableEq α] (s : Finset α) (z : α → ℝ) : (∏ a ∈ s, (1 - Polynomial.C (z a) * Polynomial.X)).coeff 0 = 1 ∧
    ∑ a ∈ s, z a ^ 2 = (∏ a ∈ s, (1 - Polynomial.C (z a) * Polynomial.X)).coeff 1 ^ 2 - 2 * (∏ a ∈ s, (1 - Polynomial.C (z a) * Polynomial.X)).coeff 2 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    set Q := ∏ a ∈ s, (1 - Polynomial.C (z a) * Polynomial.X)
    have e : ∀ n, ((1 - Polynomial.C (z b) * Polynomial.X) * Q).coeff (n + 1) = Q.coeff (n + 1) - z b * Q.coeff n := fun n => by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have e0 : ((1 - Polynomial.C (z b) * Polynomial.X) * Q).coeff 0 = Q.coeff 0 := by simp [Polynomial.mul_coeff_zero]
    rw [e0, e 0, e 1, ih.1, ih.2]
    exact ⟨rfl, by ring⟩

/-- t = 1, u = T e_i -/
noncomputable def sb (i : st) : MvPolynomial (Option st) ℝ →ₐ[ℝ] Polynomial ℝ := by
  classical exact aeval fun o => o.elim 1 fun j => if j = i then Polynomial.X else 0

/-- the coefficient number n of the polynomial for u = e_i, read off the list -/
noncomputable def rd (i : st) (n : ℕ) (c : (oP π).support → ℝ) : ℝ := ∑ m, c m * (sb i (monomial m.1 1)).coeff n

theorem rd_cont (i : st) (n : ℕ) : Continuous (rd π i n) := continuous_finsetSum _ fun m _ => (continuous_apply m).mul continuous_const

/-- the sum of the squares over the orbit is a function of the coefficients -/
theorem oq_sq (x : st → ℝ) (i : st) : ∑ a : A, x ((π a).symm i) ^ 2 = rd π i 1 (oq π x) ^ 2 - 2 * rd π i 2 (oq π x) := by
  classical
  have h1 : sb i (oR π x) = ∏ a : A, (1 - Polynomial.C (x ((π a).symm i)) * Polynomial.X) := by
    rw [oR, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    have : ∀ r : ℝ, sb i (C r) = Polynomial.C r := fun r => by simp [sb]
    simp [map_sum, this]
    simp [sb]
  have h2 : ∀ n, rd π i n (oq π x) = (sb i (oR π x)).coeff n := fun n => by
    rw [oR_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : monomial m.1 (oq π x m) = oq π x m • monomial m.1 (1 : ℝ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Polynomial.coeff_smul, smul_eq_mul]
  rw [h2, h2, h1]
  exact (coeffs12 _ _).2

/-- q is a closed map -/
theorem oq_closed : IsClosedMap (oq π) := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨oq_cont π, fun K hK => ?_⟩).isClosedMap
  have hc : Continuous fun c => ∑ i : st, |rd π i 1 c ^ 2 - 2 * rd π i 2 c| := continuous_finsetSum _ fun i _ => (((rd_cont π i 1).pow 2).sub (continuous_const.mul (rd_cont π i 2))).abs
  obtain ⟨B, hB⟩ := (hK.image hc).bddAbove
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (oq_cont π)) ((Metric.isBounded_closedBall (x := (0 : st → ℝ)) (r := |B| + 1)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ∑ i : st, |rd π i 1 (oq π x) ^ 2 - 2 * rd π i 2 (oq π x)| ≤ B := hB ⟨_, hx, rfl⟩
  have h2 := (Finset.single_le_sum (f := fun i => |rd π i 1 (oq π x) ^ 2 - 2 * rd π i 2 (oq π x)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h1
  have h3 : x i ^ 2 ≤ B := by
    have h4 := Finset.single_le_sum (f := fun a : A => x ((π a).symm i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)
    rw [oq_sq] at h4
    have h5 : x ((π 1).symm i) = x i := by rw [map_one]; rfl
    simp only [h5] at h4
    exact h4.trans ((le_abs_self _).trans h2)
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x i), sq_abs (x i), le_abs_self B, abs_nonneg B]

end orb

/-! ### the open unit ball -/
section ball
variable {κ : Type} [Fintype κ]

/-- x / √(1 + |x|²) -/
noncomputable def bl (x : κ → ℝ) : κ → ℝ := fun i => (√(1 + ∑ j, x j ^ 2))⁻¹ * x i
/-- the inverse map -/
noncomputable def ub (w : κ → ℝ) : κ → ℝ := fun i => (√(1 - ∑ j, w j ^ 2))⁻¹ * w i

theorem bl_pos (x : κ → ℝ) : 0 < 1 + ∑ j, x j ^ 2 := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i); linarith

theorem bl_sum (x : κ → ℝ) : 1 - ∑ j, bl x j ^ 2 = (1 + ∑ j, x j ^ 2)⁻¹ := by
  have h := bl_pos x
  simp only [bl, mul_pow, inv_pow, Real.sq_sqrt h.le]
  rw [← Finset.mul_sum]; field_simp; ring

theorem ub_bl (x : κ → ℝ) : ub (bl x) = x := by
  have h := Real.sqrt_pos.2 (bl_pos x)
  funext i
  show (√(1 - ∑ j, bl x j ^ 2))⁻¹ * ((√(1 + ∑ j, x j ^ 2))⁻¹ * x i) = x i
  rw [bl_sum, Real.sqrt_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

theorem bl_ub {w : κ → ℝ} (hw : ∑ j, w j ^ 2 < 1) : bl (ub w) = w := by
  have h : 0 < 1 - ∑ j, w j ^ 2 := by linarith
  have h' := Real.sqrt_pos.2 h
  have e : 1 + ∑ j, ub w j ^ 2 = (1 - ∑ j, w j ^ 2)⁻¹ := by
    simp only [ub, mul_pow, inv_pow, Real.sq_sqrt h.le]
    rw [← Finset.mul_sum]; field_simp; ring
  funext i
  show (√(1 + ∑ j, ub w j ^ 2))⁻¹ * ((√(1 - ∑ j, w j ^ 2))⁻¹ * w i) = w i
  rw [e, Real.sqrt_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h'.ne', one_mul]

theorem bl_cont : Continuous (bl : (κ → ℝ) → _) := continuous_pi fun i =>
  ((Real.continuous_sqrt.comp (continuous_const.add (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2))).inv₀ fun x => (Real.sqrt_pos.2 (bl_pos x)).ne').mul (continuous_apply i)

theorem ball_open : IsOpen {w : κ → ℝ | ∑ j, w j ^ 2 < 1} := isOpen_lt (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2) continuous_const

theorem ub_cont : ContinuousOn (ub : (κ → ℝ) → _) {w | ∑ j, w j ^ 2 < 1} := continuousOn_pi.2 fun i => by
  refine ContinuousOn.mul (ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_const.sub (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2))).continuousOn fun w hw => ?_) (continuous_apply i).continuousOn
  exact (Real.sqrt_pos.2 (by have : ∑ j, w j ^ 2 < 1 := hw; linarith)).ne'

theorem bl_mem (x : κ → ℝ) : ∑ j, bl x j ^ 2 < 1 := by have := bl_sum x; have := inv_pos.2 (bl_pos x); linarith

/-- the ball image of a closed semialgebraic set -/
theorem ball_model {T : Set (κ → ℝ)} (h1 : SemiAlg T) (h2 : IsClosed T) :
    SemiAlg (bl '' T) ∧ Bornology.IsBounded (bl '' T) ∧ (∃ U, IsOpen U ∧ bl '' T = _root_.closure (bl '' T) ∩ U) ∧ Nonempty (T ≃ₜ (bl '' T : Set (κ → ℝ))) := by
  refine ⟨?_, ?_, ⟨_, ball_open, ?_⟩, ⟨?_⟩⟩
  · -- Tarski-Seidenberg: the points s x with x in T, s > 0, s² (1 + |x|²) = 1
    have b : Basic {z : κ ⊕ Unit → ℝ | z (.inr ()) ^ 2 * (1 + ∑ i, z (.inl i) ^ 2) = 1 ∧ 0 < z (.inr ())} :=
      ⟨{X (.inr ()) ^ 2 * (1 + ∑ i, X (.inl i) ^ 2) - 1}, {X (.inr ())}, by ext z; simp [sub_eq_zero]⟩
    have := PT4.Sa.image_quot (ν := κ) ((h1.preimX (Sum.inl : κ → κ ⊕ Unit)).inter (PT4.Sa.Basic.sa b)) (fun i => X (.inr ()) * X (.inl i)) (fun _ => 1) fun y _ _ => by simp
    convert this using 1
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := Real.sqrt_pos.2 (bl_pos x)
      refine ⟨Sum.elim x fun _ => (√(1 + ∑ j, x j ^ 2))⁻¹, ⟨hx, ?_, inv_pos.2 h⟩, fun i => by simp [bl]⟩
      show (√(1 + ∑ j, x j ^ 2))⁻¹ ^ 2 * (1 + ∑ j, x j ^ 2) = 1
      rw [inv_pow, Real.sq_sqrt (bl_pos x).le, inv_mul_cancel₀ (bl_pos x).ne']
    · rintro ⟨z, ⟨hx, h3, h4⟩, h5⟩
      refine ⟨_, hx, funext fun i => ?_⟩
      have h6 : √(1 + ∑ j, z (.inl j) ^ 2) = (z (.inr ()))⁻¹ := by
        rw [Real.sqrt_eq_iff_mul_self_eq (bl_pos fun j => z (.inl j)).le (inv_nonneg.2 h4.le), ← sq, inv_pow]
        exact (inv_eq_of_mul_eq_one_right h3).symm
      show (√(1 + ∑ j, z (.inl j) ^ 2))⁻¹ * z (.inl i) = v i
      rw [h6, inv_inv, h5 i]; simp
  · refine (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := 1)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h3 := Finset.single_le_sum (f := fun i => bl x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact h3.trans (bl_mem x).le
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨subset_closure ⟨x, hx, rfl⟩, bl_mem x⟩
    · rintro ⟨h3, h4⟩
      refine ⟨ub w, ?_, bl_ub h4⟩
      have h5 : ContinuousAt ub w := ub_cont.continuousAt (ball_open.mem_nhds h4)
      have h6 := h5.continuousWithinAt.mem_closure_image (s := bl '' T) h3
      rw [← image_comp, show (ub ∘ bl : (κ → ℝ) → _) = id from funext ub_bl, image_id, h2.closure_eq] at h6
      exact h6
  · have um : ∀ w : (bl '' T : Set (κ → ℝ)), ub w.1 ∈ T := by rintro ⟨_, x, hx, rfl⟩; simpa only [ub_bl] using hx
    have uc : Continuous fun w : (bl '' T : Set (κ → ℝ)) => ub w.1 := ub_cont.comp_continuous continuous_subtype_val (by rintro ⟨_, x, hx, rfl⟩; exact bl_mem x)
    exact
      { toFun := fun x => ⟨bl x.1, x.1, x.2, rfl⟩
        invFun := fun w => ⟨ub w.1, um w⟩
        left_inv := fun x => Subtype.ext (ub_bl x.1)
        right_inv := by rintro ⟨_, x, hx, rfl⟩; exact Subtype.ext (congrArg bl (ub_bl x))
        continuous_toFun := (bl_cont.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := uc.subtype_mk um }

end ball

/-! ### part (iii) -/
/-- M_0(P) is homeomorphic to a closed semialgebraic set over Q -/
theorem closed_model (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) :
    ∃ (κ : Type) (_ : Fintype κ) (T : Set (κ → ℝ)), SemiAlg T ∧ IsClosed T ∧ Nonempty (Cls0 v ≃ₜ T) := by
  -- S, θ, W from the slack matrices
  obtain ⟨ν, S, G, Θ, hI, -, ⟨c1, c2⟩, b1, W, b2, b3⟩ := G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  have := hI.finν
  have : Finite (combAut v) := inferInstance
  have := Fintype.ofFinite (combAut v)
  let Θh : Cls v ≃ₜ S := ⟨Θ, c1, c2⟩
  -- Aut(P) acts on S by αy = θ(αW(y))
  let _ : MulAction (combAut v) S :=
    { smul := fun α y => Θ (α • Θ.symm y)
      one_smul := fun y => by show Θ ((1 : combAut v) • Θ.symm y) = y; rw [one_smul, Θ.apply_symm_apply]
      mul_smul := fun α β y => by show Θ ((α * β) • Θ.symm y) = Θ (α • Θ.symm (Θ (β • Θ.symm y))); rw [Θ.symm_apply_apply, mul_smul] }
  have sm : ∀ (α : combAut v) (c : Cls v), Θ (α • c) = α • Θ c := fun α c => by show _ = Θ (α • Θ.symm (Θ c)); rw [Θ.symm_apply_apply]
  have rg : ∀ (α : combAut v) n, Reg (Subtype.val : S → ν → ℝ) fun y => ((α • y : S) : ν → ℝ) n := fun α n => by
    have e : (fun y : S => ((α • y : S) : ν → ℝ) n) = fun y => (Θ (cl (PT4.Cor.rn α (W y)))).1 n := funext fun y => by
      show (Θ (α • Θ.symm y)).1 n = _; rw [← b2]; rfl
    rw [e]
    exact PT4.G.Reg.comp' (co' := coord (v := v)) (m := fun y => PT4.Cor.rn α (W y)) (fun p => by
      have : (fun y => coord (PT4.Cor.rn α (W y)) p) = fun y => (W y).1 (α.1.symm p.1) p.2 := funext fun y => by show (PT4.Cor.rn α (W y)).1 p.1 p.2 = _; rw [PT4.Cor.rn_apply']
      rw [this]; exact b3 _ _) (f := fun w => (Θ (cl w)).1 n) (b1 n)
  -- the closed model, with permutations of the coordinates
  obtain ⟨st, fst, T, π, ι, t1, t2, t3, t4, -, -⟩ := PL.N1.lem_model_types (S := S) (fun α : combAut v => reg_basic hI.basic (rg α)) 0 isAlgebraic_zero
  have := Fintype.ofFinite st
  let f : Cls v → (oP π).support → ℝ := fun c => oq π (ι (Θ c)).1
  have fc : Continuous f := (oq_cont π).comp (continuous_subtype_val.comp (ι.continuous.comp c1))
  have fcl : IsClosedMap f := (oq_closed π).comp (t2.isClosedMap_subtype_val.comp (ι.isClosedMap.comp Θh.isClosedMap))
  have ker : ∀ c c', f c = f c' ↔ ∃ α : combAut v, α • c = c' := fun c c' => by
    constructor
    · intro h
      obtain ⟨α, hα⟩ := oq_sep π h
      refine ⟨α, Θ.injective (ι.injective (Subtype.ext (funext fun i => ?_)))⟩
      rw [sm, t4]; exact (hα i).symm
    · rintro ⟨α, rfl⟩
      have : (ι (Θ (α • c))).1 = fun i => (ι (Θ c)).1 ((π α).symm i) := funext fun i => by rw [sm, t4]
      show _ = oq π (ι (Θ (α • c))).1
      rw [this, oq_inv]
  have rgf : range f = oq π '' T := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨_, (ι (Θ c)).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := ι.surjective ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Θ.surjective y
      exact ⟨c, by show oq π (ι (Θ c)).1 = _; rw [hy]⟩
  -- the induced map on S/A
  obtain ⟨H, -⟩ := PL.N1.lem_forget (v := v)
  let fb : MulAction.orbitRel.Quotient (combAut v) (Cls v) → range f := Quotient.lift (s := MulAction.orbitRel _ _) (fun c => ⟨f c, c, rfl⟩) fun a b hab => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
    exact Subtype.ext ((ker _ _).2 ⟨g, hg⟩).symm
  have fbc : Continuous fb := Continuous.quotient_lift (fc.subtype_mk _) _
  have fbb : Function.Bijective fb := by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      obtain ⟨g, hg⟩ := (ker _ _).1 (congrArg Subtype.val h)
      exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)).symm
    · rintro ⟨_, c, rfl⟩; exact ⟨Quotient.mk _ c, rfl⟩
  have fbcl : IsClosedMap fb := fun Z hZ => by
    have e : fb '' Z = Subtype.val ⁻¹' (f '' ((fun c => Quotient.mk (MulAction.orbitRel _ _) c) ⁻¹' Z)) := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Quotient.exists_rep x
        exact ⟨c, hx, rfl⟩
      · rintro ⟨c, hc, h⟩; exact ⟨_, hc, Subtype.ext h⟩
    rw [e]
    exact (fcl _ (hZ.preimage continuous_quotient_mk')).preimage continuous_subtype_val
  refine ⟨_, inferInstance, range f, ?_, fcl.isClosed_range, ⟨H.symm.trans ((Equiv.ofBijective fb fbb).toHomeomorphOfContinuousClosed fbc fbcl)⟩⟩
  -- Tarski-Seidenberg
  rw [rgf]
  have := PT4.Sa.image_quot (ν := (oP π).support) (PT4.Sa.Basic.sa t1) (fun m => (oP π).coeff m.1) (fun _ => 1) fun y _ _ => by simp
  convert this using 1
  ext z
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, fun i => by rw [← e]; simp [oq]⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, funext fun i => by rw [e i]; simp [oq]⟩⟩

end Short4.A
