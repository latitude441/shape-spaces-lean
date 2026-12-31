/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.StepFormula

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE COMPACT PART OF LEMMA 13: `compactSteps : CompactSteps`: on a compact set a null-homotopic map to SO(3) is joined to 1 by finitely many small steps, each near a matrix of polynomials over Q.

(1) SO(3) is path connected: the elements joined to 1 are a subgroup, which contains the rotations about the axes 3 and 2 (move the angle to 0). For g in SO(3) a rotation about axis 3 and then one about axis 2 take the third column to e_3; the result is a rotation about axis 3.
(2) So M is homotopic to the constant 1: a continuous G on [0,1] x C with G(0,y) = 1, G(1,y) = M(y). [0,1] x C is compact, so G is uniformly continuous: take m with 1/m < d and R_k = G(min(k/m,1), .). For k >= m this is M.
(3) The entries of R_k are continuous on the compact set C; by Stone-Weierstrass they are near polynomials over Q (the closure of the polynomials over Q contains the constants of R and separates points).

Notes on the statements. The statement without a change. C can be empty.

=== STATEMENTS
* compactSteps : THE COMPACT PART OF LEMMA 13: `compactSteps : CompactSteps`: on a compact set a null-homotopic map to SO(3) is joined to 1 by finitely many small steps, each near a matrix of polynomials over Q.
* jo_circle : a circle of rotations through 1 is joined to 1
* plane : a rotation of the plane takes (x,y) to (r,0)
* hom_one : a null-homotopic map to SO(3) is homotopic to the constant 1
-/

/-! # Two polygons joint all: compact steps

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Filter Topology PT4.Ari unitInterval

open PT4.Jc

open PT4.Jo

namespace PT4.Jg

/-! ## 1. SO(3) is path connected -/
theorem jo_mul {g h : SO3} (a : Joined 1 g) (b : Joined 1 h) : Joined 1 (g * h) := by
  obtain ⟨p⟩ := a; obtain ⟨q⟩ := b
  exact ⟨⟨⟨fun t => p t * q t, p.continuous.mul q.continuous⟩, by simp, by simp⟩⟩

theorem ct_inv : Continuous fun g : SO3 => g⁻¹ := by
  refine continuous_induced_rng.2 ?_
  have h : Continuous fun g : SO3 => g.1ᵀ := (continuous_subtype_val (p := fun A : Matrix (Fin 3) (Fin 3) ℝ => A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)).matrix_transpose
  exact h.congr fun g => (inv_val g).symm

theorem jo_inv {g : SO3} (a : Joined 1 g) : Joined 1 g⁻¹ := by
  obtain ⟨p⟩ := a
  exact ⟨⟨⟨fun t => (p t)⁻¹, ct_inv.comp p.continuous⟩, by simp, by simp⟩⟩

def rzM (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s, 0; s, c, 0; 0, 0, 1]

def ryM (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, 0, -s; 0, 1, 0; s, 0, c]

theorem rz_mem {c s : ℝ} (h : c * c + s * s = 1) : rzM c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [rzM] <;> linarith
  · rw [det_fin_three]; simp [rzM]; linarith

theorem ry_mem {c s : ℝ} (h : c * c + s * s = 1) : ryM c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [ryM] <;> linarith
  · rw [det_fin_three]; simp [ryM]; linarith

theorem ang {c s : ℝ} (h : c * c + s * s = 1) : ∃ θ : ℝ, c = Real.cos θ ∧ s = Real.sin θ := by
  have n : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]; linarith [sq c, sq s]
  have z : (⟨c, s⟩ : ℂ) ≠ 0 := fun e => by rw [e, norm_zero] at n; exact zero_ne_one n
  refine ⟨Complex.arg ⟨c, s⟩, ?_, ?_⟩
  · rw [Complex.cos_arg z, n, div_one]
  · rw [Complex.sin_arg, n, div_one]

theorem cs (θ : ℝ) : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by linarith [Real.cos_sq_add_sin_sq θ, sq (Real.cos θ), sq (Real.sin θ)]

/-- a circle of rotations through 1 is joined to 1 -/
theorem jo_circle (F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (cF : Continuous fun x : ℝ × ℝ => F x.1 x.2) (hF : ∀ c s, c * c + s * s = 1 → F c s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h1 : F 1 0 = 1)
    {c s : ℝ} (h : c * c + s * s = 1) : Joined (1 : SO3) ⟨F c s, hF c s h⟩ := by
  obtain ⟨θ, rfl, rfl⟩ := ang h
  refine ⟨⟨⟨fun t => ⟨F (Real.cos (t * θ)) (Real.sin (t * θ)), hF _ _ (cs _)⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have a : Continuous fun t : I => (t : ℝ) * θ := continuous_subtype_val.mul continuous_const
    exact cF.comp ((Real.continuous_cos.comp a).prodMk (Real.continuous_sin.comp a))
  · refine Subtype.ext ?_
    show F (Real.cos (((0 : I) : ℝ) * θ)) (Real.sin (((0 : I) : ℝ) * θ)) = 1
    simp [h1]
  · refine Subtype.ext ?_
    show F (Real.cos (((1 : I) : ℝ) * θ)) (Real.sin (((1 : I) : ℝ) * θ)) = _
    simp

theorem ct_mat {X : Type} [TopologicalSpace X] {F : X → Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, Continuous fun x => F x i j) : Continuous F := continuous_pi fun i => continuous_pi fun j => h i j

theorem jo_rz {c s : ℝ} (h : c * c + s * s = 1) : Joined (1 : SO3) ⟨rzM c s, rz_mem h⟩ := by
  refine jo_circle rzM (ct_mat fun i j => ?_) (fun _ _ => rz_mem) ?_ h
  · fin_cases i <;> fin_cases j
    exacts [continuous_fst, continuous_snd.neg, continuous_const, continuous_snd, continuous_fst, continuous_const, continuous_const, continuous_const, continuous_const]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rzM]

theorem jo_ry {c s : ℝ} (h : c * c + s * s = 1) : Joined (1 : SO3) ⟨ryM c s, ry_mem h⟩ := by
  refine jo_circle ryM (ct_mat fun i j => ?_) (fun _ _ => ry_mem) ?_ h
  · fin_cases i <;> fin_cases j
    exacts [continuous_fst, continuous_const, continuous_snd.neg, continuous_const, continuous_const, continuous_const, continuous_snd, continuous_const, continuous_fst]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ryM]

/-- a rotation of the plane takes (x,y) to (r,0) -/
theorem plane (x y : ℝ) : ∃ c s r : ℝ, c * c + s * s = 1 ∧ c * x - s * y = r ∧ s * x + c * y = 0 ∧ r * r = x * x + y * y := by
  by_cases h : x * x + y * y = 0
  · have hx : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have hy : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    exact ⟨1, 0, 0, by norm_num, by rw [hx]; ring, by rw [hy]; ring, by rw [hx, hy]; ring⟩
  · have p : 0 < x * x + y * y := lt_of_le_of_ne (by nlinarith [mul_self_nonneg x, mul_self_nonneg y]) (Ne.symm h)
    have r0 := Real.sqrt_pos.2 p
    have rr := Real.mul_self_sqrt p.le
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (x * x + y * y) := ⟨_, rfl⟩
    rw [← hr] at r0 rr
    have r1 := r0.ne'
    refine ⟨x / r, -y / r, r, ?_, ?_, ?_, rr⟩
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; ring

/-- **SO(3) is path connected** -/
theorem jo_all (g : SO3) : Joined 1 g := by
  obtain ⟨c, s, r, h1, h2, h3, h4⟩ := plane (g.1 0 2) (g.1 1 2)
  let a : SO3 := ⟨rzM c s, rz_mem h1⟩
  have n2 := (dots g 2 2).trans (Matrix.one_apply_eq _)
  have h5 : g.1 2 2 * g.1 2 2 + r * r = 1 := by linarith
  let b : SO3 := ⟨ryM (g.1 2 2) r, ry_mem h5⟩
  let k : SO3 := b * (a * g)
  have ak : ∀ i j, (a * g).1 i j = rzM c s i 0 * g.1 0 j + rzM c s i 1 * g.1 1 j + rzM c s i 2 * g.1 2 j := fun i j => by
    show (rzM c s * g.1) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  have kk : ∀ i j, k.1 i j = ryM (g.1 2 2) r i 0 * (a * g).1 0 j + ryM (g.1 2 2) r i 1 * (a * g).1 1 j + ryM (g.1 2 2) r i 2 * (a * g).1 2 j := fun i j => by
    show (ryM (g.1 2 2) r * (a * g).1) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  have a0 : (a * g).1 0 2 = r := by rw [ak]; simp [rzM]; linarith
  have a1 : (a * g).1 1 2 = 0 := by rw [ak]; simp [rzM]; linarith
  have a2 : (a * g).1 2 2 = g.1 2 2 := by rw [ak]; simp [rzM]
  have k0 : k.1 0 2 = 0 := by rw [kk, a0, a1, a2]; simp [ryM]; ring
  have k1 : k.1 1 2 = 0 := by rw [kk, a0, a1, a2]; simp [ryM]
  have k2 : k.1 2 2 = 1 := by rw [kk, a0, a1, a2]; simp [ryM]; linarith
  -- the result is a rotation about axis 3
  have d02 := dots k 0 2; have d12 := dots k 1 2; have d00 := dots k 0 0
  rw [k0, k1, k2] at d02 d12
  have z0 : k.1 2 0 = 0 := by simpa using d02
  have z1 : k.1 2 1 = 0 := by simpa using d12
  have co := so3_cof k
  rw [adjugate_fin_three] at co
  have e0 := congrFun (congrFun co 1) 0; have e1 := congrFun (congrFun co 1) 1
  simp [k0, k1, k2, z0] at e0 e1
  rw [z0, Matrix.one_apply_eq] at d00
  have hk : k.1 0 0 * k.1 0 0 + k.1 1 0 * k.1 1 0 = 1 := by linarith
  have ek : k = ⟨rzM (k.1 0 0) (k.1 1 0), rz_mem hk⟩ := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rzM, k0, k1, k2, z0, z1, e0, e1]
  have jk : Joined 1 k := by rw [ek]; exact jo_rz hk
  have : g = a⁻¹ * (b⁻¹ * k) := by simp [k]
  rw [this]
  exact jo_mul (jo_inv (jo_rz h1)) (jo_mul (jo_inv (jo_ry h5)) jk)

/-! ## 2. Polynomials over Q near a continuous function on a compact set -/
theorem near_poly {s : Type} [Fintype s] {C : Set (s → ℝ)} (hC : IsCompact C) {f : C → ℝ} (hf : Continuous f) {δ : ℝ} (δ0 : 0 < δ) : ∃ p : MvPolynomial s ℚ, ∀ y : C, |MvPolynomial.aeval y.1 p - f y| < δ := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let co : s → C(C, ℝ) := fun i => ⟨fun y => y.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let φ : MvPolynomial s ℚ →ₐ[ℚ] C(C, ℝ) := MvPolynomial.aeval co
  have φv : ∀ p (y : C), φ p y = MvPolynomial.aeval y.1 p := fun p y => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ, algebraMap_apply]
    | add p q hp hq => simp only [map_add, ContinuousMap.add_apply] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, ContinuousMap.mul_apply] at hp ⊢; rw [hp]
      simp [φ, co]
  let K : Subring C(C, ℝ) := (φ : MvPolynomial s ℚ →+* C(C, ℝ)).range.topologicalClosure
  have le : ∀ p, φ p ∈ K := fun p => Subring.le_topologicalClosure _ ⟨p, rfl⟩
  let A : Subalgebra ℝ C(C, ℝ) := { K.toSubsemiring with
    algebraMap_mem' := fun r => by
      show algebraMap ℝ C(C, ℝ) r ∈ _root_.closure ((φ : MvPolynomial s ℚ →+* C(C, ℝ)).range : Set C(C, ℝ))
      rw [Metric.mem_closure_iff]
      intro ε ε0
      obtain ⟨q, hq⟩ := exists_rat_near r ε0
      refine ⟨φ (MvPolynomial.C q), ⟨_, rfl⟩, ?_⟩
      rw [ContinuousMap.dist_lt_iff ε0]
      intro y
      rw [φv, Real.dist_eq]
      simpa [MvPolynomial.aeval_C] using hq }
  have sep : A.SeparatesPoints := fun y y' h => by
    have : ∃ i, y.1 i ≠ y'.1 i := by
      by_contra k; push Not at k; exact h (Subtype.ext (funext k))
    obtain ⟨i, hi⟩ := this
    refine ⟨co i, ⟨co i, ?_, rfl⟩, hi⟩
    have := le (MvPolynomial.X i)
    rwa [show φ (MvPolynomial.X i) = co i from MvPolynomial.aeval_X _ _] at this
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have mem : (⟨f, hf⟩ : C(C, ℝ)) ∈ _root_.closure (A : Set C(C, ℝ)) := by
    have : (⟨f, hf⟩ : C(C, ℝ)) ∈ A.topologicalClosure := by rw [top]; trivial
    exact this
  have cl : _root_.closure (A : Set C(C, ℝ)) = _root_.closure ((φ : MvPolynomial s ℚ →+* C(C, ℝ)).range : Set C(C, ℝ)) := closure_closure
  rw [cl, Metric.mem_closure_iff] at mem
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem δ δ0
  rw [ContinuousMap.dist_lt_iff δ0] at hp
  refine ⟨p, fun y => ?_⟩
  have := hp y
  rw [Real.dist_eq, abs_sub_comm] at this
  rw [← φv]; exact this

/-! ## 3. The steps -/
/-- a null-homotopic map to SO(3) is homotopic to the constant 1 -/
theorem hom_one {X : Type} [TopologicalSpace X] {M : C(X, SO3)} (h : M.Nullhomotopic) : (ContinuousMap.const X (1 : SO3)).Homotopic M := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨p⟩ := jo_all c
  refine ContinuousMap.Homotopic.trans ⟨⟨⟨fun x => p x.1, p.continuous.comp continuous_fst⟩, fun y => ?_, fun y => ?_⟩⟩ hc.symm
  · exact p.source
  · exact p.target

/-- **T3** -/
theorem compactSteps : CompactSteps := by
  intro s _ C hC M hM e e0
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  obtain ⟨G⟩ := hom_one hM
  let g : I × C → F33 := fun x => (G x).1
  have cg' : Continuous fun x : I × C => ((G x).1 : Matrix (Fin 3) (Fin 3) ℝ) := (continuous_subtype_val (p := fun A : Matrix (Fin 3) (Fin 3) ℝ => A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)).comp G.continuous
  have cg : Continuous g := cg'
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous cg) e e0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt d0
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let t : ℕ → I := fun k => Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((m : ℝ) + 1))
  have t0 : t 0 = 0 := by simp [t]
  have t1 : t (m + 1) = 1 := by simp [t, div_self m0.ne']
  have tk : ∀ k, dist (t k) (t (k + 1)) < d := fun k => by
    refine lt_of_le_of_lt ?_ hm
    rw [Subtype.dist_eq, Real.dist_eq]
    refine (Set.abs_projIcc_sub_projIcc _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos m0]
    simp
  have cR : ∀ k i j, Continuous fun y : C => (G (t k, y)).1 i j := fun k i j => ((continuous_apply j).comp ((continuous_apply i).comp cg)).comp (continuous_const.prodMk continuous_id)
  choose p hp using fun k i j => near_poly hC (cR k i j) e0
  refine ⟨m + 1, fun k y => G (t k, y), p, fun y => ?_, fun y => ?_, fun k _ y i j => ?_, fun k y i j => hp k i j y⟩
  · show G (t 0, y) = 1
    rw [t0]; exact G.apply_zero y
  · show G (t (m + 1), y) = M y
    rw [t1]; exact G.apply_one y
  · have a : dist ((t k, y) : I × C) (t (k + 1), y) < d := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact tk k
    have b := hd a
    rw [dist_pi_lt_iff e0] at b
    have b := b i
    rw [dist_pi_lt_iff e0] at b
    exact b j

end PT4.Jg
