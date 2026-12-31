/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.StepDefs
public import Library.TwoPolygonsJoint.NullHomotopy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
TWO PARTS OF LEMMA 13: `stepU : StepU` and `explSO : ExplSO`.

StepU: A^-1 B - 1 = A^T (B - A); the entries of A are at most 1, so the entries of the difference are less than 3 e. ExplSO: the process g(A) (first column a/|a|, third column n = (a x b)/|a x b|, second column n x a/|a|; a, b the first two columns of A) fixes each matrix of SO(3) and is continuous there. SO(3) is compact, so one d serves for all of SO(3): then |g(A) - Q| < e, and |a x b - q_3| < 1/2 in each coordinate, so a x b is not 0, because q_3 is a unit vector. The entries of g(A) are explicit: sums, products, and square roots and inverses of positive explicit functions.

Notes on the statements. The statements without a change. The number d depends on e only.

=== STATEMENTS
* stepU, explSO : TWO PARTS OF LEMMA 13: `stepU : StepU` and `explSO : ExplSO`.
* unif : One d for all of SO(3)
-/

/-! # Two polygons joint all: step formula

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Filter Topology PT4.Ari

open PT4.Jc

open PT4.Jo

namespace PT4.Jg

/-! ## 1. Entries of SO(3) -/
theorem orth (A : SO3) : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1

theorem inv_val (A : SO3) : (A⁻¹).1 = A.1ᵀ := by
  have h1 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  exact left_inv_eq_right_inv h1 (mul_eq_one_comm.1 (orth A))

theorem dots (A : SO3) (i j : Fin 3) : A.1 0 i * A.1 0 j + A.1 1 i * A.1 1 j + A.1 2 i * A.1 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have h := congrFun (congrFun (orth A) i) j
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h
  exact h

theorem ent_le (A : SO3) (i j : Fin 3) : |A.1 i j| ≤ 1 := by
  have h := dots A j j
  rw [Matrix.one_apply_eq] at h
  rw [abs_le_one_iff_mul_self_le_one]
  fin_cases i
  · show A.1 0 j * A.1 0 j ≤ 1; nlinarith [mul_self_nonneg (A.1 1 j), mul_self_nonneg (A.1 2 j)]
  · show A.1 1 j * A.1 1 j ≤ 1; nlinarith [mul_self_nonneg (A.1 0 j), mul_self_nonneg (A.1 2 j)]
  · show A.1 2 j * A.1 2 j ≤ 1; nlinarith [mul_self_nonneg (A.1 1 j), mul_self_nonneg (A.1 0 j)]

/-! ## 2. StepU -/
/-- **T1** -/
theorem stepU : StepU := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  have hV : V ∈ @nhds (Fin 3 → Fin 3 → ℝ) _ (1 : Matrix (Fin 3) (Fin 3) ℝ) := hV
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r / 3, by positivity, fun A B h => hVU ?_⟩
  suffices dist (show Fin 3 → Fin 3 → ℝ from (A⁻¹ * B).1) (show Fin 3 → Fin 3 → ℝ from (1 : Matrix (Fin 3) (Fin 3) ℝ)) < r from hr this
  rw [dist_pi_lt_iff r0]
  intro i
  rw [dist_pi_lt_iff r0]
  intro j
  rw [Real.dist_eq]
  have e : (A⁻¹ * B).1 = A.1ᵀ * B.1 := by rw [← inv_val]; rfl
  have b : ∀ k, |A.1 k i * (B.1 k j - A.1 k j)| < r / 3 := fun k => by
    rw [abs_mul]
    have h1 := ent_le A k i
    have h2 := h k j
    rw [abs_sub_comm] at h2
    nlinarith [abs_nonneg (A.1 k i), abs_nonneg (B.1 k j - A.1 k j)]
  have d := dots A i j
  have q : (A⁻¹ * B).1 i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = A.1 0 i * (B.1 0 j - A.1 0 j) + A.1 1 i * (B.1 1 j - A.1 1 j) + A.1 2 i * (B.1 2 j - A.1 2 j) := by
    rw [e, Matrix.mul_apply, Fin.sum_univ_three, ← d]
    simp only [transpose_apply]; ring
  show |(A⁻¹ * B).1 i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < r
  rw [q, abs_lt]
  have b0 := abs_lt.1 (b 0); have b1 := abs_lt.1 (b 1); have b2 := abs_lt.1 (b 2)
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

/-! ## 3. The process -/
/-- matrices as functions, with the sup metric -/
abbrev F33 : Type := Fin 3 → Fin 3 → ℝ

def c0 (A : F33) : Fin 3 → ℝ := fun i => A i 0

def c1 (A : F33) : Fin 3 → ℝ := fun i => A i 1

/-- the process -/
noncomputable def gg (A : F33) : F33 := gs (c0 A) (c1 A)

theorem col2 (M : SO3) : cr (c0 M.1) (c1 M.1) = fun i => M.1 i 2 := by
  have h := so3_cof M
  rw [adjugate_fin_three] at h
  funext i
  have h := congrFun (congrFun h 2) i
  fin_cases i <;> simp [cr, c0, c1] at h ⊢ <;> linarith

theorem gg_fix (M : SO3) : gg M.1 = M.1 := by
  have h := so3_cof M
  rw [adjugate_fin_three] at h
  have n0 : nq (c0 M.1) = 1 := (dots M 0 0).trans (Matrix.one_apply_eq _)
  have n2 : nq (fun i => M.1 i 2) = 1 := (dots M 2 2).trans (Matrix.one_apply_eq _)
  unfold gg gs
  rw [col2, nm_unit n0, nm_unit n2]
  funext i j
  have h1 := congrFun (congrFun h 1) i
  fin_cases i <;> fin_cases j <;> simp [fr3, c0] at h1 ⊢ <;> linarith

def K3 : Set F33 := {A | A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}

theorem K3_compact : IsCompact K3 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : K3 = {A : F33 | (Matrix.of A)ᵀ * Matrix.of A = 1} ∩ {A : F33 | (Matrix.of A).det = 1} := by
      ext A
      exact Matrix.mem_specialOrthogonalGroup_iff.trans (and_congr (Matrix.mem_orthogonalGroup_iff' _ _) Iff.rfl)
    have ci : Continuous fun A : F33 => (Matrix.of A : Matrix (Fin 3) (Fin 3) ℝ) := continuous_id
    rw [e]
    exact (isClosed_eq (ci.matrix_transpose.matrix_mul ci) continuous_const).inter (isClosed_eq ci.matrix_det continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : F33)) (r := 1)).subset fun A hA => ?_
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    rw [dist_pi_le_iff zero_le_one]
    intro j
    rw [Real.dist_eq]
    simpa using ent_le ⟨A, hA⟩ i j

theorem ct_cr : Continuous fun A : F33 => cr (c0 A) (c1 A) := by
  have c : ∀ i j, Continuous fun A : F33 => A i j := fun i j => (continuous_apply j).comp (continuous_apply i)
  refine cont_vec3 ?_ ?_ ?_
  · exact ((c 1 0).mul (c 2 1)).sub ((c 2 0).mul (c 1 1))
  · exact ((c 2 0).mul (c 0 1)).sub ((c 0 0).mul (c 2 1))
  · exact ((c 0 0).mul (c 1 1)).sub ((c 1 0).mul (c 0 1))

theorem ct_nm {a : F33 → Fin 3 → ℝ} (h : Continuous a) {A : F33} (h0 : a A ≠ 0) (i : Fin 3) : ContinuousAt (fun A => nm (a A) i) A := by
  have c : ∀ i, Continuous fun A : F33 => a A i := fun i => (continuous_apply i).comp h
  have q : Continuous fun A : F33 => nq (a A) := (((c 0).mul (c 0)).add ((c 1).mul (c 1))).add ((c 2).mul (c 2))
  exact ((Real.continuous_sqrt.comp q).continuousAt.inv₀ (Real.sqrt_pos.2 (nq_pos h0)).ne').mul (c i).continuousAt

theorem cr_so (M : SO3) : cr (c0 M.1) (c1 M.1) ≠ 0 := fun h => by
  rw [col2] at h
  have n2 := (dots M 2 2).trans (Matrix.one_apply_eq _)
  have a : ∀ i, M.1 i 2 = 0 := fun i => congrFun h i
  rw [a, a, a] at n2; norm_num at n2

theorem ct_gg {A : F33} (hA : A ∈ K3) : ContinuousAt gg A := by
  have h2 := cr_so ⟨A, hA⟩
  have h0 := cr_ne h2
  have ca : Continuous fun A : F33 => c0 A := continuous_pi fun i => (continuous_apply 0).comp (continuous_apply i)
  have u := fun i => ct_nm ca h0 i
  have v := fun i => ct_nm ct_cr h2 i
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · exact u 0
  · exact ((v 1).mul (u 2)).sub ((v 2).mul (u 1))
  · exact v 0
  · exact u 1
  · exact ((v 2).mul (u 0)).sub ((v 0).mul (u 2))
  · exact v 1
  · exact u 2
  · exact ((v 0).mul (u 1)).sub ((v 1).mul (u 0))
  · exact v 2

/-- one d for all of SO(3) -/
theorem unif {X : Type} [PseudoMetricSpace X] (f : F33 → X) (hf : ∀ A ∈ K3, ContinuousAt f A) {e : ℝ} (e0 : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ (A : F33) (Q : SO3), NearM d A Q.1 → dist (f Q.1) (f A) < e := by
  obtain ⟨d, d0, h⟩ := Metric.mem_uniformity_dist.1 (K3_compact.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity e0))
  refine ⟨d, d0, fun A Q n => h (a := Q.1) (b := A) ?_ Q.2⟩
  refine (dist_pi_lt_iff d0).2 fun i => (dist_pi_lt_iff d0).2 fun j => ?_
  rw [Real.dist_eq, abs_sub_comm]; exact n i j

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem ex_sub {f f' : Basic E H → ℝ} (h : Expl E H f) (h' : Expl E H f') : Expl E H fun y => f y - f' y := by
  have := Expl.add h (.mul (.con (a := -1) (isAlgebraic_one.neg)) h')
  convert this using 2; ring

theorem ex_nm {a : Basic E H → Fin 3 → ℝ} (h : ∀ i, Expl E H fun y => a y i) (h0 : ∀ y, a y ≠ 0) (i : Fin 3) : Expl E H fun y => nm (a y) i := by
  have q : Expl E H fun y => nq (a y) := .add (.add (.mul (h 0) (h 0)) (.mul (h 1) (h 1))) (.mul (h 2) (h 2))
  exact .mul (.inv (.sqrt q fun y => nq_pos (h0 y)) fun y => (Real.sqrt_pos.2 (nq_pos (h0 y))).ne') (h i)

theorem ex_cr {a b : Basic E H → Fin 3 → ℝ} (h : ∀ i, Expl E H fun y => a y i) (h' : ∀ i, Expl E H fun y => b y i) (i : Fin 3) : Expl E H fun y => cr (a y) (b y) i := by
  fin_cases i
  · exact ex_sub (.mul (h 1) (h' 2)) (.mul (h 2) (h' 1))
  · exact ex_sub (.mul (h 2) (h' 0)) (.mul (h 0) (h' 2))
  · exact ex_sub (.mul (h 0) (h' 1)) (.mul (h 1) (h' 0))

theorem ex_gs {a b : Basic E H → Fin 3 → ℝ} (h : ∀ i, Expl E H fun y => a y i) (h' : ∀ i, Expl E H fun y => b y i) (h0 : ∀ y, cr (a y) (b y) ≠ 0) (i j : Fin 3) : Expl E H fun y => gs (a y) (b y) i j := by
  have u := ex_nm h fun y => cr_ne (h0 y)
  have v := ex_nm (ex_cr h h') h0
  fin_cases i <;> fin_cases j
  · exact u 0
  · exact ex_sub (.mul (v 1) (u 2)) (.mul (v 2) (u 1))
  · exact v 0
  · exact u 1
  · exact ex_sub (.mul (v 2) (u 0)) (.mul (v 0) (u 2))
  · exact v 1
  · exact u 2
  · exact ex_sub (.mul (v 0) (u 1)) (.mul (v 1) (u 0))
  · exact v 2

end

/-- **T2** -/
theorem explSO : ExplSO := by
  intro e e0
  obtain ⟨d, d0, h⟩ := unif gg (fun A hA => ct_gg hA) e0
  obtain ⟨d', d0', h'⟩ := unif (fun A : F33 => cr (c0 A) (c1 A)) (fun A _ => ct_cr.continuousAt) (e := 1 / 2) (by norm_num)
  refine ⟨min d d', lt_min d0 d0', fun s _ E H A Q hA hQ => ?_⟩
  have ne : ∀ y, cr (c0 (A y)) (c1 (A y)) ≠ 0 := fun y h0 => by
    have a := h' (A y) (Q y) fun i j => (hQ y i j).trans_le (min_le_right _ _)
    simp only [h0, col2] at a
    rw [dist_pi_lt_iff (by norm_num)] at a
    have n2 := (dots (Q y) 2 2).trans (Matrix.one_apply_eq _)
    have b : ∀ i, (Q y).1 i 2 * (Q y).1 i 2 < 1 / 4 := fun i => by
      have := a i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt] at this
      nlinarith [this.1, this.2]
    linarith [b 0, b 1, b 2]
  refine ⟨fun y => ⟨gg (A y), gs_mem (ne y)⟩, fun i j => ex_gs (fun i => hA i 0) (fun i => hA i 1) ne i j, fun y i j => ?_⟩
  have a := h (A y) (Q y) fun i j => (hQ y i j).trans_le (min_le_left _ _)
  rw [gg_fix] at a
  have b := (dist_pi_lt_iff e0).1 ((dist_pi_lt_iff e0).1 a i) j
  rw [Real.dist_eq, abs_sub_comm] at b
  exact b

end PT4.Jg
