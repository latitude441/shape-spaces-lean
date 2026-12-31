/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.NullHomotopy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Kq R`: the symmetric 4 x 4 matrix, linear in the entries of R, that is 4 q q^T for the unit quaternions q, -q of a rotation R.

A null-homotopic map to so(3) lifts to the quaternions.
(1) Each entry of the identity is a combination of the relations R^T R = 1 and R^T = adj R. (2) Let H be the homotopy. Kq H is uniformly continuous on I x S. So take n steps such that all entries change by less than 1 in one step. If Kq q = 4 q and Kq' is the next matrix, then Kq' q is not 0: for the largest |q_i|, 4 |q_i| = |sum of (Kq - Kq')_ij q_j| < 4 |q_i| would follow. And Kq' (Kq' q) = 4 Kq' q. At the constant end take a column of Kq that is not 0; its trace is 4. (3) For Rx u w: w q_1 = (1 - u) q_0, w q_0 = (1 + u) q_1, q_2 = q_3 = 0. For w >= 0 the sum q_0 + q_1 has no zero, for w <= 0 the difference q_0 - q_1 has no zero. At A (u = 1) q_1 = 0, at B (u = -1) q_0 = 0. So q_0(A) q_1(B) > 0 by the one path and < 0 by the other path.

Notes on the statements. Nullhomotopic is that of Mathlib. No cited theorem.

=== STATEMENTS
* sum_ne, same_sign, no_lift : A null-homotopic map to so(3) lifts to the quaternions.
* Kq_sq : Kq R Kq R = 4 Kq R for R in SO(3).
* lift : For a compact metric space S and a null-homotopic M : S -> SO(3) there is a continuous q : S -> R^4 without a zero with Kq (M y) q(y) = 4 q(y). `Rx u w`: the rotation about the first axis with cosine u and sine w.
-/

/-! # Two polygons joint: quaternion lift

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval

namespace PT4.Jo

open PT4.Jc (SO3)

def Kq (r : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + r 0 0 + r 1 1 + r 2 2, r 2 1 - r 1 2, r 0 2 - r 2 0, r 1 0 - r 0 1; r 2 1 - r 1 2, 1 + r 0 0 - r 1 1 - r 2 2, r 0 1 + r 1 0, r 0 2 + r 2 0;
    r 0 2 - r 2 0, r 0 1 + r 1 0, 1 - r 0 0 + r 1 1 - r 2 2, r 1 2 + r 2 1; r 1 0 - r 0 1, r 0 2 + r 2 0, r 1 2 + r 2 1, 1 - r 0 0 - r 1 1 + r 2 2]

theorem Kq_sq (M : SO3) (i j) : (Kq M.1 * Kq M.1) i j = 4 * Kq M.1 i j := by
  have co := so3_cof M
  have h1 : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 M.2).1
  generalize M.1 = r at co h1 ⊢
  rw [adjugate_fin_three] at co
  have k : ∀ i j, rᵀ i j = _ := fun i j => congrFun (congrFun co i) j
  have k00 := k 0 0; have k01 := k 0 1; have k02 := k 0 2; have k10 := k 1 0; have k11 := k 1 1; have k12 := k 1 2; have k20 := k 2 0; have k21 := k 2 1; have k22 := k 2 2
  have c00 := congrFun (congrFun h1 0) 0
  have c11 := congrFun (congrFun h1 1) 1
  have c22 := congrFun (congrFun h1 2) 2
  rw [Matrix.mul_apply, Fin.sum_univ_three, one_apply_eq] at c00 c11 c22
  simp only [transpose_apply, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val] at k00 k01 k02 k10 k11 k12 k20 k21 k22 c00 c11 c22
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp only [Kq, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val]
  · linear_combination c00 + c11 + c22 - 2 * k00 - 2 * k11 - 2 * k22
  · linear_combination -2 * k12 + 2 * k21
  · linear_combination 2 * k02 - 2 * k20
  · linear_combination -2 * k01 + 2 * k10
  · linear_combination -2 * k12 + 2 * k21
  · linear_combination c00 + c11 + c22 - 2 * k00 + 2 * k11 + 2 * k22
  · linear_combination -2 * k01 - 2 * k10
  · linear_combination -2 * k02 - 2 * k20
  · linear_combination 2 * k02 - 2 * k20
  · linear_combination -2 * k01 - 2 * k10
  · linear_combination c00 + c11 + c22 + 2 * k00 - 2 * k11 + 2 * k22
  · linear_combination -2 * k12 - 2 * k21
  · linear_combination -2 * k01 + 2 * k10
  · linear_combination -2 * k02 - 2 * k20
  · linear_combination -2 * k12 - 2 * k21
  · linear_combination c00 + c11 + c22 + 2 * k00 + 2 * k11 - 2 * k22

theorem Kq_mul (M : SO3) (q : Fin 4 → ℝ) : Kq M.1 *ᵥ (Kq M.1 *ᵥ q) = (4 : ℝ) • (Kq M.1 *ᵥ q) := by
  rw [mulVec_mulVec, ← smul_mulVec]
  congr 1; ext i j; rw [Kq_sq]; rfl

/-- one small step -/
theorem next_ne {K K' : Matrix (Fin 4) (Fin 4) ℝ} {q : Fin 4 → ℝ} (h : K *ᵥ q = (4 : ℝ) • q) (q0 : q ≠ 0) (d : ∀ i j, |K i j - K' i j| < 1) : K' *ᵥ q ≠ 0 := fun e => by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|) ⟨0, Finset.mem_univ _⟩
  have qi : 0 < |q i| := by
    by_contra t
    exact q0 (funext fun j => abs_nonpos_iff.1 ((hi j (Finset.mem_univ j)).trans (not_lt.1 t)))
  have a : (4 : ℝ) * q i = ∑ j, (K i j - K' i j) * q j := by
    have h1 : ∑ j, K i j * q j = 4 * q i := congrFun h i
    have h2 : ∑ j, K' i j * q j = 0 := congrFun e i
    simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have b : |∑ j, (K i j - K' i j) * q j| < ∑ _j : Fin 4, |q i| := (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun j _ => by
    rw [abs_mul]
    calc |K i j - K' i j| * |q j| ≤ |K i j - K' i j| * |q i| := mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (abs_nonneg _)
      _ < 1 * |q i| := mul_lt_mul_of_pos_right (d i j) qi
      _ = |q i| := one_mul _)
  rw [← a, abs_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  norm_num at b

theorem cont_Kq {X : Type} [TopologicalSpace X] {M : X → Matrix (Fin 3) (Fin 3) ℝ} (h : Continuous M) : Continuous fun x => Kq (M x) := by
  have e : ∀ i j, Continuous fun x => M x i j := fun i j => h.matrix_elem i j
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [Kq, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one, cons_val] <;> fun_prop

/-- THE LIFT -/
theorem lift {S : Type} [PseudoMetricSpace S] [CompactSpace S] (M : C(S, SO3)) (h : M.Nullhomotopic) : ∃ q : S → Fin 4 → ℝ, Continuous q ∧ ∀ y, q y ≠ 0 ∧ Kq (M y).1 *ᵥ q y = (4 : ℝ) • q y := by
  obtain ⟨c, ⟨H⟩⟩ := h
  let N : I × S → Matrix (Fin 4) (Fin 4) ℝ := fun x => Kq (H x).1
  have cN : Continuous N := cont_Kq (continuous_subtype_val.comp H.continuous)
  -- small steps
  have un : ∀ i j, ∃ δ > 0, ∀ x x' : I × S, dist x x' < δ → dist (N x i j) (N x' i j) < 1 := fun i j =>
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (cN.matrix_elem i j)) 1 one_pos
  choose δ d0 hδ using un
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i j, 1 / ((n : ℝ) + 1) < δ i j := by
    have : ∀ i j, ∃ n : ℕ, 1 / ((n : ℝ) + 1) < δ i j := fun i j => exists_nat_one_div_lt (d0 i j)
    choose m hm using this
    refine ⟨∑ i, ∑ j, m i j, fun i j => lt_of_le_of_lt ?_ (hm i j)⟩
    have le : m i j ≤ ∑ i, ∑ j, m i j := (Finset.single_le_sum (f := fun j => m i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, m i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ le)
  let τ : ℕ → I := fun k => Set.projIcc 0 1 zero_le_one (1 - (k : ℝ) / (n + 1))
  have τd : ∀ k, dist (τ k) (τ (k + 1)) ≤ 1 / ((n : ℝ) + 1) := fun k => by
    have p : (0 : ℝ) < n + 1 := by positivity
    refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans (le_of_eq ?_)
    rw [show (1 - (k : ℝ) / (n + 1)) - (1 - ((k + 1 : ℕ) : ℝ) / (n + 1)) = 1 / (n + 1) by push_cast; ring, abs_of_pos (by positivity)]
  have all : ∀ k, ∃ q : S → Fin 4 → ℝ, Continuous q ∧ ∀ y, q y ≠ 0 ∧ N (τ k, y) *ᵥ q y = (4 : ℝ) • q y := by
    intro k
    induction k with
    | zero =>
      have t1 : τ 0 = 1 := by
        apply Subtype.ext
        show ((Set.projIcc 0 1 zero_le_one (1 - ((0 : ℕ) : ℝ) / (n + 1)) : I) : ℝ) = 1
        rw [Nat.cast_zero, zero_div, sub_zero, Set.projIcc_right]
      obtain ⟨j, hj⟩ : ∃ j, (Kq c.1).col j ≠ 0 := by
        by_contra t
        push Not at t
        have e : ∀ j, Kq c.1 j j = 0 := fun j => congrFun (t j) j
        have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
        simp only [Kq, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val] at e0 e1 e2 e3
        linarith
      refine ⟨fun _ => (Kq c.1).col j, continuous_const, fun y => ⟨hj, ?_⟩⟩
      have : N (τ 0, y) = Kq c.1 := by show Kq (H (τ 0, y)).1 = _; rw [t1, H.apply_one]; rfl
      rw [this, ← mulVec_single_one]; exact Kq_mul c _
    | succ k ih =>
      obtain ⟨q, cq, hq⟩ := ih
      refine ⟨fun y => N (τ (k + 1), y) *ᵥ q y, (cN.comp (continuous_const.prodMk continuous_id)).matrix_mulVec cq, fun y => ⟨next_ne (hq y).2 (hq y).1 fun i j => ?_, Kq_mul _ _⟩⟩
      refine hδ i j _ _ (lt_of_le_of_lt ?_ (hn i j))
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact τd k
  obtain ⟨q, cq, hq⟩ := all (n + 1)
  have t0 : τ (n + 1) = 0 := by
    apply Subtype.ext
    show ((Set.projIcc 0 1 zero_le_one (1 - ((n + 1 : ℕ) : ℝ) / (n + 1)) : I) : ℝ) = 0
    rw [Nat.cast_add_one, div_self (by positivity), sub_self, Set.projIcc_left]
  refine ⟨q, cq, fun y => ⟨(hq y).1, ?_⟩⟩
  have := (hq y).2
  rw [t0] at this
  rwa [show N (0, y) = Kq (M y).1 by show Kq (H (0, y)).1 = _; rw [H.apply_zero]] at this

/-! ## The rotations about one axis -/
def Rx (u w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u, -w; 0, w, u]

theorem Rx_mem {u w : ℝ} (h : u * u + w * w = 1) : Rx u w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by simp [Rx, det_fin_three]; linarith⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

theorem rx_eq {u w : ℝ} {q : Fin 4 → ℝ} (h : Kq (Rx u w) *ᵥ q = (4 : ℝ) • q) : w * q 1 = (1 - u) * q 0 ∧ w * q 0 = (1 + u) * q 1 ∧ q 2 = 0 ∧ q 3 = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [Kq, Rx, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sum_ne {u w : ℝ} (hw : 0 ≤ w) {q : Fin 4 → ℝ} (q0 : q ≠ 0) (h : w * q 1 = (1 - u) * q 0 ∧ w * q 0 = (1 + u) * q 1 ∧ q 2 = 0 ∧ q 3 = 0) : q 0 + q 1 ≠ 0 := fun e => by
  obtain ⟨a, b, c, d⟩ := h
  have e' : q 0 = -q 1 := by linarith
  rw [e'] at a b
  have : (1 + w) * q 1 = 0 := by linarith
  have q1 : q 1 = 0 := (mul_eq_zero.1 this).resolve_left (by positivity)
  exact q0 (funext fun i => by fin_cases i; exacts [by show q 0 = 0; rw [e', q1, neg_zero], q1, c, d])

theorem same_sign {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc (-1) 1)) (h0 : ∀ r ∈ Set.Icc (-1 : ℝ) 1, f r ≠ 0) : 0 < f (-1) * f 1 := by
  by_contra t
  have m1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have m2 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have a := h0 _ m1; have b := h0 _ m2
  have l : (-1 : ℝ) ≤ 1 := by norm_num
  rcases lt_or_gt_of_ne a with p | p <;> rcases lt_or_gt_of_ne b with p' | p'
  · exact t (mul_pos_of_neg_of_neg p p')
  · obtain ⟨r, hr, e⟩ := intermediate_value_Icc l h ⟨p.le, p'.le⟩; exact h0 r hr e
  · obtain ⟨r, hr, e⟩ := intermediate_value_Icc' l h ⟨p'.le, p.le⟩; exact h0 r hr e
  · exact t (mul_pos p p')

/-- NO LIFT on a loop that goes once round -/
theorem no_lift {S : Type} [TopologicalSpace S] {q : S → Fin 4 → ℝ} (cq : Continuous q) (q0 : ∀ y, q y ≠ 0) {u w : S → ℝ} (h : ∀ y, Kq (Rx (u y) (w y)) *ᵥ q y = (4 : ℝ) • q y)
    {p p' : ℝ → S} (cp : Continuous p) (cp' : Continuous p') (hp : ∀ r ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w (p r) ∧ w (p' r) ≤ 0) (hA : p 1 = p' 1) (hB : p (-1) = p' (-1)) (uA : u (p 1) = 1) (uB : u (p (-1)) = -1) : False := by
  have c : ∀ i, Continuous fun y => q y i := fun i => (continuous_apply i).comp cq
  have s1 := same_sign (f := fun r => q (p r) 0 + q (p r) 1) (((c 0).comp cp).add ((c 1).comp cp)).continuousOn fun r hr => sum_ne (hp r hr).1 (q0 _) (rx_eq (h _))
  have s2 := same_sign (f := fun r => q (p' r) 0 - q (p' r) 1) (((c 0).comp cp').sub ((c 1).comp cp')).continuousOn fun r hr e => by
    obtain ⟨a, b, c, d⟩ := rx_eq (h (p' r))
    refine sum_ne (u := u (p' r)) (w := -w (p' r)) (by linarith [(hp r hr).2]) (q := ![q (p' r) 0, -q (p' r) 1, 0, 0]) (fun z => q0 (p' r) (funext fun i => ?_)) ⟨?_, ?_, rfl, rfl⟩ ?_
    · have z0 : q (p' r) 0 = 0 := congrFun z 0
      have z1 : -q (p' r) 1 = 0 := congrFun z 1
      fin_cases i; exacts [z0, neg_eq_zero.1 z1, c, d]
    · show -w (p' r) * -q (p' r) 1 = (1 - u (p' r)) * q (p' r) 0; linarith
    · show -w (p' r) * q (p' r) 0 = (1 + u (p' r)) * -q (p' r) 1; linarith
    · show q (p' r) 0 + -q (p' r) 1 = 0; linarith
  obtain ⟨a1, a2, -, -⟩ := rx_eq (h (p 1))
  obtain ⟨b1, b2, -, -⟩ := rx_eq (h (p (-1)))
  beta_reduce at s1 s2
  rw [← hA, ← hB] at s2
  have q1A : q (p 1) 1 = 0 := by
    rw [uA] at a1 a2
    have : w (p 1) * q (p 1) 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at a2; linarith
    · exact e
  have q0B : q (p (-1)) 0 = 0 := by
    rw [uB] at b1 b2
    have : w (p (-1)) * q (p (-1)) 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at b1; linarith
    · exact e
  rw [q1A, q0B] at s1 s2
  linarith

end PT4.Jo
