/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.NullHomotopy
public import Library.KeptFace.ParityFlag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The frames of two complete flags of a family of 4-polytopes differ by a null-homotopic map.
The frame is independent: the form of the face f i is 0 on b(f 1), .., b(f i) and positive on b(f (i+1)) (`tri`). Let f' differ from f at the place j + 1 only, b' = b(f' (j+1)) = the sum of c_i b(f (i+1)). Forms of f i, i > j + 1, from above: c_i = 0. The form of f (j+1) is 0 on the lower ones and positive on b': c_(j+1) > 0. The form of f' (j+1) is 0 on b' and on the lower ones: 0 = c_j A + c_(j+1) B with A, B > 0. So c_j < 0. The matrix is 1 but for the column j with the entry c_j < 0 at the place j. So the segment to diag(1, .., -1, .., 1) stays invertible, and the last column does not move, since j <= 3.

Notes on the statements. No cited theorem.

=== STATEMENTS
* tri : Independent by a triangular table of forms
* step_neg : The coefficients of one step: negative at the place that changes
-/

/-! # Two polygons joint: flag frames

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval Module

namespace PT4.Jo

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Au (Fl Adj flag_conn)

open PT4.Dm

/-- the matrix with the given columns -/
def colM (w : Fin 5 → EV 5) : M5 := (Matrix.of w)ᵀ

/-- independent by a triangular table of forms -/
theorem tri {w n : Fin 5 → EV 5} (sg : Equiv.Perm (Fin 5)) (h : ∀ i j, j < i → n i ⬝ᵥ w (sg j) = 0) (h' : ∀ i, n i ⬝ᵥ w (sg i) ≠ 0) : (colM w).det ≠ 0 := by
  have e : ∀ i j, (Matrix.of n * (colM w).submatrix id sg) i j = n i ⬝ᵥ w (sg j) := fun i j => rfl
  have d : (Matrix.of n * (colM w).submatrix id sg).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [e]; exact h' i
    · intro i j hij
      rw [e]; exact h i j hij
  rw [det_mul, det_permute'] at d
  exact right_ne_zero_of_mul (right_ne_zero_of_mul d)

variable {V : Type} [Fintype V]

open Classical in
/-- the sum of the vectors of a face -/
noncomputable def bs (x : V → EV 5) (Z : Set V) : EV 5 := ∑ v, if v ∈ Z then x v else 0

theorem dot_bs (n : EV 5) (x : V → EV 5) (Z : Set V) [DecidablePred (· ∈ Z)] : n ⬝ᵥ bs x Z = ∑ v, if v ∈ Z then n ⬝ᵥ x v else 0 := by
  rw [bs, dotProduct_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ Z
  · simp only [h, ite_true]
  · simp only [h, ite_false, dotProduct_zero]

/-- a form of a face -/
theorem vf_form {x : V → EV 5} {A : Set V} (h : Vf x A) : ∃ n : EV 5, (∀ v ∈ A, n ⬝ᵥ x v = 0) ∧ ∀ v, v ∉ A → 0 < n ⬝ᵥ x v := by
  obtain ⟨f, f1, f2⟩ := h
  have e : ∀ w, (dotProductEquiv ℝ (Fin 5)).symm f ⬝ᵥ w = f w := fun w => by
    have := (dotProductEquiv ℝ (Fin 5)).apply_symm_apply f
    exact congrArg (fun q : Dual ℝ (EV 5) => q w) this
  exact ⟨(dotProductEquiv ℝ (Fin 5)).symm f, fun v hv => by rw [e]; exact f1 v hv, fun v hv => by rw [e]; exact f2 v hv⟩

theorem bs_zero {x : V → EV 5} {A Z : Set V} {n : EV 5} (h1 : ∀ v ∈ A, n ⬝ᵥ x v = 0) (h : Z ⊆ A) : n ⬝ᵥ bs x Z = 0 := by
  classical
  rw [dot_bs]
  exact Finset.sum_eq_zero fun v _ => by
    split_ifs with q
    exacts [h1 v (h q), rfl]

theorem bs_pos {x : V → EV 5} {A Z : Set V} {n : EV 5} (h1 : ∀ v ∈ A, n ⬝ᵥ x v = 0) (h2 : ∀ v, v ∉ A → 0 < n ⬝ᵥ x v) (h : ¬ Z ⊆ A) : 0 < n ⬝ᵥ bs x Z := by
  classical
  obtain ⟨v, hv, hA⟩ := Set.not_subset.1 h
  rw [dot_bs]
  refine Finset.sum_pos' (fun w _ => ?_) ⟨v, Finset.mem_univ v, by rw [ite_eq_left hv]; exact h2 v hA⟩
  split_ifs with q
  · by_cases a : w ∈ A
    exacts [(h1 w a).ge, (h2 w a).le]
  · exact le_rfl

/-- a chain of faces -/
def Chn (x : V → EV 5) (f : ℕ → Set V) : Prop := ∀ i < 5, Vf x (f i) ∧ f i ⊂ f (i + 1)

theorem Chn.sub {x : V → EV 5} {f : ℕ → Set V} (h : Chn x f) {i k : ℕ} (hk : k ≤ 5) (hi : i ≤ k) : f i ⊆ f k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hi]
  | succ k ih =>
    rcases Nat.of_le_succ hi with q | q
    · exact (ih (by omega) q).trans (h k (by omega)).2.1
    · rw [q]

/-- the columns of the frame of a flag -/
noncomputable def flw (x : V → EV 5) (f : ℕ → Set V) : Fin 5 → EV 5 := fun j => bs x (f (j.1 + 1))

theorem chn_det {x : V → EV 5} {f : ℕ → Set V} (h : Chn x f) : (colM (flw x f)).det ≠ 0 := by
  choose n n1 n2 using fun i : Fin 5 => vf_form (h i i.2).1
  exact tri 1 (fun i j ij => by have : j.1 < i.1 := ij; exact bs_zero (n1 i) (h.sub (i := j.1 + 1) (by omega) (by omega))) fun i => (bs_pos (n1 i) (n2 i) (h i i.2).2.2).ne'

theorem col_mul (w : Fin 5 → EV 5) (C : M5) (i j : Fin 5) : (colM w * C) i j = ∑ k, C k j * w k i := by
  rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- the coefficients of one step: negative at the place that changes -/
theorem step_neg {x : V → EV 5} {f : ℕ → Set V} (h : Chn x f) {j : ℕ} (hj : j < 4) {Z : Set V} (hZ : Vf x Z) (h1 : f j ⊆ Z) (h2 : Z ⊆ f (j + 2)) (h3 : ¬ Z ⊆ f (j + 1)) (h4 : ¬ f (j + 1) ⊆ Z) {c : Fin 5 → ℝ}
    (e : bs x Z = ∑ k, c k • bs x (f (k.1 + 1))) : c ⟨j, by omega⟩ < 0 := by
  have ed : ∀ n : EV 5, n ⬝ᵥ bs x Z = ∑ k, c k * (n ⬝ᵥ bs x (f (k.1 + 1))) := fun n => by
    rw [e, dotProduct_sum]; exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]
  have top : ∀ m : ℕ, ∀ i : Fin 5, 4 - i.1 = m → j + 1 < i.1 → c i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hm hi
      obtain ⟨n, n1, n2⟩ := vf_form (h i.1 i.2).1
      have q := ed n
      rw [bs_zero n1 (h2.trans (h.sub (by omega) (by omega))), Finset.sum_eq_single i] at q
      · exact (mul_eq_zero.1 q.symm).resolve_right (bs_pos n1 n2 (h i.1 i.2).2.2).ne'
      · intro k _ ki
        rcases lt_or_gt_of_ne (fun t => ki (Fin.ext t) : k.1 ≠ i.1) with t | t
        · rw [bs_zero n1 (h.sub (by omega) (by omega)), mul_zero]
        · rw [ih (4 - k.1) (by omega) k rfl (by omega), zero_mul]
      · exact fun t => absurd (Finset.mem_univ i) t
  let j0 : Fin 5 := ⟨j, by omega⟩
  let j1 : Fin 5 := ⟨j + 1, by omega⟩
  have pos1 : 0 < c j1 := by
    obtain ⟨n, n1, n2⟩ := vf_form (h (j + 1) (by omega)).1
    have q := ed n
    have p := bs_pos n1 n2 h3
    rw [Finset.sum_eq_single j1] at q
    · rw [q] at p
      exact pos_of_mul_pos_left p (bs_pos n1 n2 (h (j + 1) (by omega)).2.2).le
    · intro k _ ki
      rcases lt_or_gt_of_ne (fun t => ki (Fin.ext t) : k.1 ≠ j + 1) with t | t
      · rw [bs_zero n1 (h.sub (by omega) (by omega)), mul_zero]
      · rw [top _ k rfl (by omega), zero_mul]
    · exact fun t => absurd (Finset.mem_univ _) t
  obtain ⟨n, n1, n2⟩ := vf_form hZ
  have q := ed n
  rw [bs_zero n1 le_rfl, Finset.sum_eq_add j0 j1 (fun t => by have := congrArg Fin.val t; simp [j0, j1] at this)] at q
  · have a := bs_pos n1 n2 h4
    have b := bs_pos n1 n2 (fun t : f (j + 1 + 1) ⊆ Z => h4 ((h (j + 1) (by omega)).2.1.trans t))
    have q' : 0 = c j0 * (n ⬝ᵥ bs x (f (j + 1))) + c j1 * (n ⬝ᵥ bs x (f (j + 1 + 1))) := q
    have : c j0 * (n ⬝ᵥ bs x (f (j + 1))) < 0 := by have := mul_pos pos1 b; linarith
    exact neg_of_mul_neg_left this a.le
  · rintro k _ ⟨k0, k1⟩
    have k0' : k.1 ≠ j := fun t => k0 (Fin.ext t)
    have k1' : k.1 ≠ j + 1 := fun t => k1 (Fin.ext t)
    rcases lt_or_gt_of_ne k0' with t | t
    · rw [bs_zero n1 ((h.sub (by omega) (by omega)).trans h1), mul_zero]
    · rw [top _ k rfl (by omega), zero_mul]
  · exact fun t => absurd (Finset.mem_univ _) t
  · exact fun t => absurd (Finset.mem_univ _) t

variable {S : Type} [TopologicalSpace S] {x : S → V → EV 5}

end PT4.Jo
