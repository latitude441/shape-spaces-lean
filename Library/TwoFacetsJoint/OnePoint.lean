/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameProducts
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoFacetsJoint.PositiveRoom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Tests of the slab theorem.
One point: each body has a corner; the two frames are bases of h = 0, so they differ by an invertible real matrix; Gauss elimination writes it as a product of matrices 1 + c E_ij, a positive diagonal matrix and a diagonal matrix of signs. Example: the standard simplex and its image.

Notes on the statements. The tests use `slab_frame` with no change. No cited theorem.

=== STATEMENTS
* slab_pt : Over S = one point any two cones over 3-polytopes in R^4 on the positive side of h are the ends of one slab: the hypothesis on the frames is always true there.
* eprod_univ : With all functions allowed, each constant invertible real matrix is a product
* frame_mat : The frames of two simplices differ by an invertible matrix
-/

/-! # Two facets joint: one point

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Jl

open PT4.Dm PT4.Jc

attribute [local instance] Classical.propDecidable

section

variable {S : Type} {F : Set (S → ℝ)}

theorem EProd.lst {M : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : EProd (Set.univ : Set (S → ℝ)) M) (L : List (Matrix.TransvectionStruct (Fin 3) ℝ)) : EProd Set.univ fun y => M y * (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  induction L generalizing M with
  | nil => simpa using hM
  | cons t L ih =>
    have := ih (hM.ele t.i t.j t.hij (fun _ => t.c) trivial)
    simpa [Matrix.mul_assoc, Matrix.TransvectionStruct.toMatrix] using this

/-- with all functions allowed, each constant invertible real matrix is a product -/
theorem eprod_univ {K : Matrix (Fin 3) (Fin 3) ℝ} (kd : K.det ≠ 0) : EProd (Set.univ : Set (S → ℝ)) fun _ => K := by
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec K
  have dn : ∀ i, D i ≠ 0 := fun i q => kd (by rw [hD, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) q]; simp)
  let s : Fin 3 → ℝ := fun i => if D i < 0 then -1 else 1
  have e1 := (EProd.one (S := S)).lst L
  have e2 := e1.dia (fun _ i => |D i|) (fun _ => trivial) fun _ i => abs_pos.2 (dn i)
  have e3 := e2.con (diagonal s) (fun i j => by
    rw [Matrix.diagonal_apply]; split_ifs
    · simp only [s]; split_ifs; exacts [isAlgebraic_one.neg, isAlgebraic_one]
    · exact isAlgebraic_zero) (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => by simp only [s]; split_ifs <;> norm_num)
  have e4 := e3.lst L'
  have ds : diagonal (fun i => |D i|) * diagonal s = diagonal D := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [s]; split_ifs with q
    · rw [abs_of_neg q]; ring
    · rw [abs_of_nonneg (not_lt.1 q), mul_one]
  convert e4 using 1
  funext y
  rw [one_mul, Matrix.mul_assoc _ (diagonal _) (diagonal s), ds]; exact hD

end

/-- the frames of two simplices differ by an invertible matrix -/
theorem frame_mat {h : EV 4} {T T' : Fin 4 → EV 4} (G : Good (Set.univ : Set (Unit → ℝ)) (fun _ => h) fun _ => T) (G' : Good (Set.univ : Set (Unit → ℝ)) (fun _ => h) fun _ => T') :
    ∃ K : Matrix (Fin 3) (Fin 3) ℝ, K.det ≠ 0 ∧ cfr (fun _ : Unit => h) (fun _ => T') 0 1 2 3 = bm (cfr (fun _ => h) (fun _ => T) 0 1 2 3) fun _ => K := by
  have cs : ∀ (U : Fin 4 → EV 4) (i : Fin 3), cfr (fun _ : Unit => h) (fun _ => U) 0 1 2 3 () i = nrm h (U i.succ) - nrm h (U 0) := fun U i => by fin_cases i <;> rfl
  have n0 : ∀ (U : Fin 4 → EV 4), Good (Set.univ : Set (Unit → ℝ)) (fun _ => h) (fun _ => U) → ∀ i : Fin 3, h ⬝ᵥ (nrm h (U i.succ) - nrm h (U 0)) = 0 := fun U G i => by
    have a : h ⬝ᵥ U i.succ ≠ 0 := (G.pos () i.succ).ne'
    have b : h ⬝ᵥ U 0 ≠ 0 := (G.pos () 0).ne'
    unfold nrm; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ a, inv_mul_cancel₀ b, sub_self]
  -- a vector of h = 0 in the frame
  have ex : ∀ z : EV 4, h ⬝ᵥ z = 0 → z = ∑ i : Fin 3, ((dl (fun _ : Unit => T) () i.succ ⬝ᵥ z) * (h ⬝ᵥ T i.succ)) • (nrm h (T i.succ) - nrm h (T 0)) := fun z hz => by
    have e := G.exp' () z
    have r : ∀ k, T k = (h ⬝ᵥ T k) • nrm h (T k) := fun k => by unfold nrm; rw [smul_smul, mul_inv_cancel₀ (G.pos () k).ne', one_smul]
    have e0 : (dl (fun _ : Unit => T) () 0 ⬝ᵥ z) * (h ⬝ᵥ T 0) + ∑ i : Fin 3, (dl (fun _ : Unit => T) () i.succ ⬝ᵥ z) * (h ⬝ᵥ T i.succ) = 0 := by
      have := congrArg (h ⬝ᵥ ·) e
      simp only [hz, Fin.sum_univ_succ (n := 3), dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at this
      exact this.symm
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [eq_neg_of_add_eq_zero_right e0, neg_smul, sub_neg_eq_add]
    conv_lhs => rw [e, Fin.sum_univ_succ (n := 3)]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, ← r]
    · rw [mul_smul, ← r]
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (dl (fun _ : Unit => T) () i.succ ⬝ᵥ (nrm h (T' j.succ) - nrm h (T' 0))) * (h ⬝ᵥ T i.succ)
  have eK : ∀ j, nrm h (T' j.succ) - nrm h (T' 0) = ∑ i, K i j • (nrm h (T i.succ) - nrm h (T 0)) := fun j => ex _ (n0 T' G' j)
  refine ⟨K, fun q => ?_, ?_⟩
  · obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    have s : ∑ j, v j • (nrm h (T' j.succ) - nrm h (T' 0)) = 0 := by
      simp only [eK, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_smul]
      have := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [show ∑ j, v j * K i j = 0 by rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _, zero_smul]
    refine v0 (funext fun j => ?_)
    have := congrArg (dl (fun _ : Unit => T') () j.succ ⬝ᵥ ·) s
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_sub, nrm, G'.dual, dotProduct_zero, smul_eq_mul] at this
    simp only [Fin.succ_inj, Fin.succ_ne_zero, ite_false, mul_zero, sub_zero, mul_ite, mul_one] at this
    rw [Finset.sum_ite_eq Finset.univ j] at this
    simp only [Finset.mem_univ, ite_true] at this
    exact (mul_eq_zero.1 this).resolve_right (inv_pos.2 (G'.pos () j.succ)).ne'
  · funext y j
    rw [show cfr (fun _ : Unit => h) (fun _ => T') 0 1 2 3 y j = _ from cs T' j, eK]
    exact Finset.sum_congr rfl fun i _ => by rw [show cfr (fun _ : Unit => h) (fun _ => T) 0 1 2 3 y i = _ from cs T i]

theorem pol_inc {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 4} {l : Φ → EV 4} (P : Pol x l) : ∃ A a, l A ⬝ᵥ x a = 0 := by
  have : Nonempty V := by
    by_contra q; rw [not_nonempty_iff] at q
    have : Nonempty Φ → False := fun ⟨f⟩ => by obtain ⟨v, -⟩ := P.nz f; exact q.false v
    obtain ⟨c, -, hc⟩ := P.comp (fun _ => 1) fun f => (this ⟨f⟩).elim
    have := congrFun hc 0
    simp at this
  obtain ⟨v⟩ := this
  obtain ⟨A, -⟩ := (Pol.sw P).nz v
  obtain ⟨a, ha⟩ := fac_ne P (by norm_num) A
  exact ⟨A, a, ha⟩

/-- THE CASE S = ONE POINT: any two bodies are the ends of a slab -/
theorem slab_pt {h : EV 4} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 4} {l : Φ → EV 4} (P : Pol x l) (h0 : ∀ v, 0 < h ⬝ᵥ x v) {V' Φ' : Type} [Fintype V'] [Fintype Φ'] {x' : V' → EV 4} {l' : Φ' → EV 4} (P' : Pol x' l') (h0' : ∀ v, 0 < h ⬝ᵥ x' v) :
    Slab (Set.univ : Set (Unit → ℝ)) (fun _ => h) (fun _ => x) fun _ => x' := by
  have hF := univ_cls Unit
  have Q : Fam (Set.univ : Set (Unit → ℝ)) (fun _ => x) (fun _ => l) (tb x l) := ⟨fun _ => P, fun _ _ _ => Iff.rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  have Q' : Fam (Set.univ : Set (Unit → ℝ)) (fun _ => x') (fun _ => l') (tb x' l') := ⟨fun _ => P', fun _ _ _ => Iff.rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨A, a, ha⟩ := pol_inc P
  obtain ⟨A', a', ha'⟩ := pol_inc P'
  obtain ⟨b, c, d, B, C⟩ := cor_ex Q ha
  obtain ⟨b', c', d', B', C'⟩ := cor_ex Q' ha'
  have hh : CV (Set.univ : Set (Unit → ℝ)) fun _ => h := fun _ => trivial
  have G := (slab_corner hF hh Q (fun _ => h0) C).1
  have G' := (slab_corner hF hh Q' (fun _ => h0') C').1
  obtain ⟨K, kd, e⟩ := frame_mat G G'
  exact slab_frame hF hh Q (fun _ => h0) Q' (fun _ => h0') C C' (eprod_univ kd) e

end PT4.Jl
