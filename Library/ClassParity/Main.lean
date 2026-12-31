/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ClassParity.Even
public import Library.Polytopes.ClassSpaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem B (i). Written from the Lean proof.

bs_star. A space that is homeomorphic to a basic set over Q has the property of star_even, because a homeomorphism takes an open embedding to an open embedding.
cls_star. The space of the classes with names of a polytope of any dimension is homeomorphic to a basic set over Q; use bs_star.
no_end and interval_not. The half-open interval [0,1) is the star with one leg, and 1 is odd. So it has no open embedding into the space of classes. It is an open subset of [0,1]. So a homeomorphism from the space of classes to [0,1] would give such an open embedding.
basic_axes. For each m the points w of R^m with w_i w_j = 0 for different i, j and w_i^2 < 1 for all i are given by finitely many polynomial equations and strict inequalities with rational coefficients. The positive half and the negative half of each axis are two legs, so this set is a star with 2m legs.

=== STATEMENTS
* cls_star : Let v be a polytope of any dimension with finitely many vertices. If there is an open embedding of the star with k half-open legs into the space of the classes with names of v, then k is even.
* interval_not : For no polytope v, of any dimension, is the space of the classes with names homeomorphic to the closed interval [0,1].
* basic_axes : The set of the points w of R^m with w_i w_j = 0 for i not equal to j and w_i^2 < 1 for all i is a basic set over Q.
-/

/-! # Class parity

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial

namespace PT4.Spc

open Set Topology

open PU6 (IsPolytope)

open PT4.G

/-- basic sets over ℚ: the number of legs of a star neighbourhood is even -/
theorem bs_star {A : Type} [TopologicalSpace A] (h : BS A) {k : ℕ} (e : Star k → A) (he : IsOpenEmbedding e) : Even k := by
  classical
  obtain ⟨ν, i, S, ⟨E, P, hS⟩, ⟨f⟩⟩ := h
  refine star_even (E.image (MvPolynomial.map (algebraMap ℚ ℝ))) (P.image (MvPolynomial.map (algebraMap ℚ ℝ))) (S := S) ?_ (f.symm ∘ e) (f.symm.isOpenEmbedding.comp he)
  rw [hS]
  ext x
  have key : ∀ f : MvPolynomial ν ℚ, MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) f) = MvPolynomial.aeval x f := fun f => by rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  simp only [mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, key]

/-- THE PARITY OF THE SPACE OF CLASSES. v a polytope of any dimension. If a class has an open neighbourhood in M(v) that is a star with k legs, then k is even. -/
theorem cls_star {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {k : ℕ} (e : Star k → Cls v) (he : IsOpenEmbedding e) : Even k := bs_star (bs_cls hv) e he

/-- the star with one leg is [0,1) -/
noncomputable def star1 : Star 1 ≃ₜ Ico (0 : ℝ) 1 where
  toFun z := ⟨z.1 0, z.2.1 0⟩
  invFun s := ⟨fun _ => s.1, fun _ => s.2, fun i j h => absurd (Subsingleton.elim i j) h⟩
  left_inv z := Subtype.ext (funext fun i => congrArg z.1 (Subsingleton.elim _ _))
  right_inv s := rfl
  continuous_toFun := Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_subtype_val) _

/-- no open part of M(v) is a half-open interval: a space of classes has no end point -/
theorem no_end {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (e : Ico (0 : ℝ) 1 → Cls v) (he : IsOpenEmbedding e) : False :=
  absurd (cls_star hv (e ∘ star1) (he.comp star1.isOpenEmbedding)) (by decide)

theorem ico_in_icc : IsOpenEmbedding (Set.inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)) := by
  refine ⟨Topology.IsEmbedding.inclusion _, ?_⟩
  have : range (Set.inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)) = {x | x.1 < 1} := by
    ext x; rw [range_inclusion]; exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩
  rw [this]; exact isOpen_lt continuous_subtype_val continuous_const

/-- THE CLOSED INTERVAL [0,1] IS NOT HOMEOMORPHIC TO THE SPACE OF CLASSES OF ANY POLYTOPE, OF ANY DIMENSION -/
theorem interval_not {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : IsEmpty (Cls v ≃ₜ Icc (0 : ℝ) 1) :=
  ⟨fun Θ => no_end hv _ (Θ.symm.isOpenEmbedding.comp ico_in_icc)⟩

/-- m axes in the open cube -/
def Axes (m : ℕ) : Set (Fin m → ℝ) := {w | (∀ i, w i ^ 2 < 1) ∧ ∀ i j, i ≠ j → w i * w j = 0}

theorem basic_axes (m : ℕ) : Basic (Axes m) := by
  have : Axes m = (⋂ i, {w | 0 < aeval w (1 - X i ^ 2 : MvPolynomial (Fin m) ℚ)}) ∩ ⋂ p : {p : Fin m × Fin m // p.1 ≠ p.2}, {w | aeval w (X p.1.1 * X p.1.2 : MvPolynomial (Fin m) ℚ) = 0} := by
    ext w
    simp only [Axes, mem_inter_iff, mem_iInter, mem_ofPred_eq, _root_.map_sub, _root_.map_one, _root_.map_pow, _root_.map_mul, aeval_X, sub_pos, Subtype.forall, Prod.forall]
  rw [this]
  exact basic_inter (basic_iInter fun i => basic_lt _) (basic_iInter fun p => basic_eq _)

/-- the two halves of the m axes are 2m legs -/
noncomputable def axesHomeo (m : ℕ) : Axes m ≃ₜ Star (m * 2) where
  toFun w := ⟨fun a => let q := finProdFinEquiv.symm a; if q.2 = 0 then max (w.1 q.1) 0 else max (-w.1 q.1) 0, by
    have l : ∀ i, |w.1 i| < 1 := fun i => by have := w.2.1 i; exact (sq_lt_one_iff_abs_lt_one _).1 this
    refine ⟨fun a => ?_, fun a b h => ?_⟩
    · have := abs_lt.1 (l (finProdFinEquiv.symm a).1)
      dsimp only
      split_ifs
      · exact ⟨le_max_right _ _, max_lt this.2 zero_lt_one⟩
      · exact ⟨le_max_right _ _, max_lt (by linarith [this.1]) zero_lt_one⟩
    · dsimp only
      by_cases q : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have q2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun q2 => h (finProdFinEquiv.symm.injective (Prod.ext q q2))
        rw [q]
        rcases le_total 0 (w.1 (finProdFinEquiv.symm b).1) with s | s
        · split_ifs with u1 u2 u2
          · exact absurd (u1.trans u2.symm) q2
          · rw [max_eq_right (show -w.1 _ ≤ 0 by linarith), mul_zero]
          · rw [max_eq_right (show -w.1 _ ≤ 0 by linarith), zero_mul]
          · rw [max_eq_right (show -w.1 _ ≤ 0 by linarith), zero_mul]
        · split_ifs with u1 u2 u2
          · exact absurd (u1.trans u2.symm) q2
          · rw [max_eq_right s, zero_mul]
          · rw [max_eq_right s, mul_zero]
          · exact absurd (by omega) q2
      · rcases mul_eq_zero.1 (w.2.2 _ _ q) with z | z <;> rw [z] <;> simp⟩
  invFun z := ⟨fun i => z.1 (finProdFinEquiv (i, 0)) - z.1 (finProdFinEquiv (i, 1)), by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · have a := z.2.1 (finProdFinEquiv (i, 0))
      have b := z.2.1 (finProdFinEquiv (i, 1))
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]
      exact ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    · have k : ∀ s t : Fin 2, z.1 (finProdFinEquiv (i, s)) * z.1 (finProdFinEquiv (j, t)) = 0 := fun s t => z.2.2 _ _ fun q => h (congrArg Prod.fst (finProdFinEquiv.injective q))
      have := k 0 0; have := k 0 1; have := k 1 0; have := k 1 1
      show (_ - _) * (_ - _) = _
      nlinarith⟩
  left_inv w := Subtype.ext (funext fun i => by
    simp only [Equiv.symm_apply_apply]
    rcases le_total 0 (w.1 i) with s | s
    · simp [max_eq_left s, s]
    · simp [max_eq_right s, s])
  right_inv z := Subtype.ext (funext fun a => by
    obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [Equiv.symm_apply_apply]
    have ne : finProdFinEquiv (i, (0 : Fin 2)) ≠ finProdFinEquiv (i, (1 : Fin 2)) := fun h => by have := congrArg Prod.snd (finProdFinEquiv.injective h); simp at this
    have a := z.2.1 (finProdFinEquiv (i, 0))
    have b := z.2.1 (finProdFinEquiv (i, 1))
    rcases mul_eq_zero.1 (z.2.2 _ _ ne) with h | h
    · fin_cases s
      · simp only [Fin.zero_eta, if_true]; rw [h, zero_sub, max_eq_right (by linarith [b.1])]
      · have : ¬ ((⟨1, by norm_num⟩ : Fin 2) = 0) := by decide
        simp only [this, if_false]; rw [h, zero_sub, neg_neg]; exact max_eq_left b.1
    · fin_cases s
      · simp only [Fin.zero_eta, if_true]; rw [h, sub_zero]; exact max_eq_left a.1
      · have : ¬ ((⟨1, by norm_num⟩ : Fin 2) = 0) := by decide
        simp only [this, if_false]; rw [h, sub_zero, max_eq_right (by linarith [a.1])]; exact h.symm)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => by
    have c : Continuous fun w : Axes m => w.1 (finProdFinEquiv.symm a).1 := (continuous_apply _).comp continuous_subtype_val
    dsimp only
    split_ifs
    · exact c.max continuous_const
    · exact c.neg.max continuous_const) _
  continuous_invFun := by
    have c : ∀ a, Continuous fun z : Star (m * 2) => z.1 a := fun a => (continuous_apply a).comp continuous_subtype_val
    exact Continuous.subtype_mk (continuous_pi fun i => (c (finProdFinEquiv (i, 0))).sub (c (finProdFinEquiv (i, 1)))) _

end PT4.Spc
