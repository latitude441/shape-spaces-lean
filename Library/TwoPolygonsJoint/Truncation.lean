/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.CutPolytope

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

R8, THE TRUNCATION.
(P1): `tr_four`. The list is a double description: the cone {N >= 0} is the sum of its extreme rays (`cone_add`), and these are found; each form is 0 at a vertex u_t with exactly four forms, so `pol_simple` gives the rest. (P2): the vertices of one facet are connected in it (`face_conn`); the facet N_q has only vertices u_t with corner q; for an edge e = {q, q'} with two unmarked ends the facet N_e has only new vertices and joins q to q'; the unmarked part of X_y is connected. (P3): each facet of X_y at a marked vertex has a new vertex, and the facets of X_y at a vertex have only that ray in common.

Notes on the statements. The truncation of the text also cuts the 2-faces; this is not necessary for (P1) to (P3): a 2-face is on exactly two facets. The hypothesis that S is closed is not used. No cited theorem, no small functions.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: truncation

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Fa

section

variable {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {x : M ⊕ W → EV 5} {l : Φ → EV 5} {Z : Φ → M ⊕ W → Prop}

theorem al0 (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {z : EV 5} (h : ∀ F, l F ⬝ᵥ z = 0) : z = 0 := by
  have := span_clo P (B := ∅) (by have := clo_nil P tab; rwa [tab_eq tab] at this) (z := z) fun F _ => h F
  rwa [Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at this

end

/-- THE COMPARISON NUMBER is regular -/
theorem dep_reg {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : Basic E H → M ⊕ W → EV 5} {l : Basic E H → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} (P : ∀ y, Pol (x y) (l y)) (tab : ∀ y F v, l y F ⬝ᵥ x y v = 0 ↔ Z F v)
    (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) : ∃ c : Basic E H → ℝ, Reg E H c ∧ ∀ y, Dep (x y) (l y) Z (c y) := by
  classical
  let I : Basic E H → ℝ := fun y => 1 + ∑ F, ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹
  let K : Basic E H → ℝ := fun y => 1 + ∑ F, ∑ w, l y F ⬝ᵥ x y w
  have nn : ∀ y F w, 0 ≤ l y F ⬝ᵥ x y w := fun y => (P y).nn
  have i0 : ∀ y F w, 0 ≤ if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹ := fun y F w => by split_ifs; exacts [le_rfl, inv_nonneg.2 (nn y F w)]
  have I1 : ∀ y, 1 ≤ I y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => i0 y F w)
  have K1 : ∀ y, 1 ≤ K y := fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun w _ => nn y F w)
  have IK : ∀ y, 1 ≤ I y * K y := fun y => one_le_mul_of_one_le_of_one_le (I1 y) (K1 y)
  have lx : ∀ F w, Reg E H fun y => l y F ⬝ᵥ x y w := fun F w => Reg.dot (lr F) (xr w)
  refine ⟨fun y => (I y * K y)⁻¹, Reg.inv (Reg.mul (Reg.add Reg.one (Reg.sum _ fun F => Reg.sum _ fun w => ?_)) (Reg.add Reg.one (Reg.sum _ fun F => Reg.sum _ fun w => lx F w))) fun y => by have := IK y; exact ne_of_gt (by linarith), fun y => ⟨inv_pos.2 (by have := IK y; linarith), inv_le_one_of_one_le₀ (IK y), fun B hB w hw => ?_⟩⟩
  · by_cases h : Z F w
    · simp only [if_pos h]; exact Reg.zero
    · simp only [if_neg h]; exact Reg.inv (lx F w) fun y k => h ((tab y F w).1 k)
  · obtain ⟨F, hF, hw'⟩ : ∃ F, (∀ v ∈ B, Z F v) ∧ ¬ Z F w := by by_contra k; push Not at k; exact hw (hB w k)
    have p1 : 0 < l y F ⬝ᵥ x y w := lt_of_le_of_ne (nn y F w) fun k => hw' ((tab y F w).1 k.symm)
    have a1 : l y F ⬝ᵥ x y w ≤ al (l y) Z B ⬝ᵥ x y w := by
      rw [al_dot]
      have := Finset.single_le_sum (f := fun F => if ∀ v ∈ B, Z F v then l y F ⬝ᵥ x y w else 0) (fun F _ => by split_ifs; exacts [nn y F w, le_rfl]) (Finset.mem_univ F)
      simp only [if_pos hF] at this; exact this
    have a2 : al (l y) Z ∅ ⬝ᵥ x y w ≤ K y := by
      rw [al_dot]
      refine le_trans (Finset.sum_le_sum fun F _ => ?_) (le_add_of_nonneg_left zero_le_one)
      rw [if_pos (by simp)]
      exact Finset.single_le_sum (f := fun w => l y F ⬝ᵥ x y w) (fun w _ => nn y F w) (Finset.mem_univ w)
    have a3 : (l y F ⬝ᵥ x y w)⁻¹ ≤ I y := by
      have b1 := Finset.single_le_sum (f := fun w => if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹) (fun w _ => i0 y F w) (Finset.mem_univ w)
      have b2 := Finset.single_le_sum (f := fun F => ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹) (fun F _ => Finset.sum_nonneg fun w _ => i0 y F w) (Finset.mem_univ F)
      simp only [if_neg hw'] at b1
      have : (l y F ⬝ᵥ x y w)⁻¹ ≤ ∑ F, ∑ w, if Z F w then 0 else (l y F ⬝ᵥ x y w)⁻¹ := b1.trans b2
      show _ ≤ 1 + _; linarith
    refine le_trans ?_ a1
    have Ip : 0 < I y := by have := I1 y; linarith
    have Kp : 0 < K y := by have := K1 y; linarith
    rw [inv_mul_le_iff₀ (mul_pos Ip Kp)]
    have a4 : 1 ≤ I y * (l y F ⬝ᵥ x y w) := by have := mul_le_mul_of_nonneg_right a3 p1.le; rwa [inv_mul_cancel₀ p1.ne'] at this
    calc al (l y) Z ∅ ⬝ᵥ x y w ≤ K y := a2
      _ = 1 * K y := (one_mul _).symm
      _ ≤ (I y * (l y F ⬝ᵥ x y w)) * K y := mul_le_mul_of_nonneg_right a4 Kp.le
      _ = I y * K y * (l y F ⬝ᵥ x y w) := by ring

section

variable {M W Φ : Type} [Fintype M] [Fintype W] [Fintype Φ] {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : Basic E H → M ⊕ W → EV 5} {l : Basic E H → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} {c : Basic E H → ℝ}

theorem al_reg (lr : ∀ f a, Reg E H fun y => l y f a) (B : Set (M ⊕ W)) (a : Fin 5) : Reg E H fun y => al (l y) Z B a := by
  classical
  have : (fun y => al (l y) Z B a) = fun y => ∑ F, if ∀ w ∈ B, Z F w then l y F a else 0 := by
    funext y; unfold al; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun F _ => by split_ifs <;> rfl
  rw [this]
  exact Reg.sum _ fun F => by split_ifs; exacts [lr F a, Reg.zero]

theorem NN_reg (lr : ∀ f a, Reg E H fun y => l y f a) (cr : Reg E H c) (f : W ⊕ (EE Z ⊕ Φ)) (a : Fin 5) : Reg E H fun y => NN (l y) Z (c y) f a := by
  have q : ∀ n : ℕ, Reg E H fun _ => ((n : ℝ))⁻¹ := fun n => by simpa using Reg.const (E := E) (H := H) ((n : ℚ)⁻¹)
  rcases f with q0 | e | F
  · refine Reg.sub (al_reg lr _ a) (Reg.mul ?_ (al_reg lr _ a))
    simpa [div_eq_mul_inv] using Reg.mul cr (q 8)
  · refine Reg.sub (al_reg lr _ a) (Reg.mul ?_ (al_reg lr _ a))
    simpa [div_eq_mul_inv, pow_two] using Reg.mul (Reg.mul cr cr) (q 64)
  · exact lr F a

end

end PT4.Jc
