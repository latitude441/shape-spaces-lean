/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.FreeFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

a_B: the sum of the facet forms round B; p = a_(empty). Forms: N_q = a_q - (c/8) p; N_e = a_e - (c^2/64) a_(e, marked part); N_F = l_F. For a triangle t = {q, v, b} the point u_t = mu_q x_q + mu_v x_v + mu_b x_b is the solution of N_q = N_e = 0, e = {q, v}, by the rule of Cramer.

The truncated polytope at one point y, part 1: forms, weights, table.
Let c p(x_w) <= a_B(x_w) for all closed B and w not in B, 0 < c <= 1. For z = sum zeta_w x_w, zeta >= 0, let the weight of w be P_w = zeta_w p(x_w), T their sum, off(B) the weight outside B. Then c off(B) <= a_B(z) <= off(B). N_q(z) = 0 gives off(q) <= T/8, N_q(z) >= 0 gives off(q) >= cT/8, N_e(z) = 0 gives off(e) <= (c/64) off(marked part of e). At u_t: P_q >= 7T/8 and P_v >= 7cT/64, and this decides all other signs.

Notes on the statements. No cited theorem, no small functions.

=== STATEMENTS
* wts : The truncated polytope at one point y, part 1: forms, weights, table.
-/

/-! # Two polygons joint: cut weights

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

variable {M W Φ : Type}

/-- the marked part -/
def mk0 (B : Set (M ⊕ W)) : Set (M ⊕ W) := B ∩ Set.range Sum.inl

/-- the edges with an unmarked end -/
def EE (Z : Φ → M ⊕ W → Prop) : Type := {e : Set (M ⊕ W) // ∃ q v, v ≠ .inr q ∧ e = {.inr q, v} ∧ Clo Z e}

theorem EE.at {Z : Φ → M ⊕ W → Prop} (e : EE Z) {q : W} (h : .inr q ∈ e.1) : ∃ v, v ≠ .inr q ∧ e.1 = {.inr q, v} := by
  obtain ⟨q1, v, h1, h2, -⟩ := e.2
  rw [h2] at h
  rcases h with h | h
  · cases h; exact ⟨v, h1, h2⟩
  · have h : (.inr q : M ⊕ W) = v := h
    subst h
    exact ⟨.inr q1, h1.symm, by rw [h2, Set.pair_comm]⟩

section

variable [Fintype M] [Fintype W] [Fintype Φ] {x : M ⊕ W → EV 5} {l : Φ → EV 5} {Z : Φ → M ⊕ W → Prop}

theorem tab_eq (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) : Z = fun F v => l F ⬝ᵥ x v = 0 := by funext F v; exact propext (tab F v).symm

/-- the forms -/
noncomputable def NN (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) : W ⊕ (EE Z ⊕ Φ) → EV 5
  | .inl q => al l Z {.inr q} - (c / 8) • al l Z ∅
  | .inr (.inl e) => al l Z e.1 - (c ^ 2 / 64) • al l Z (mk0 e.1)
  | .inr (.inr F) => l F

/-- the comparison number -/
structure Dep (x : M ⊕ W → EV 5) (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1
  cl : ∀ B, Clo Z B → ∀ w, w ∉ B → c * (al l Z ∅ ⬝ᵥ x w) ≤ al l Z B ⬝ᵥ x w

/-- the weight outside B -/
noncomputable def off (x : M ⊕ W → EV 5) (p : EV 5) (ζ : M ⊕ W → ℝ) (B : Set (M ⊕ W)) : ℝ := by classical exact ∑ w, if w ∈ B then 0 else ζ w * (p ⬝ᵥ x w)

theorem al_le (P : Pol x l) (B : Set (M ⊕ W)) (w : M ⊕ W) : al l Z B ⬝ᵥ x w ≤ al l Z ∅ ⬝ᵥ x w := by
  classical
  rw [al_dot, al_dot]
  exact Finset.sum_le_sum fun F _ => by
    rw [ite_eq_left (by simp : ∀ w ∈ (∅ : Set (M ⊕ W)), Z F w)]; split_ifs; exacts [le_rfl, P.nn F w]

theorem al_mem' (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {B : Set (M ⊕ W)} {v : M ⊕ W} (h : v ∈ B) : al l Z B ⬝ᵥ x v = 0 := by
  classical
  rw [al_dot]; exact Finset.sum_eq_zero fun F _ => by split_ifs with q; exacts [(tab F v).2 (q v h), rfl]

theorem clo_one' (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (v : M ⊕ W) : Clo Z {v} := by rw [tab_eq tab]; exact clo_one P v

theorem al_nn' (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (B : Set (M ⊕ W)) (v : M ⊕ W) : 0 ≤ al l Z B ⬝ᵥ x v := by rw [tab_eq tab]; exact al_nn P B v

theorem clo_nil (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) : Clo Z ∅ := fun v h => by
  obtain ⟨p, hp⟩ := P.pos
  obtain ⟨c, c0, hc⟩ := P.comp (-x v) fun F => by rw [dotProduct_neg, (tab F v).2 (h F (by simp)), neg_zero]
  have e := congrArg (p ⬝ᵥ ·) hc
  simp only [dotProduct_neg, dotProduct_sum, dotProduct_smul, smul_eq_mul] at e
  have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => mul_nonneg (c0 w) (hp w).le
  have := hp v
  linarith

theorem p_pos (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (w : M ⊕ W) : 0 < al l Z ∅ ⬝ᵥ x w := by
  have h := clo_nil P tab
  rw [tab_eq tab] at h ⊢; exact al_pos P h (by simp)

theorem clo_mk (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (e : EE Z) : Clo Z (mk0 e.1) := by
  obtain ⟨q, v, h1, h2, -⟩ := e.2
  rcases v with m | w
  · have : mk0 e.1 = {.inl m} := by
      rw [h2]; ext w; constructor
      · rintro ⟨k | k, ⟨m', h'⟩⟩
        · rw [k] at h'; cases h'
        · exact k
      · rintro rfl; exact ⟨.inr rfl, _, rfl⟩
    rw [this, tab_eq tab]; exact clo_one P _
  · have : mk0 e.1 = ∅ := by
      rw [h2]; ext w; constructor
      · rintro ⟨rfl | rfl, ⟨m', h'⟩⟩ <;> cases h'
      · intro h; cases h
    rw [this]; exact clo_nil P tab

/-- THE WEIGHTS -/
structure Wts (Z : Φ → M ⊕ W → Prop) (N : W ⊕ (EE Z ⊕ Φ) → EV 5) (p : EV 5) (x : M ⊕ W → EV 5) (c : ℝ) (ζ : M ⊕ W → ℝ) (z : EV 5) : Prop where
  nn : ∀ w, 0 ≤ ζ w * (p ⬝ᵥ x w)
  T : p ⬝ᵥ z = off x p ζ ∅
  mono : ∀ A B : Set (M ⊕ W), A ⊆ B → off x p ζ B ≤ off x p ζ A
  sub : ∀ A B C : Set (M ⊕ W), A ∩ B ⊆ C → off x p ζ C ≤ off x p ζ A + off x p ζ B
  one : ∀ B w, w ∉ B → ζ w * (p ⬝ᵥ x w) ≤ off x p ζ B
  rest : ∀ B v, off x p ζ B ≤ ζ v * (p ⬝ᵥ x v) + off x p ζ (insert v B)
  q0 : ∀ q, N (.inl q) ⬝ᵥ z = 0 → off x p ζ {.inr q} ≤ off x p ζ ∅ / 8
  q1 : ∀ q, 0 ≤ N (.inl q) ⬝ᵥ z → c * off x p ζ ∅ / 8 ≤ off x p ζ {.inr q}
  e0 : ∀ e : EE Z, N (.inr (.inl e)) ⬝ᵥ z = 0 → off x p ζ e.1 ≤ c / 64 * off x p ζ (mk0 e.1)
  e1 : ∀ e : EE Z, 0 ≤ N (.inr (.inl e)) ⬝ᵥ z → c ^ 3 / 64 * off x p ζ (mk0 e.1) ≤ off x p ζ e.1
  qp : ∀ q, off x p ζ ∅ / 8 < off x p ζ {.inr q} → 0 < N (.inl q) ⬝ᵥ z
  ep : ∀ e : EE Z, c / 64 * off x p ζ ∅ < off x p ζ e.1 → 0 < N (.inr (.inl e)) ⬝ᵥ z

theorem wts (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) {ζ : M ⊕ W → ℝ} (h0 : ∀ w, 0 ≤ ζ w) {z : EV 5} (hz : z = ∑ w, ζ w • x w) : Wts Z (NN l Z c) (al l Z ∅) x c ζ z := by
  classical
  set p := al l Z ∅
  have pp : ∀ w, 0 < p ⬝ᵥ x w := p_pos P tab
  have nn : ∀ w, 0 ≤ ζ w * (p ⬝ᵥ x w) := fun w => mul_nonneg (h0 w) (pp w).le
  have val : ∀ y : EV 5, y ⬝ᵥ z = ∑ w, ζ w * (y ⬝ᵥ x w) := fun y => by rw [hz, dotProduct_sum]; exact Finset.sum_congr rfl fun w _ => by rw [dotProduct_smul, smul_eq_mul]
  have T : p ⬝ᵥ z = off x p ζ ∅ := by rw [val]; unfold off; exact Finset.sum_congr rfl fun w _ => by simp
  have off0 : ∀ B, 0 ≤ off x p ζ B := fun B => Finset.sum_nonneg fun w _ => by split_ifs; exacts [le_rfl, nn w]
  have mono : ∀ A B : Set (M ⊕ W), A ⊆ B → off x p ζ B ≤ off x p ζ A := fun A B h => Finset.sum_le_sum fun w _ => by
    split_ifs with h1 h2 h2; exacts [le_rfl, nn w, absurd (h h2) h1, le_rfl]
  have up : ∀ B, al l Z B ⬝ᵥ z ≤ off x p ζ B := fun B => by
    rw [val]; refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · rw [al_mem' tab h, mul_zero]
    · exact mul_le_mul_of_nonneg_left (al_le P B w) (h0 w)
  have lo : ∀ B, Clo Z B → c * off x p ζ B ≤ al l Z B ⬝ᵥ z := fun B hB => by
    rw [val]; unfold off; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · rw [al_mem' tab h, mul_zero, mul_zero]
    · have := mul_le_mul_of_nonneg_left (D.cl B hB w h) (h0 w); linarith
  have c1 : ∀ q : W, Clo Z {.inr q} := fun q => by rw [tab_eq tab]; exact clo_one P _
  have vq : ∀ q, NN l Z c (.inl q) ⬝ᵥ z = al l Z {.inr q} ⬝ᵥ z - c / 8 * off x p ζ ∅ := fun q => by rw [← T]; simp only [NN, sub_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
  have ve : ∀ e : EE Z, NN l Z c (.inr (.inl e)) ⬝ᵥ z = al l Z e.1 ⬝ᵥ z - c ^ 2 / 64 * (al l Z (mk0 e.1) ⬝ᵥ z) := fun e => by simp only [NN, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have cc := D.c0
  have T0 := off0 ∅
  refine ⟨nn, T, mono, fun A B C h => ?_, fun B w h => ?_, fun B v => ?_, fun q h => ?_, fun q h => ?_, fun e h => ?_, fun e h => ?_, fun q h => ?_, fun e h => ?_⟩
  · unfold off; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have n := nn w
    by_cases h1 : w ∈ A <;> by_cases h2 : w ∈ B
    · rw [ite_eq_left (h ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, add_zero]
    · rw [ite_eq_left h1, ite_eq_right h2, zero_add]; split_ifs; exacts [n, le_rfl]
    · rw [ite_eq_right h1, ite_eq_left h2, add_zero]; split_ifs; exacts [n, le_rfl]
    · rw [ite_eq_right h1, ite_eq_right h2]; split_ifs <;> linarith
  · have := Finset.single_le_sum (f := fun w => if w ∈ B then 0 else ζ w * (p ⬝ᵥ x w)) (fun w _ => by split_ifs; exacts [le_rfl, nn w]) (Finset.mem_univ w)
    simp only [ite_eq_right h] at this; exact this
  · have e : off x p ζ (insert v B) + ζ v * (p ⬝ᵥ x v) = ∑ w, ((if w ∈ insert v B then 0 else ζ w * (p ⬝ᵥ x w)) + if w = v then ζ v * (p ⬝ᵥ x v) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v]; simp [off]
    rw [add_comm, e]
    refine Finset.sum_le_sum fun w _ => ?_
    have := nn w
    by_cases wv : w = v
    · subst wv; rw [ite_eq_left (Set.mem_insert _ _), ite_eq_left rfl, zero_add]; split_ifs; exacts [this, le_rfl]
    · rw [ite_eq_right wv, add_zero]
      by_cases wB : w ∈ B
      · rw [ite_eq_left wB, ite_eq_left (Set.mem_insert_of_mem _ wB)]
      · rw [ite_eq_right wB, ite_eq_right (by rintro (h | h); exacts [wv h, wB h])]
  · rw [vq] at h; have h1 := lo _ (c1 q)
    have h2 : c * off x p ζ {.inr q} ≤ c * (off x p ζ ∅ / 8) := by linarith
    exact le_of_mul_le_mul_left h2 cc
  · rw [vq] at h; have := up {.inr q}; linarith
  · rw [ve] at h
    have h1 := lo _ (show Clo Z e.1 by obtain ⟨_, _, _, _, h⟩ := e.2; exact h); have h2 := up (mk0 e.1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c ^ 2 / 64)
    have h4 : c * off x p ζ e.1 ≤ c * (c / 64 * off x p ζ (mk0 e.1)) := by linarith
    exact le_of_mul_le_mul_left h4 cc
  · rw [ve] at h
    have h1 := up e.1; have h2 := lo _ (clo_mk P tab e)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c ^ 2 / 64)
    linarith
  · rw [vq]; have := lo _ (c1 q); have := mul_lt_mul_of_pos_left h cc; linarith
  · rw [ve]
    have h1 := lo _ (show Clo Z e.1 by obtain ⟨_, _, _, _, h⟩ := e.2; exact h); have h2 := (up (mk0 e.1)).trans (mono ∅ _ (Set.empty_subset _))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c ^ 2 / 64)
    have h4 := mul_lt_mul_of_pos_left h cc
    linarith

end

end PT4.Jc
