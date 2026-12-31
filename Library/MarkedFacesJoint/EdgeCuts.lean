/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesJoint.Truncation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The truncation that cuts only edges with two unmarked ends.
New: if the closed set of an extreme ray z is an edge {q, m}, m marked, then the weight of m is at least cT/8 because N_q(z) >= 0, and m is not on any cut edge e, so N_e(z) > 0. If also no N_q' is 0 at z, two dimensions are free. So N_q(z) = 0, and z is the point of the edge. The unmarked vertices of a facet are connected (`avoid`), so each unmarked vertex q of a facet has an unmarked neighbour in it; so each form is 0 at a simple point.

Notes on the statements. No cited theorem.

=== STATEMENTS
* trE_pol : The truncation that cuts only edges with two unmarked ends.
* trE_ext : AN EXTREME RAY of the truncated cone is a marked sum or a new vertex
* mkS : Each unmarked vertex of a facet has a simple point in this facet
* unm : Each facet has an unmarked vertex
-/

/-! # Marked faces joint: edge cuts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Fa

variable {M W Φ : Type}

/-- the edges with two unmarked ends -/
def E2 (Z : Φ → M ⊕ W → Prop) : Type := {e : Set (M ⊕ W) // ∃ q q' : W, q' ≠ q ∧ e = {.inr q, .inr q'} ∧ Clo Z e}

def E2.i {Z : Φ → M ⊕ W → Prop} (e : E2 Z) : EE Z := ⟨e.1, by obtain ⟨q, q', h1, h2, h3⟩ := e.2; exact ⟨q, .inr q', fun k => h1 (Sum.inr_injective k), h2, h3⟩⟩

theorem E2.no {Z : Φ → M ⊕ W → Prop} (e : E2 Z) (m : M) : (.inl m : M ⊕ W) ∉ e.1 := by
  obtain ⟨q, q', -, h, -⟩ := e.2; rw [h]; rintro (k | k) <;> cases k

theorem E2.at {Z : Φ → M ⊕ W → Prop} (e : E2 Z) {q : W} (h : .inr q ∈ e.1) : ∃ q' : W, q' ≠ q ∧ e.1 = {.inr q, .inr q'} := by
  obtain ⟨v, h1, h2⟩ := EE.at e.i h
  rcases v with m | q'
  · exact absurd (show (.inl m : M ⊕ W) ∈ e.1 from (h2 ▸ .inr rfl : (.inl m : M ⊕ W) ∈ e.i.1)) (e.no m)
  · exact ⟨q', fun k => h1 (by rw [k]), h2⟩

/-- the simple points -/
def G3 (Z : Φ → M ⊕ W → Prop) : Type := {g : G2 Z // ∃ q' : W, g.v = .inr q'}

def G3.e {Z : Φ → M ⊕ W → Prop} (g : G3 Z) : E2 Z := ⟨{.inr g.1.q, g.1.v}, by
  obtain ⟨q', h⟩ := g.2; exact ⟨g.1.q, q', fun k => g.1.vq (by rw [h, k]), by rw [h], g.1.c2⟩⟩

/-- the edges with one marked end -/
def E1 (Z : Φ → M ⊕ W → Prop) : Type := {p : W × M // Clo Z {.inr p.1, .inl p.2}}

/-- the forms -/
noncomputable def N3 [Fintype Φ] (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) : W ⊕ (E2 Z ⊕ Φ) → EV 5
  | .inl q => NN l Z c (.inl q)
  | .inr (.inl e) => NN l Z c (.inr (.inl e.i))
  | .inr (.inr F) => l F

section

variable [Fintype M] [Fintype W] [Fintype Φ] {x : M ⊕ W → EV 5} {l : Φ → EV 5} {Z : Φ → M ⊕ W → Prop}

/-- the point of an edge with one marked end -/
noncomputable def u1 (x : M ⊕ W → EV 5) (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) (p : E1 Z) : EV 5 :=
  (NN l Z c (.inl p.1.1) ⬝ᵥ x (.inl p.1.2)) • x (.inr p.1.1) + (-(NN l Z c (.inl p.1.1) ⬝ᵥ x (.inr p.1.1))) • x (.inl p.1.2)

/-- the vertices -/
noncomputable def x3 (x : M ⊕ W → EV 5) (l : Φ → EV 5) (Z : Φ → M ⊕ W → Prop) (c : ℝ) : M ⊕ (E1 Z ⊕ G3 Z) → EV 5 := Sum.elim (fun m => x (.inl m)) (Sum.elim (u1 x l Z c) fun g => uF x l Z c g.1)

/-- the table -/
def Z3 (Z : Φ → M ⊕ W → Prop) : W ⊕ (E2 Z ⊕ Φ) → M ⊕ (E1 Z ⊕ G3 Z) → Prop
  | .inl _, .inl _ => False
  | .inl q, .inr (.inl p) => p.1.1 = q
  | .inl q, .inr (.inr g) => g.1.q = q
  | .inr (.inl _), .inl _ => False
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl e), .inr (.inr g) => e = g.e
  | .inr (.inr F), .inl m => Z F (.inl m)
  | .inr (.inr F), .inr (.inl p) => Z F (.inr p.1.1) ∧ Z F (.inl p.1.2)
  | .inr (.inr F), .inr (.inr g) => ∀ w ∈ g.1.R, Z F w

instance : Finite (E2 Z) := Subtype.finite

instance : Finite (G3 Z) := Subtype.finite

instance : Finite (E1 Z) := Subtype.finite

noncomputable instance : Fintype (E2 Z) := Fintype.ofFinite _

noncomputable instance : Fintype (G3 Z) := Fintype.ofFinite _

noncomputable instance : Fintype (E1 Z) := Fintype.ofFinite _

theorem u1_pos (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (p : E1 Z) : ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ u1 x l Z c p = r • x (.inr p.1.1) + s • x (.inl p.1.2) ∧ NN l Z c (.inl p.1.1) ⬝ᵥ u1 x l Z c p = 0 := by
  have pp := p_pos P tab
  have cc := D.c0
  have vq : ∀ w, NN l Z c (.inl p.1.1) ⬝ᵥ x w = al l Z {.inr p.1.1} ⬝ᵥ x w - c / 8 * (al l Z ∅ ⬝ᵥ x w) := fun w => by simp only [NN, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  refine ⟨_, _, ?_, ?_, rfl, ?_⟩
  · rw [vq]
    have := D.cl _ (clo_one' P tab (.inr p.1.1)) (.inl p.1.2) (by rintro h; cases h)
    have := mul_pos cc (pp (.inl p.1.2)); linarith
  · rw [vq, al_mem' tab (show (.inr p.1.1 : M ⊕ W) ∈ ({.inr p.1.1} : Set (M ⊕ W)) from rfl)]
    have := mul_pos cc (pp (.inr p.1.1)); linarith
  · unfold u1; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

set_option maxHeartbeats 800000 in
theorem trE_tab (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (f : W ⊕ (E2 Z ⊕ Φ)) (i : M ⊕ (E1 Z ⊕ G3 Z)) : 0 ≤ N3 l Z c f ⬝ᵥ x3 x l Z c i ∧ (N3 l Z c f ⬝ᵥ x3 x l Z c i = 0 ↔ Z3 Z f i) := by
  classical
  have T := trF_tab P tab D
  have pp := p_pos P tab
  have cc := D.c0
  have cc1 := D.c1
  rcases i with m | p | g
  · rcases f with q | e | F
    · exact T (.inl q) (.inl m)
    · have := T (.inr (.inl e.i)) (.inl m)
      exact ⟨this.1, this.2.trans (iff_of_false (e.no m) fun h => h)⟩
    · exact T (.inr (.inr F)) (.inl m)
  · obtain ⟨r, s, r0, s0, eu, uq⟩ := u1_pos P tab D p
    have fin : ∀ {r : ℝ} {p : Prop}, (0 < r ∧ ¬ p) ∨ (r = 0 ∧ p) → 0 ≤ r ∧ (r = 0 ↔ p) := fun h => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a.le, iff_of_false a.ne' b⟩
      · exact ⟨a.ge, iff_of_true a b⟩
    let ζ : M ⊕ W → ℝ := fun w => (if w = .inr p.1.1 then r else 0) + (if w = .inl p.1.2 then s else 0)
    have ζ0 : ∀ w, 0 ≤ ζ w := fun w => by
      refine add_nonneg ?_ ?_
      · split_ifs; exacts [r0.le, le_rfl]
      · split_ifs; exacts [s0.le, le_rfl]
    have hz : u1 x l Z c p = ∑ w, ζ w • x w := by
      rw [eu]; simp only [ζ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have X := wts P tab D ζ0 hz
    have ζq : ζ (.inr p.1.1) = r := by simp [ζ]
    have Tp : 0 < off x (al l Z ∅) ζ ∅ := lt_of_lt_of_le (mul_pos (by rw [ζq]; exact r0) (pp (.inr p.1.1))) (X.one ∅ (.inr p.1.1) (by simp))
    have oq := X.q0 _ uq
    have oq' := X.q1 _ uq.ge
    have Pq := X.rest ∅ (.inr p.1.1)
    rw [insert_empty_eq] at Pq
    have Pm := X.rest {.inr p.1.1} (.inl p.1.2)
    have o0 : off x (al l Z ∅) ζ (insert (.inl p.1.2) {.inr p.1.1}) = 0 := Finset.sum_eq_zero fun w _ => by
      split_ifs with k
      · rfl
      · have : ζ w = 0 := by
          have k1 : ¬ w = .inr p.1.1 := fun h => k (.inr h)
          have k2 : ¬ w = .inl p.1.2 := fun h => k (.inl h)
          simp only [ζ, k1, k2, ite_false, add_zero]
        rw [this, zero_mul]
    set T0 := off x (al l Z ∅) ζ ∅
    have cT : 0 < c * T0 := mul_pos cc Tp
    rcases f with q | e | F
    · by_cases h : p.1.1 = q
      · subst h; exact fin (.inr ⟨uq, rfl⟩)
      · refine fin (.inl ⟨X.qp q ?_, h⟩)
        have := X.one {.inr q} (.inr p.1.1) (by rintro k; exact h (Sum.inr_injective k)); linarith
    · refine fin (.inl ⟨X.ep e.i ?_, fun h => h⟩)
      have := X.one e.i.1 (.inl p.1.2) (e.no _); linarith
    · have v0 : l F ⬝ᵥ u1 x l Z c p = r * (l F ⬝ᵥ x (.inr p.1.1)) + s * (l F ⬝ᵥ x (.inl p.1.2)) := by rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have a1 := mul_nonneg r0.le (P.nn F (.inr p.1.1)); have a2 := mul_nonneg s0.le (P.nn F (.inl p.1.2))
      show 0 ≤ l F ⬝ᵥ u1 x l Z c p ∧ (l F ⬝ᵥ u1 x l Z c p = 0 ↔ Z F (.inr p.1.1) ∧ Z F (.inl p.1.2))
      rw [v0]
      refine ⟨by linarith, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
      · exact (tab _ _).1 ((mul_eq_zero.1 (by linarith : r * _ = 0)).resolve_left r0.ne')
      · exact (tab _ _).1 ((mul_eq_zero.1 (by linarith : s * _ = 0)).resolve_left s0.ne')
      · rw [(tab _ _).2 h.1, (tab _ _).2 h.2]; ring
  · rcases f with q | e | F
    · exact T (.inl q) (.inr g.1)
    · have := T (.inr (.inl e.i)) (.inr g.1)
      refine ⟨this.1, this.2.trans ⟨fun h => ?_, fun h => ?_⟩⟩
      · have h : e.i = g.1.e := h
        exact Subtype.ext (congrArg (fun e : EE Z => e.1) h)
      · have h : e = g.e := h
        subst h; rfl
    · exact T (.inr (.inr F)) (.inr g.1)

theorem trE_pos (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (i : M ⊕ (E1 Z ⊕ G3 Z)) : 0 < al l Z ∅ ⬝ᵥ x3 x l Z c i := by
  have pp := p_pos P tab
  rcases i with m | p | g
  · exact pp _
  · obtain ⟨r, s, r0, s0, eu, -⟩ := u1_pos P tab D p
    show 0 < _ ⬝ᵥ u1 x l Z c p
    rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_pos (mul_pos r0 (pp _)) (mul_pos s0 (pp _))
  · exact trF_pos P tab D (.inr g.1)

theorem li2' (P : Pol x l) {a b : M ⊕ W} (h : a ≠ b) : LinearIndependent ℝ ![x a, x b] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e1 := congrArg (al l (fun F v => l F ⬝ᵥ x v = 0) {a} ⬝ᵥ ·) e
  have e2 := congrArg (al l (fun F v => l F ⬝ᵥ x v = 0) {b} ⬝ᵥ ·) e
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, al_mem P (show a ∈ ({a} : Set (M ⊕ W)) from rfl), al_mem P (show b ∈ ({b} : Set (M ⊕ W)) from rfl), mul_zero, zero_add, add_zero] at e1 e2
  exact ⟨(mul_eq_zero.1 e2).resolve_right (al_pos P (clo_one P b) h).ne', (mul_eq_zero.1 e1).resolve_right (al_pos P (clo_one P a) h.symm).ne'⟩

set_option maxHeartbeats 1600000 in
/-- AN EXTREME RAY of the truncated cone is a marked sum or a new vertex -/
theorem trE_ext (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) {z : EV 5} (hz : ∀ f, 0 ≤ N3 l Z c f ⬝ᵥ z) (ext : ∀ d, (∀ f, N3 l Z c f ⬝ᵥ z = 0 → N3 l Z c f ⬝ᵥ d = 0) → ∃ r : ℝ, d = r • z) :
    ∃ a : M ⊕ (E1 Z ⊕ G3 Z) → ℝ, (∀ i, 0 ≤ a i) ∧ z = ∑ i, a i • x3 x l Z c i := by
  classical
  obtain ⟨ζ, ζ0, eζ⟩ := P.comp z fun F => hz (.inr (.inr F))
  have X := wts P tab D ζ0 eζ
  have pp := p_pos P tab
  have cc := D.c0
  have cc1 := D.c1
  by_cases mW : ∀ q, ζ (.inr q) = 0
  · refine ⟨Sum.elim (fun m => ζ (.inl m)) fun _ => 0, ?_, ?_⟩
    · rintro (m | g); exacts [ζ0 _, le_rfl]
    · rw [eζ, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [mW, x3]
  push Not at mW
  obtain ⟨q, hq⟩ := mW
  have Pp : ∀ w, ζ w ≠ 0 → 0 < ζ w * (al l Z ∅ ⬝ᵥ x w) := fun w h => mul_pos (lt_of_le_of_ne (ζ0 w) h.symm) (pp w)
  have Pq := Pp _ hq
  have Tp : 0 < off x (al l Z ∅) ζ ∅ := lt_of_lt_of_le Pq (X.one ∅ _ (by simp))
  set T := off x (al l Z ∅) ζ ∅ with hT
  have cT : 0 < c * T := mul_pos cc Tp
  have cT' : c * T ≤ T := by nlinarith
  have e0T : ∀ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z = 0 → off x (al l Z ∅) ζ e.1 ≤ c / 64 * T := fun e h => (X.e0 e.i h).trans (mul_le_mul_of_nonneg_left (X.mono _ _ (Set.empty_subset _)) (by positivity))
  -- at most one q and at most one e
  have U1 : ∀ q1 q2, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q2) ⬝ᵥ z = 0 → q1 = q2 := fun q1 q2 h1 h2 => by
    by_contra ne
    have := X.sub {.inr q1} {.inr q2} ∅ (by rintro w ⟨a, b⟩; exact ne (Sum.inr_injective ((show w = .inr q1 from a).symm.trans b)))
    have := X.q0 q1 h1; have := X.q0 q2 h2; linarith
  have U2 : ∀ e1 e2 : E2 Z, NN l Z c (.inr (.inl e1.i)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e2.i)) ⬝ᵥ z = 0 → e1 = e2 := fun e1 e2 h1 h2 => by
    by_contra ne
    have a1 := X.sub e1.1 e2.1 _ subset_rfl
    by_cases k : ∃ q1, (.inr q1 : M ⊕ W) ∈ e1.1 ∩ e2.1
    · obtain ⟨q1, k1, k2⟩ := k
      obtain ⟨v1, -, g1⟩ := EE.at e1.i k1
      obtain ⟨v2, -, g2⟩ := EE.at e2.i k2
      have a2 := X.mono (e1.1 ∩ e2.1) {.inr q1} (by
        have g1 : e1.1 = _ := g1
        have g2 : e2.1 = _ := g2
        rintro w ⟨b1, b2⟩
        by_contra wq
        rw [g1] at b1; rw [g2] at b2
        have b1 := b1.resolve_left wq; have b2 := b2.resolve_left wq
        have : v1 = v2 := (show w = v1 from b1).symm.trans b2
        exact ne (Subtype.ext (by rw [g1, g2, this])))
      have := X.q1 q1 (hz (.inl q1)); have := e0T e1 h1; have := e0T e2 h2; linarith
    · push Not at k
      have sb : ∀ e : E2 Z, e1.1 ∩ e2.1 ⊆ e.1 → e1.1 ∩ e2.1 ⊆ mk0 e.1 := fun e he w hw => ⟨he hw, by
        rcases w with m | w
        · exact ⟨m, rfl⟩
        · exact absurd hw (k w)⟩
      have b1 : off x (al l Z ∅) ζ e1.1 ≤ c / 64 * off x (al l Z ∅) ζ (mk0 e1.1) := X.e0 e1.i h1
      have b2 : off x (al l Z ∅) ζ e2.1 ≤ c / 64 * off x (al l Z ∅) ζ (mk0 e2.1) := X.e0 e2.i h2
      have c1 := mul_le_mul_of_nonneg_left (X.mono _ _ (sb e1 Set.inter_subset_left)) (by positivity : 0 ≤ c / 64)
      have c2 := mul_le_mul_of_nonneg_left (X.mono _ _ (sb e2 Set.inter_subset_right)) (by positivity : 0 ≤ c / 64)
      have pos : 0 < off x (al l Z ∅) ζ (e1.1 ∩ e2.1) := lt_of_lt_of_le Pq (X.one _ _ (k q))
      have : c * off x (al l Z ∅) ζ (e1.1 ∩ e2.1) ≤ off x (al l Z ∅) ζ (e1.1 ∩ e2.1) := by nlinarith
      linarith
  obtain ⟨a1, ha1⟩ : ∃ a : EV 5, ∀ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q1) = a := by
    by_cases h : ∃ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0
    · obtain ⟨q1, h⟩ := h; exact ⟨_, fun q2 h2 => by rw [U1 q2 q1 h2 h]⟩
    · exact ⟨0, fun q1 h1 => absurd ⟨q1, h1⟩ h⟩
  obtain ⟨a2, ha2⟩ : ∃ a : EV 5, ∀ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e.i)) = a := by
    by_cases h : ∃ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z = 0
    · obtain ⟨e, h⟩ := h; exact ⟨_, fun e' h2 => by rw [U2 e' e h2 h]⟩
    · exact ⟨0, fun e h1 => absurd ⟨e, h1⟩ h⟩
  have ext' : ∀ d, (∀ F, l F ⬝ᵥ z = 0 → l F ⬝ᵥ d = 0) → (∀ q1, NN l Z c (.inl q1) ⬝ᵥ z = 0 → NN l Z c (.inl q1) ⬝ᵥ d = 0) → (∀ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z = 0 → NN l Z c (.inr (.inl e.i)) ⬝ᵥ d = 0) → ∃ r : ℝ, d = r • z := fun d h1 h2 h3 => ext d (by
    rintro (q1 | e | F); exacts [h2 q1, h3 e, h1 F])
  -- four independent vectors on the facets of z are too many
  have no4 : ∀ v : Fin 4 → EV 5, LinearIndependent ℝ v → (∀ F, l F ⬝ᵥ z = 0 → ∀ i, l F ⬝ᵥ v i = 0) → False := fun v li hv => nok (k := 2) (by norm_num) li ![a1, a2] (z := z) fun d hd h => by
    exact ext' d (fun F hF => spn0 (hv F hF) hd) (fun q1 h1 => by rw [ha1 q1 h1]; exact h 0) fun e h1 => by rw [ha2 e h1]; exact h 1
  -- the closed set of z
  let s : Set (M ⊕ W) := {v | ∀ F, l F ⬝ᵥ z = 0 → Z F v}
  have supp : ∀ w, ζ w ≠ 0 → w ∈ s := fun w hw F hF => by
    rw [eζ, dotProduct_sum] at hF
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (ζ0 v) (P.nn F v))).1 hF w (Finset.mem_univ w)
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (tab F w).1 ((mul_eq_zero.1 this).resolve_left hw)
  have cls : Clo Z s := fun v hv F hF => hv F fun w hw => hw F hF
  have qs := supp _ hq
  have off0 : ∀ B : Set (M ⊕ W), s ⊆ B → off x (al l Z ∅) ζ B = 0 := fun B h => Finset.sum_eq_zero fun w _ => by
    split_ifs with k
    · rfl
    · rw [show ζ w = 0 by by_contra n; exact k (h (supp w n)), zero_mul]
  by_cases hF : ∃ F, l F ⬝ᵥ z = 0
  swap
  · push Not at hF
    exact (no4 _ ((Pi.basisFun ℝ (Fin 5)).linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 4)) fun F h => absurd h (hF F)).elim
  obtain ⟨F0, hF0⟩ := hF
  by_cases h1 : ∃ v ∈ s, v ≠ .inr q
  swap
  · push Not at h1
    have := X.q1 q (hz (.inl q))
    rw [off0 {.inr q} (fun w hw => h1 w hw)] at this; linarith
  obtain ⟨v, vs, vq⟩ := h1
  by_cases h2 : ∃ b ∈ s, b ≠ .inr q ∧ b ≠ v
  swap
  · push Not at h2
    have es : s = {.inr q, v} := by
      ext w; constructor
      · intro hw; by_cases k : w = .inr q
        · exact .inl k
        · exact .inr (h2 w hw k)
      · rintro (rfl | rfl); exacts [qs, vs]
    rcases v with m | q2
    · -- an edge with one marked end
      have b2 := X.q1 q (hz (.inl q))
      have b5 := X.rest {.inr q} (.inl m)
      rw [off0 (insert (.inl m) {.inr q}) (by rw [es, Set.pair_comm]), add_zero] at b5
      have he0 : ∀ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z ≠ 0 := fun e h => by
        have := e0T e h; have := X.one e.1 (.inl m) (e.no m); linarith
      have li := li2' (l := l) P vq.symm
      have li0 : ∀ F, l F ⬝ᵥ z = 0 → ∀ i, l F ⬝ᵥ ![x (.inr q), x (.inl m)] i = 0 := fun F hF i => by
        fin_cases i; exacts [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF)]
      obtain ⟨q', hq'⟩ : ∃ q', NN l Z c (.inl q') ⬝ᵥ z = 0 := by
        by_contra k; push Not at k
        exact nok (k := 0) (by norm_num) li ![] (z := z) fun d hd h => ext' d (fun F hF => spn0 (li0 F hF) hd) (fun q1 h1 => absurd h1 (k q1)) fun e h1 => absurd h1 (he0 e)
      have b1 := X.q0 q' hq'
      have b4 := X.rest ∅ (.inr q')
      rw [insert_empty_eq] at b4
      have q's : (.inr q' : M ⊕ W) ∈ s := supp _ fun k => by rw [k, zero_mul] at b4; linarith
      have qq : q' = q := by
        rw [es] at q's; rcases q's with h | h
        · exact Sum.inr_injective h
        · cases h
      subst qq
      let p : E1 Z := ⟨(q', m), by show Clo Z {.inr q', .inl m}; rw [← es]; exact cls⟩
      obtain ⟨r, r', -, -, eu, uq⟩ := u1_pos P tab D p
      obtain ⟨ρ, hρ⟩ := ext' (u1 x l Z c p) (fun F hF => by
        rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        show r * (l F ⬝ᵥ x (.inr q')) + r' * (l F ⬝ᵥ x (.inl m)) = 0
        rw [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF)]; ring) (fun q1 h1 => by rw [U1 q1 q' h1 hq']; exact uq) fun e h1 => absurd h1 (he0 e)
      have pu := trE_pos P tab D (.inr (.inl p))
      rw [show x3 x l Z c (.inr (.inl p)) = u1 x l Z c p from rfl, hρ, dotProduct_smul, smul_eq_mul, X.T] at pu
      have ρ0 : 0 < ρ := pos_of_mul_pos_left pu Tp.le
      refine ⟨Pi.single (.inr (.inl p)) ρ⁻¹, fun i => ?_, ?_⟩
      · rw [Pi.single_apply]; split_ifs; exacts [(inv_pos.2 ρ0).le, le_rfl]
      · rw [Finset.sum_eq_single (.inr (.inl p)) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
        show z = ρ⁻¹ • u1 x l Z c p
        rw [hρ, smul_smul, inv_mul_cancel₀ ρ0.ne', one_smul]
    let e : E2 Z := ⟨s, q, q2, fun k => vq (by rw [k]), es, cls⟩
    have a1 := X.e1 e.i (hz (.inr (.inl e)))
    have a2 : ζ (.inr q) * (al l Z ∅ ⬝ᵥ x (.inr q)) ≤ off x (al l Z ∅) ζ (mk0 e.i.1) := X.one _ _ (by rintro ⟨-, m, h⟩; cases h)
    rw [show off x (al l Z ∅) ζ e.i.1 = 0 from off0 s subset_rfl] at a1
    have := mul_pos (by positivity : 0 < c ^ 3 / 64) (lt_of_lt_of_le Pq a2)
    linarith
  obtain ⟨b, bs, bq, bv⟩ := h2
  by_cases h3 : ∃ u ∈ s, x u ∉ Submodule.span ℝ (Set.range ![x (.inr q), x v, x b])
  · obtain ⟨u, us, un⟩ := h3
    refine (no4 ![x (.inr q), x v, x b, x u] ?_ fun F hF i => ?_).elim
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_four] at hg
      have hg : g 0 • x (.inr q) + g 1 • x v + g 2 • x b + g 3 • x u = 0 := hg
      have g3 : g 3 = 0 := by
        by_contra k
        apply un
        have : x u = (-(g 3)⁻¹ * g 0) • x (.inr q) + (-(g 3)⁻¹ * g 1) • x v + (-(g 3)⁻¹ * g 2) • x b := by
          have e := congrArg ((g 3)⁻¹ • ·) hg
          simp only [smul_add, smul_smul, inv_mul_cancel₀ k, one_smul, smul_zero] at e
          rw [neg_mul, neg_mul, neg_mul, neg_smul, neg_smul, neg_smul, eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← e]; abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
      rw [g3, zero_smul, add_zero] at hg
      obtain ⟨r1, r2, r3⟩ := ind3 P vq.symm bq.symm bv.symm hg
      intro i; fin_cases i; exacts [r1, r2, r3, g3]
    · fin_cases i; exacts [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF), (tab _ _).2 (bs F hF), (tab _ _).2 (us F hF)]
  push Not at h3
  have tw := ridgeR P vq.symm bq.symm bv.symm qs vs bs (R := s) (by rw [tab_eq tab] at cls; exact cls) h3
  simp only [tab] at tw
  have li := li3 (l := l) P vq.symm bq.symm bv.symm
  have li0 : ∀ F, l F ⬝ᵥ z = 0 → ∀ i, l F ⬝ᵥ ![x (.inr q), x v, x b] i = 0 := fun F hF i => by
    fin_cases i; exacts [(tab _ _).2 (qs F hF), (tab _ _).2 (vs F hF), (tab _ _).2 (bs F hF)]
  obtain ⟨q', hq'⟩ : ∃ q', NN l Z c (.inl q') ⬝ᵥ z = 0 := by
    by_contra k; push Not at k
    exact nok (k := 1) (by norm_num) li ![a2] (z := z) fun d hd h => ext' d (fun F hF => spn0 (li0 F hF) hd) (fun q1 h1 => absurd h1 (k q1)) fun e h1 => by rw [ha2 e h1]; exact h 0
  obtain ⟨e, he⟩ : ∃ e : E2 Z, NN l Z c (.inr (.inl e.i)) ⬝ᵥ z = 0 := by
    by_contra k; push Not at k
    exact nok (k := 1) (by norm_num) li ![a1] (z := z) fun d hd h => ext' d (fun F hF => spn0 (li0 F hF) hd) (fun q1 h1 => by rw [ha1 q1 h1]; exact h 0) fun e h1 => absurd h1 (k e)
  have b1 := X.q0 q' hq'
  have b2 := X.q1 q' (hz (.inl q'))
  have b3 := e0T e he
  have b4 := X.rest ∅ (.inr q')
  rw [insert_empty_eq] at b4
  have q's : (.inr q' : M ⊕ W) ∈ s := supp _ fun k => by rw [k, zero_mul] at b4; linarith
  have q'e : (.inr q' : M ⊕ W) ∈ e.1 := by by_contra k; have := X.one e.1 _ k; linarith
  obtain ⟨q3, q3n, ee⟩ := e.at q'e
  obtain ⟨v', hv'⟩ : ∃ v' : M ⊕ W, v' = .inr q3 := ⟨_, rfl⟩
  rw [← hv'] at ee
  have vq' : v' ≠ .inr q' := fun k => q3n (Sum.inr_injective (hv'.symm.trans k))
  have b5 := X.rest {.inr q'} v'
  rw [Set.pair_comm, ← ee] at b5
  have v's : v' ∈ s := supp _ fun k => by rw [k, zero_mul] at b5; linarith
  let g : G2 Z := ⟨q', v', s, vq', q's, v's, by rw [← ee]; obtain ⟨_, _, _, _, h⟩ := e.2; exact h, cls, tw⟩
  have mb := (g.b_spec P tab).1
  let g3 : G3 Z := ⟨g, q3, hv'⟩
  have ge : e.i = g.e := Subtype.ext ee
  obtain ⟨r, r', t, -, -, -, eu, uq, ue, -⟩ := uF_pos P tab D g
  obtain ⟨ρ, hρ⟩ := ext' (uF x l Z c g) (fun F hF => by
    have a1 := (tab _ _).2 (q's F hF); have a2 := (tab _ _).2 (v's F hF); have a3 := (tab _ _).2 (mb F hF)
    rw [eu]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    show r * (l F ⬝ᵥ x (.inr q')) + r' * (l F ⬝ᵥ x v') + t * (l F ⬝ᵥ x g.b) = 0
    rw [a1, a2, a3]; ring) (fun q1 h1 => by rw [U1 q1 q' h1 hq']; exact uq) fun e' h1 => by rw [U2 e' e h1 he, ge]; exact ue
  have pu := trE_pos P tab D (.inr (.inr g3))
  rw [show x3 x l Z c (.inr (.inr g3)) = uF x l Z c g from rfl, hρ, dotProduct_smul, smul_eq_mul, X.T] at pu
  have ρ0 : 0 < ρ := pos_of_mul_pos_left pu Tp.le
  refine ⟨Pi.single (.inr (.inr g3)) ρ⁻¹, fun i => ?_, ?_⟩
  · rw [Pi.single_apply]; split_ifs; exacts [(inv_pos.2 ρ0).le, le_rfl]
  · rw [Finset.sum_eq_single (.inr (.inr g3)) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    show z = ρ⁻¹ • uF x l Z c g
    rw [hρ, smul_smul, inv_mul_cancel₀ ρ0.ne', one_smul]

/-- the vertices are the list -/
theorem trE_comp (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) {c : ℝ} (D : Dep x l Z c) (y : EV 5) (hy : ∀ f, 0 ≤ N3 l Z c f ⬝ᵥ y) : ∃ a : M ⊕ (E1 Z ⊕ G3 Z) → ℝ, (∀ i, 0 ≤ a i) ∧ y = ∑ i, a i • x3 x l Z c i := by
  have dvd : ∀ d : EV 5, dv (vd d) = d := fun d => by ext a; show d ⬝ᵥ Pi.single a 1 = d a; simp
  have nd : ∀ (φ : Dual ℝ (EV 5)) f, N3 l Z c f ⬝ᵥ dv φ = φ (N3 l Z c f) := fun φ f => by rw [dotProduct_comm, dv_dot]
  have K := PT4.Pb.cone_add (N3 l Z c) (fun D hD => by
      have : dv D = 0 := al0 P tab fun F => by rw [dotProduct_comm, dv_dot]; exact hD (.inr (.inr F))
      ext a; have := congrFun this a; simpa [dv] using this)
    (fun φ => ∃ a : M ⊕ (E1 Z ⊕ G3 Z) → ℝ, (∀ i, 0 ≤ a i) ∧ dv φ = ∑ i, a i • x3 x l Z c i)
    ⟨0, fun _ => le_rfl, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]; rfl⟩
    (fun φ ψ ⟨a, a0, ha⟩ ⟨b, b0, hb⟩ => ⟨a + b, fun i => add_nonneg (a0 i) (b0 i), by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rw [← ha, ← hb]; rfl⟩)
    (fun r φ r0 ⟨a, a0, ha⟩ => ⟨r • a, fun i => mul_nonneg r0.le (a0 i), by
      simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]; rw [← ha]; rfl⟩)
    (fun φ _ h1 h2 => trE_ext P tab D (fun f => by rw [nd]; exact h1 f) fun d hd => by
      obtain ⟨r, hr⟩ := h2 (vd d) fun f hf => by rw [vd_apply, dotProduct_comm]; exact hd f (by rw [nd]; exact hf)
      exact ⟨r, by rw [← dvd d, hr]; rfl⟩) (vd y) fun f => by rw [vd_apply, dotProduct_comm]; exact hy f
  rwa [dvd] at K

/-- a polytope has a vertex -/
theorem on_ne (P : Pol x l) : Nonempty (M ⊕ W) := by
  by_contra k; rw [not_nonempty_iff] at k
  obtain ⟨c, -, h⟩ := P.comp (Pi.single 0 1) fun f => by obtain ⟨i, -⟩ := P.nz f; exact (k.false i).elim
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  simpa using congrFun h 0

theorem trE_four (g : G3 Z) : Nat.card {f // Z3 Z f (.inr (.inr g))} = 4 := by
  have r2 := g.1.tw
  have eq : {f | Z3 Z f (.inr (.inr g))} = insert (.inl g.1.q) (insert (.inr (.inl g.e)) ((fun F => (.inr (.inr F) : W ⊕ (E2 Z ⊕ Φ))) '' {F | ∀ w ∈ g.1.R, Z F w})) := by
    ext f; rcases f with q | e | F
    · simp [Z3, eq_comm]
    · simp [Z3]
    · simp [Z3]
  show Set.ncard {f | Z3 Z f (.inr (.inr g))} = 4
  rw [eq, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (fun a b h => by simpa using h), r2]

/-- no two marked vertices are in a common facet -/
def Sep1 (Z : Φ → M ⊕ W → Prop) : Prop := ∀ F m m', Z F (.inl m) → Z F (.inl m') → m = m'

/-- each unmarked vertex of a facet has a simple point in this facet -/
theorem mkS (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (sep : Sep1 Z) {F : Φ} {q : W} (hq : Z F (.inr q)) : ∃ g : G3 Z, g.1.q = q ∧ ∀ w ∈ g.1.R, Z F w := by
  obtain ⟨m, hm, all⟩ : ∃ m : M ⊕ W, m ≠ .inr q ∧ ∀ v, l F ⬝ᵥ x v = 0 → v ≠ m → ∃ q', v = .inr q' := by
    by_cases h : ∃ m, Z F (.inl m)
    · obtain ⟨m, h⟩ := h
      refine ⟨.inl m, by simp, fun v hv n => ?_⟩
      rcases v with m' | q'
      · exact absurd (by rw [sep F m' m ((tab _ _).1 hv) h]) n
      · exact ⟨q', rfl⟩
    · push Not at h
      obtain ⟨w, -, h2, -⟩ := facet_more P F (.inr q) (.inr q)
      refine ⟨w, h2, fun v hv _ => ?_⟩
      rcases v with m' | q'
      · exact absurd ((tab _ _).1 hv) (h m')
      · exact ⟨q', rfl⟩
  obtain ⟨j, j1, j2, j3⟩ := facet_more P F (.inr q) m
  have r := avoid P (clo_facet F) m (i := .inr q) (j := j) ((tab _ _).2 hq) j1 hm.symm j3
  rcases r.cases_head with k | ⟨v, ⟨h1, h2, -, h3⟩, -⟩
  · exact absurd k.symm j2
  obtain ⟨q', rfl⟩ := all v h3.1 h3.2
  obtain ⟨w0, b1, b2, b3⟩ := facet_more P F (.inr q) (.inr q')
  obtain ⟨g, g1, g2, g3⟩ := mkT P tab (clo_facet F) h1.symm (by rw [tab_eq' tab]; exact h2) ((tab _ _).2 hq) h3.1 b1 b2 b3
  exact ⟨⟨g, q', g2⟩, g1, fun w hw => (tab _ _).1 (g3 hw)⟩

theorem mkE3 (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (e : E2 Z) {q : W} (hq : .inr q ∈ e.1) : ∃ g : G3 Z, g.1.q = q ∧ g.e = e := by
  obtain ⟨q', n, he⟩ := e.at hq
  obtain ⟨F, -⟩ := on_facet P (.inr q)
  obtain ⟨w0, -, b2, b3⟩ := facet_more P F (.inr q) (.inr q')
  obtain ⟨g, g1, g2, -⟩ := mkT P tab clo_univ (q := q) (v := .inr q') (fun k => n (Sum.inr_injective k)) (by rw [← he]; obtain ⟨_, _, _, _, h⟩ := e.2; exact h) trivial trivial (trivial : w0 ∈ Set.univ) b2 b3
  exact ⟨⟨g, q', g2⟩, g1, Subtype.ext (by rw [he, ← g1, ← g2]; rfl)⟩

/-- each facet has an unmarked vertex -/
theorem unm (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (sep : Sep1 Z) (F : Φ) : ∃ q, Z F (.inr q) := by
  by_contra k; push Not at k
  obtain ⟨v, v1, -⟩ := facet_more P F (on_ne P).some (on_ne P).some
  obtain ⟨w, w1, w2, -⟩ := facet_more P F v v
  rcases v with m | q
  · rcases w with m' | q
    · exact w2 (by rw [sep F m' m ((tab _ _).1 w1) ((tab _ _).1 v1)])
    · exact k q ((tab _ _).1 w1)
  · exact k q ((tab _ _).1 v1)

set_option maxHeartbeats 800000 in
/-- THE POLYTOPE -/
theorem trE_pol (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (sep : Sep1 Z) {c : ℝ} (D : Dep x l Z c) : Pol (x3 x l Z c) (N3 l Z c) := by
  have T := trE_tab P tab D
  have pp := trE_pos P tab D
  have card : ∀ g : G3 Z, Nat.card {f // N3 l Z c f ⬝ᵥ x3 x l Z c (.inr (.inr g)) = 0} = 4 := fun g => by
    rw [← trE_four g]; exact Nat.card_congr (Equiv.subtypeEquivRight fun f => (T f _).2)
  have PF := trF_pol P tab D
  have TF := trF_tab P tab D
  refine pol_simple (fun f i => (T f i).1) ⟨_, pp⟩ (trE_comp P tab D) (fun i y hy => ?_) (fun i j r hr => ?_) fun f => ?_
  · rcases i with m | p | g
    · exact P.kv (.inl m) y fun F hF => hy (.inr (.inr F)) hF
    · obtain ⟨r, s, r0, s0, eu, uq⟩ := u1_pos P tab D p
      have m := span_clo P (B := {.inr p.1.1, .inl p.1.2}) (by have := p.2; rwa [tab_eq' tab] at this) (z := y) fun F hF => hy (.inr (.inr F)) ((T _ (.inr (.inl p))).2.2 ⟨(tab _ _).1 (hF _ (.inl rfl)), (tab _ _).1 (hF _ (.inr rfl))⟩)
      rw [Set.image_pair] at m
      obtain ⟨r', s', e'⟩ := Submodule.mem_span_pair.1 m
      have h1 := hy (.inl p.1.1) uq
      have h1 : NN l Z c (.inl p.1.1) ⬝ᵥ y = 0 := h1
      have uq' := uq
      rw [eu] at uq'
      rw [← e'] at h1
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at uq' h1
      have B : 0 < NN l Z c (.inl p.1.1) ⬝ᵥ x (.inl p.1.2) := lt_of_le_of_ne (T (.inl p.1.1) (.inl p.1.2)).1 fun k => (T (.inl p.1.1) (.inl p.1.2)).2.1 k.symm
      have k1 : (r * s' - r' * s) * (NN l Z c (.inl p.1.1) ⬝ᵥ x (.inl p.1.2)) = 0 := by linear_combination r * h1 - r' * uq'
      have k1 := (mul_eq_zero.1 k1).resolve_right B.ne'
      refine ⟨r' / r, ?_⟩
      show y = (r' / r) • u1 x l Z c p
      rw [eu, ← e', smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ r0.ne', show r' / r * s = s' by field_simp; linarith]
    · refine PF.kv (.inr g.1) y fun f hf => ?_
      rcases f with q | e | F
      · exact hy (.inl q) hf
      · have h : e = g.1.e := (TF _ _).2.1 hf
        have := hy (.inr (.inl g.e)) ((T _ _).2.2 rfl)
        rw [h]; exact this
      · exact hy (.inr (.inr F)) hf
  · have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; have := pp j; rw [hr, dotProduct_zero] at this; exact lt_irrefl _ this
    have same : ∀ f, Z3 Z f j ↔ Z3 Z f i := fun f => by
      rw [← (T f j).2, ← (T f i).2, hr, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right r0]
    rcases i with m | p | g <;> rcases j with m' | p' | g'
    · rw [Sum.inl_injective (P.iv (.inl m) (.inl m') r hr)]
    · exact ((same (.inl p'.1.1)).1 rfl).elim
    · exact ((same (.inl g'.1.q)).1 rfl).elim
    · exact ((same (.inl p.1.1)).2 rfl).elim
    · have q1 : p'.1.1 = p.1.1 := (same (.inl p.1.1)).2 rfl
      have q2 : p'.1.2 = p.1.2 := by
        have := p.2 (.inl p'.1.2) fun F hF => ((same (.inr (.inr F))).2 ⟨hF _ (.inl rfl), hF _ (.inr rfl)⟩).2
        rcases this with h | h
        · cases h
        · exact Sum.inl_injective h
      rw [show p' = p from Subtype.ext (Prod.ext q1 q2)]
    · exact ((same (.inr (.inl g'.e))).1 rfl).elim
    · exact ((same (.inl g.1.q)).2 rfl).elim
    · exact ((same (.inr (.inl g.e))).2 rfl).elim
    · have := PF.iv (.inr g.1) (.inr g'.1) r hr
      rw [show g' = g from Subtype.ext (Sum.inr_injective this)]
  · have : ∃ g : G3 Z, Z3 Z f (.inr (.inr g)) := by
      rcases f with q | e | F
      · obtain ⟨F, hF⟩ := on_facet P (.inr q)
        obtain ⟨g, g1, -⟩ := mkS P tab sep ((tab _ _).1 hF)
        exact ⟨g, g1⟩
      · obtain ⟨q, q', -, h, -⟩ := e.2
        obtain ⟨g, -, h⟩ := mkE3 P tab e (q := q) (by rw [h]; exact .inl rfl)
        exact ⟨g, h.symm⟩
      · obtain ⟨q, hq⟩ := unm P tab sep F
        obtain ⟨g, -, h⟩ := mkS P tab sep hq
        exact ⟨g, h⟩
    obtain ⟨g, hg⟩ := this
    exact ⟨.inr (.inr g), (T f _).2.2 hg, card g⟩

end

section

variable [Fintype M] [Fintype W] [Fintype Φ] {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : Basic E H → M ⊕ W → EV 5} {l : Basic E H → Φ → EV 5} {Z : Φ → M ⊕ W → Prop} {c : Basic E H → ℝ}

theorem N3_reg (lr : ∀ f a, Reg E H fun y => l y f a) (cr : Reg E H c) (f : W ⊕ (E2 Z ⊕ Φ)) (a : Fin 5) : Reg E H fun y => N3 (l y) Z (c y) f a := by
  rcases f with q0 | e | F
  · exact NN_reg lr cr (.inl q0) a
  · exact NN_reg lr cr (.inr (.inl e.i)) a
  · exact lr F a

theorem x3_reg (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) (cr : Reg E H c) (i : M ⊕ (E1 Z ⊕ G3 Z)) (a : Fin 5) : Reg E H fun y => x3 (x y) (l y) Z (c y) i a := by
  rcases i with m | p | g
  · exact xr _ a
  · have d : ∀ f v, Reg E H fun y => NN (l y) Z (c y) f ⬝ᵥ x y v := fun f v => Reg.dot (NN_reg lr cr f) (xr v)
    exact Reg.add (Reg.mul (d _ _) (xr _ a)) (Reg.mul (Reg.neg (d _ _)) (xr _ a))
  · exact xF_reg xr lr cr (.inr g.1) a

end

end PT4.Jc
