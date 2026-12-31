/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Slabs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Bodies, cuts and frames.
Prism: a point (s, v) with 0 <= s <= h(v) is (1 - t) times the point v of the bottom plus t times that of the top, t = s/h(v). Slab: cut the prism by the form (s, v) -> lam(v) + N (h(v) - s); at the bottom it is lam + N h, positive for large N; at the top it is lam. The edges of the top of the prism are the edges of D. Part at a: take lam = (h - N p)/h(a), where p is the sum of the facet forms through a.

Notes on the statements. `Ed Z a w` is an edge read from the table. The index type of a cut does not depend on y. The text of Lemma 5.2 is the same with h = 1. No cited theorem.

=== STATEMENTS
* cut_fam : `cut_pol` for a family with one table; the new table is known.
* prism_fam : The prism over a body, with the vertices (0, v), (h(v), v).
* cut : D ~ the part lam >= 0 of D, if the signs of lam at the vertices do not depend on y and no value is 0.
* keep, keep1 : The part of D near one vertex a: its vertices are a and w + mu_w a, one for each edge a w, with mu_w > 0 in the class.
-/

/-! # Two facets joint: corner cut

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc

attribute [local instance] Classical.propDecidable

variable {S : Type} {F : Set (S → ℝ)}

/-! ## 1. The cut of a family -/
/-- the edges, read from the table -/
def Ed {W Φ : Type} (Z : Φ → W → Prop) (v w : W) : Prop := Rdg (fun v f => Z f v) v w

abbrev CVt {W Φ : Type} (Q : W → Prop) (Z : Φ → W → Prop) : Type := {v // Q v} ⊕ {e : W × W // Q e.1 ∧ ¬ Q e.2 ∧ Ed Z e.1 e.2}

abbrev CPt {W Φ : Type} (Q : W → Prop) (Z : Φ → W → Prop) : Type := {f // ∃ v, Q v ∧ Z f v} ⊕ Unit

noncomputable def cX {m : ℕ} {W Φ : Type} (x : S → W → EV m) (lam : S → EV m) (Q : W → Prop) (Z : Φ → W → Prop) : S → CVt Q Z → EV m := fun y => Sum.elim (fun v => x y v.1) fun e => eu (x y) (lam y) e.1

def cL {m : ℕ} {W Φ : Type} (l : S → Φ → EV m) (lam : S → EV m) (Q : W → Prop) (Z : Φ → W → Prop) : S → CPt Q Z → EV m := fun y => Sum.elim (fun f => l y f.1) fun _ => lam y

def cZ {W Φ : Type} (Q : W → Prop) (Z : Φ → W → Prop) : CPt Q Z → CVt Q Z → Prop
  | .inl f, .inl v => Z f.1 v.1
  | .inl f, .inr e => Z f.1 e.1.1 ∧ Z f.1 e.1.2
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

theorem CV.eu (hF : FunCls F) {m : ℕ} {W : Type} {x : S → W → EV m} (xr : ∀ w, CV F fun y => x y w) {lam : S → EV m} (lr : CV F lam) (e : W × W) : CV F fun y => eu (x y) (lam y) e :=
  CV.add hF (CV.smul hF (CV.dot hF lr (xr _)) (xr _)) (CV.smul hF (cls_neg hF (CV.dot hF lr (xr _))) (xr _))

theorem cut_fam (hF : FunCls F) {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (P : Fam F x l Z) {lam : S → EV m} (lr : CV F lam) {Q : W → Prop}
    (q1 : ∀ y v, Q v → 0 < lam y ⬝ᵥ x y v) (q2 : ∀ y v, ¬ Q v → lam y ⬝ᵥ x y v < 0) (e1 : ∃ v, Q v) (e2 : ∃ v, ¬ Q v) : Fam F (cX x lam Q Z) (cL l lam Q Z) (cZ Q Z) := by
  refine ⟨fun y => ?_, fun y f w => ?_, ?_, ?_⟩
  · have qi : ∀ v, Q v ↔ 0 < lam y ⬝ᵥ x y v := fun v => ⟨q1 y v, fun h => by by_contra q; exact lt_asymm h (q2 y v q)⟩
    have qj : ∀ v, ¬ Q v ↔ lam y ⬝ᵥ x y v < 0 := fun v => ⟨q2 y v, fun h q => lt_asymm h (q1 y v q)⟩
    have t : tb (l y) (x y) = fun v f => Z f v := by funext v f; exact propext (by unfold tb; rw [dotProduct_comm]; exact P.tab y f v)
    have ne : ∀ v, lam y ⬝ᵥ x y v ≠ 0 := fun v => by by_cases q : Q v; exacts [(q1 y v q).ne', (q2 y v q).ne]
    have C := cut_pol (P.pol y) ne (e1.imp fun v => q1 y v) (e2.imp fun v => q2 y v)
    have := pol_reix C (V' := CVt Q Z) (Φ' := CPt Q Z) (Equiv.sumCongr (Equiv.subtypeEquivRight qi) (Equiv.subtypeEquivRight fun e => by unfold Eg Ed; rw [t, qi, qj]))
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun f => by simp only [qi, P.tab]) (Equiv.refl Unit))
    convert this using 1
    · funext w; rcases w with w | w <;> rfl
    · funext w; rcases w with w | w <;> rfl
  · rcases f with f | f <;> rcases w with v | e
    · exact P.tab y _ _
    · show l y f.1 ⬝ᵥ eu (x y) (lam y) e.1 = 0 ↔ Z f.1 e.1.1 ∧ Z f.1 e.1.2
      rw [← P.tab y, ← P.tab y, eu_dot]
      have a1 := q1 y _ e.2.1; have a2 := neg_pos.2 (q2 y _ e.2.2.1)
      have a := mul_nonneg a1.le ((P.pol y).nn f.1 e.1.2)
      have b := mul_nonneg a2.le ((P.pol y).nn f.1 e.1.1)
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2, mul_zero, mul_zero, add_zero]⟩
      · exact (mul_eq_zero.1 (show -(lam y ⬝ᵥ x y e.1.2) * (l y f.1 ⬝ᵥ x y e.1.1) = 0 by linarith)).resolve_left a2.ne'
      · exact (mul_eq_zero.1 (show (lam y ⬝ᵥ x y e.1.1) * (l y f.1 ⬝ᵥ x y e.1.2) = 0 by linarith)).resolve_left a1.ne'
    · exact iff_of_false (q1 y _ v.2).ne' not_false
    · exact iff_of_true (eu_lam _) trivial
  · rintro (v | e)
    · exact P.xr _
    · exact CV.eu hF P.xr lr _
  · rintro (f | f)
    · exact P.lr _
    · exact lr

/-! ## 2. The prism -/
def pX {n : ℕ} {V : Type} (h : S → EV n) (x : S → V → EV n) : S → V ⊕ V → EV (n + 1) := fun y => Sum.elim (fun v => up 0 (x y v)) fun v => up (h y ⬝ᵥ x y v) (x y v)

def pL {n : ℕ} {Φ : Type} (h : S → EV n) (l : S → Φ → EV n) : S → Φ ⊕ Bool → EV (n + 1) := fun y => Sum.elim (fun f => up 0 (l y f)) fun b => cond b (up (-1) (h y)) (up 1 0)

def pZ {V Φ : Type} (Z : Φ → V → Prop) : Φ ⊕ Bool → V ⊕ V → Prop
  | .inl f, .inl v => Z f v
  | .inl f, .inr v => Z f v
  | .inr false, .inl _ => True
  | .inr false, .inr _ => False
  | .inr true, .inl _ => False
  | .inr true, .inr _ => True

theorem prism_pol {n : ℕ} (hn : 2 ≤ n) {V Φ : Type} [Fintype V] [Fintype Φ] [Nonempty V] {x : V → EV n} {l : Φ → EV n} (P : Pol x l) {h : EV n} (h0 : ∀ v, 0 < h ⬝ᵥ x v) :
    Pol (Sum.elim (fun v => up 0 (x v)) fun v => up (h ⬝ᵥ x v) (x v) : V ⊕ V → EV (n + 1)) (Sum.elim (fun f => up 0 (l f)) fun b => cond b (up (-1) h) (up 1 0) : Φ ⊕ Bool → EV (n + 1)) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hz : ∀ v, x v ≠ 0 := fun v q => by have := h0 v; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
  have h00 : h ≠ 0 := fun q => by have := h0 v0; rw [q, zero_dotProduct] at this; exact lt_irrefl _ this
  have lz : ∀ f, l f ≠ 0 := fun f q => by obtain ⟨v, hv⟩ := P.nz f; rw [q, zero_dotProduct] at hv; exact lt_irrefl _ hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (f | (_ | _)) (v | v)
    · show 0 ≤ up 0 (l f) ⬝ᵥ up 0 (x v); rw [up_dot]; have := P.nn f v; linarith
    · show 0 ≤ up 0 (l f) ⬝ᵥ up _ (x v); rw [up_dot]; have := P.nn f v; linarith
    · show 0 ≤ up 1 0 ⬝ᵥ up 0 (x v); rw [up_dot, zero_dotProduct]; linarith
    · show 0 ≤ up 1 0 ⬝ᵥ up _ (x v); rw [up_dot, zero_dotProduct]; have := h0 v; linarith
    · show 0 ≤ up (-1) h ⬝ᵥ up 0 (x v); rw [up_dot]; have := h0 v; linarith
    · show 0 ≤ up (-1) h ⬝ᵥ up _ (x v); rw [up_dot]; linarith
  · refine ⟨up 0 h, ?_⟩
    rintro (v | v)
    · show 0 < up 0 h ⬝ᵥ up 0 (x v); rw [up_dot]; have := h0 v; linarith
    · show 0 < up 0 h ⬝ᵥ up _ (x v); rw [up_dot]; have := h0 v; linarith
  · rintro (f | (_ | _))
    · obtain ⟨v, hv⟩ := P.nz f
      refine ⟨.inl v, ?_⟩
      show 0 < up 0 (l f) ⬝ᵥ up 0 (x v); rw [up_dot]; linarith
    · refine ⟨.inr v0, ?_⟩
      show 0 < up 1 0 ⬝ᵥ up _ (x v0); rw [up_dot, zero_dotProduct]; have := h0 v0; linarith
    · refine ⟨.inl v0, ?_⟩
      show 0 < up (-1) h ⬝ᵥ up 0 (x v0); rw [up_dot]; have := h0 v0; linarith
  · rintro (v | v) y hy
    · obtain ⟨c, hc⟩ := P.kv v (Fin.tail y) fun f hf => by
        have := hy (.inl f) (show up 0 (l f) ⬝ᵥ up 0 (x v) = 0 by rw [up_dot, hf]; ring)
        change up 0 (l f) ⬝ᵥ y = 0 at this
        rw [← up_eta y, up_dot] at this; linarith
      have := hy (.inr false) (show up 1 0 ⬝ᵥ up 0 (x v) = 0 by rw [up_dot, zero_dotProduct]; ring)
      change up 1 0 ⬝ᵥ y = 0 at this
      rw [← up_eta y, up_dot, zero_dotProduct] at this
      refine ⟨c, ?_⟩
      show y = c • up 0 (x v)
      rw [up_smul, ← hc, mul_zero]
      conv_lhs => rw [← up_eta y]
      congr 1; linarith
    · obtain ⟨c, hc⟩ := P.kv v (Fin.tail y) fun f hf => by
        have := hy (.inl f) (show up 0 (l f) ⬝ᵥ up _ (x v) = 0 by rw [up_dot, hf]; ring)
        change up 0 (l f) ⬝ᵥ y = 0 at this
        rw [← up_eta y, up_dot] at this; linarith
      have := hy (.inr true) (show up (-1) h ⬝ᵥ up _ (x v) = 0 by rw [up_dot]; ring)
      change up (-1) h ⬝ᵥ y = 0 at this
      rw [← up_eta y, up_dot, hc, dotProduct_smul, smul_eq_mul] at this
      refine ⟨c, ?_⟩
      show y = c • up (h ⬝ᵥ x v) (x v)
      rw [up_smul, ← hc]
      conv_lhs => rw [← up_eta y]
      congr 1; linarith
  · rintro (f | (_ | _)) y hy
    · have a1 : ∀ v, l f ⬝ᵥ x v = 0 → Fin.tail y ⬝ᵥ x v = 0 := fun v hv => by
        have := hy (.inl v) (show up 0 (l f) ⬝ᵥ up 0 (x v) = 0 by rw [up_dot, hv]; ring)
        change y ⬝ᵥ up 0 (x v) = 0 at this
        rw [← up_eta y, up_dot] at this; linarith
      obtain ⟨c, hc⟩ := P.kf f _ a1
      obtain ⟨v, hv⟩ := fac_ne P hn f
      have := hy (.inr v) (show up 0 (l f) ⬝ᵥ up _ (x v) = 0 by rw [up_dot, hv]; ring)
      change y ⬝ᵥ up (h ⬝ᵥ x v) (x v) = 0 at this
      rw [← up_eta y, up_dot, a1 v hv, add_zero] at this
      refine ⟨c, ?_⟩
      show y = c • up 0 (l f)
      rw [up_smul, ← hc, mul_zero]
      conv_lhs => rw [← up_eta y]
      rw [(mul_eq_zero.1 this).resolve_right (h0 v).ne']
    · have a1 : Fin.tail y = 0 := zero_of P v0 fun v => by
        have := hy (.inl v) (show up 1 0 ⬝ᵥ up 0 (x v) = 0 by rw [up_dot, zero_dotProduct]; ring)
        change y ⬝ᵥ up 0 (x v) = 0 at this
        rw [← up_eta y, up_dot] at this; linarith
      refine ⟨y 0, ?_⟩
      show y = y 0 • up 1 0
      rw [up_smul, smul_zero, mul_one, ← a1, up_eta]
    · have a1 : Fin.tail y + y 0 • h = 0 := zero_of P v0 fun v => by
        have := hy (.inr v) (show up (-1) h ⬝ᵥ up _ (x v) = 0 by rw [up_dot]; ring)
        change y ⬝ᵥ up (h ⬝ᵥ x v) (x v) = 0 at this
        rw [← up_eta y, up_dot] at this
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
      refine ⟨-y 0, ?_⟩
      show y = (-y 0) • up (-1) h
      rw [up_smul, neg_smul, ← eq_neg_of_add_eq_zero_left a1]
      conv_lhs => rw [← up_eta y]
      congr 1; ring
  · rintro (v | v) (w | w) c e
    · have e : up 0 (x w) = c • up 0 (x v) := e
      rw [up_smul] at e; exact congrArg _ (P.iv v w c (up_inj e).2)
    · have e : up (h ⬝ᵥ x w) (x w) = c • up 0 (x v) := e
      rw [up_smul, mul_zero] at e; exact absurd (up_inj e).1 (h0 w).ne'
    · have e : up 0 (x w) = c • up (h ⬝ᵥ x v) (x v) := e
      rw [up_smul] at e
      have := (mul_eq_zero.1 (up_inj e).1.symm).resolve_right (h0 v).ne'
      exact absurd (by rw [(up_inj e).2, this, zero_smul]) (hz w)
    · have e : up (h ⬝ᵥ x w) (x w) = c • up (h ⬝ᵥ x v) (x v) := e
      rw [up_smul] at e; exact congrArg _ (P.iv v w c (up_inj e).2)
  · rintro (f | (_ | _)) (g | (_ | _)) c e
    · have e : up 0 (l g) = c • up 0 (l f) := e
      rw [up_smul] at e; exact congrArg _ (P.jf f g c (up_inj e).2)
    · have e : up 1 0 = c • up 0 (l f) := e
      rw [up_smul, mul_zero] at e; exact absurd (up_inj e).1 one_ne_zero
    · have e : up (-1) h = c • up 0 (l f) := e
      rw [up_smul, mul_zero] at e; exact absurd (up_inj e).1 (by norm_num)
    · have e : up 0 (l g) = c • up 1 0 := e
      rw [up_smul, smul_zero] at e; exact absurd (up_inj e).2 (lz g)
    · rfl
    · have e : up (-1) h = c • up 1 0 := e
      rw [up_smul, smul_zero] at e; exact absurd (up_inj e).2 h00
    · have e : up 0 (l g) = c • up (-1) h := e
      rw [up_smul] at e
      have : c = 0 := by have := (up_inj e).1; linarith
      exact absurd (by rw [(up_inj e).2, this, zero_smul]) (lz g)
    · have e : up 1 0 = c • up (-1) h := e
      rw [up_smul] at e
      have : c = -1 := by have := (up_inj e).1; linarith
      have := (up_inj e).2; rw [‹c = -1›, neg_one_smul] at this
      exact absurd (neg_eq_zero.1 this.symm) h00
    · rfl
  · intro y hy
    have a1 : ∀ f, 0 ≤ l f ⬝ᵥ Fin.tail y := fun f => by
      have := hy (.inl f); change 0 ≤ up 0 (l f) ⬝ᵥ y at this
      rw [← up_eta y, up_dot] at this; linarith
    have a2 : 0 ≤ y 0 := by
      have := hy (.inr false); change 0 ≤ up 1 0 ⬝ᵥ y at this
      rw [← up_eta y, up_dot, zero_dotProduct] at this; linarith
    have a3 : y 0 ≤ h ⬝ᵥ Fin.tail y := by
      have := hy (.inr true); change 0 ≤ up (-1) h ⬝ᵥ y at this
      rw [← up_eta y, up_dot] at this; linarith
    obtain ⟨c, c0, hc⟩ := P.comp _ a1
    obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (h ⬝ᵥ Fin.tail y) = y 0 := by
      refine ⟨y 0 / (h ⬝ᵥ Fin.tail y), div_nonneg a2 (a2.trans a3), div_le_one_of_le₀ a3 (a2.trans a3), ?_⟩
      by_cases q : h ⬝ᵥ Fin.tail y = 0
      · rw [q, mul_zero]; linarith
      · exact div_mul_cancel₀ _ q
    refine ⟨Sum.elim (fun v => (1 - t) * c v) fun v => t * c v, ?_, ?_⟩
    · rintro (v | v)
      exacts [mul_nonneg (by linarith) (c0 v), mul_nonneg t0 (c0 v)]
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      simp only [Sum.elim_inl, Sum.elim_inr, up_smul, up_add]
      have us : ∀ (a : V → ℝ) (b : V → EV n), ∑ v, up (a v) (b v) = up (∑ v, a v) (∑ v, b v) := fun a b => by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [up, Finset.sum_apply]
      rw [us]
      conv_lhs => rw [← up_eta y]
      congr 1
      · rw [← ht, hc, dotProduct_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]; ring
      · conv_lhs => rw [hc]
        exact Finset.sum_congr rfl fun v _ => by rw [← add_smul]; congr 1; ring

theorem prism_fam (hF : FunCls F) {n : ℕ} (hn : 2 ≤ n) {V Φ : Type} [Fintype V] [Fintype Φ] [Nonempty V] {x : S → V → EV n} {l : S → Φ → EV n} {Z : Φ → V → Prop} (P : Fam F x l Z) {h : S → EV n} (hh : CV F h) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v) :
    Fam F (pX h x) (pL h l) (pZ Z) := by
  refine ⟨fun y => prism_pol hn (P.pol y) (h0 y), ?_, ?_, ?_⟩
  · rintro y (f | (_ | _)) (v | v)
    · show up 0 (l y f) ⬝ᵥ up 0 (x y v) = 0 ↔ Z f v; rw [up_dot, ← P.tab y, zero_mul, zero_add]
    · show up 0 (l y f) ⬝ᵥ up _ (x y v) = 0 ↔ Z f v; rw [up_dot, ← P.tab y, zero_mul, zero_add]
    · refine iff_of_true ?_ trivial
      show up 1 0 ⬝ᵥ up 0 (x y v) = 0; rw [up_dot, zero_dotProduct]; ring
    · refine iff_of_false ?_ not_false
      show ¬ up 1 0 ⬝ᵥ up _ (x y v) = 0; rw [up_dot, zero_dotProduct, one_mul, add_zero]; exact (h0 y v).ne'
    · refine iff_of_false ?_ not_false
      show ¬ up (-1) (h y) ⬝ᵥ up 0 (x y v) = 0; rw [up_dot, mul_zero, zero_add]; exact (h0 y v).ne'
    · refine iff_of_true ?_ trivial
      show up (-1) (h y) ⬝ᵥ up _ (x y v) = 0; rw [up_dot]; ring
  · rintro (v | v)
    · exact CV.up (cls_zero hF) (P.xr v)
    · exact CV.up (CV.dot hF hh (P.xr v)) (P.xr v)
  · rintro (f | (_ | _))
    · exact CV.up (cls_zero hF) (P.lr f)
    · exact CV.up (cls_one hF) (CV.zero hF)
    · exact CV.up (by simpa using cls_nat hF (-1)) hh

theorem prism_ed {V Φ : Type} {Z : Φ → V → Prop} (v w : V) : Ed (pZ Z) (.inr v) (.inr w) ↔ Ed Z v w := by
  refine ⟨fun h => ⟨fun q => h.1 (congrArg _ q), fun t ht => ?_⟩, fun h => ⟨fun q => h.1 (Sum.inr.inj q), ?_⟩⟩
  · have := h.2 (.inr t) (by
      rintro (f | (_ | _)) h1 h2
      exacts [ht f h1 h2, h1, trivial])
    exact this.imp Sum.inr.inj Sum.inr.inj
  · rintro (t | t) ht
    · exact (ht (.inr true) trivial trivial).elim
    · exact (h.2 t fun f h1 h2 => ht (.inl f) h1 h2).imp (congrArg _) (congrArg _)

/-- LEMMA 5.2: a body and its part lam >= 0 -/
theorem Slab.cut (hF : FunCls F) {n : ℕ} (hn : 2 ≤ n) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV n} {l : S → Φ → EV n} {Z : Φ → V → Prop} (P : Fam F x l Z) {h : S → EV n} (hh : CV F h) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    {lam : S → EV n} (lr : CV F lam) {Q : V → Prop} (q1 : ∀ y v, Q v → 0 < lam y ⬝ᵥ x y v) (q2 : ∀ y v, ¬ Q v → lam y ⬝ᵥ x y v < 0) (e1 : ∃ v, Q v) (e2 : ∃ v, ¬ Q v) : Slab F h x (cX x lam Q Z) := by
  obtain ⟨v1, hv1⟩ := e1
  obtain ⟨v2, hv2⟩ := e2
  haveI : Nonempty V := ⟨v1⟩
  obtain ⟨N, NF, N0, hN⟩ := big hF (a := fun y v => lam y ⬝ᵥ x y v) (b := fun y v => h y ⬝ᵥ x y v) (fun v => CV.dot hF lr (P.xr v)) (fun v => CV.dot hF hh (P.xr v)) h0
  let mu : S → EV (n + 1) := fun y => up (-N y) (lam y + N y • h y)
  let R : V ⊕ V → Prop := Sum.elim (fun _ => True) Q
  have m1 : ∀ y v, mu y ⬝ᵥ pX h x y (.inl v) = lam y ⬝ᵥ x y v + N y * (h y ⬝ᵥ x y v) := fun y v => by
    show up _ _ ⬝ᵥ up 0 (x y v) = _
    rw [up_dot, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have m2 : ∀ y v, mu y ⬝ᵥ pX h x y (.inr v) = lam y ⬝ᵥ x y v := fun y v => by
    show up _ _ ⬝ᵥ up _ (x y v) = _
    rw [up_dot, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have K := cut_fam hF (prism_fam hF hn P hh h0) (lam := mu) (CV.up (cls_neg hF NF) (CV.add hF lr (CV.smul hF NF hh))) (Q := R)
    (by rintro y (v | v) hv; exacts [by rw [m1]; exact hN y v, by rw [m2]; exact q1 y v hv])
    (by rintro y (v | v) hv; exacts [(hv trivial).elim, by rw [m2]; exact q2 y v hv]) ⟨.inr v1, hv1⟩ ⟨.inr v2, hv2⟩
  refine ⟨_, _, inferInstance, inferInstance, _, _, _, fun v => .inl ⟨.inl v, trivial⟩, Sum.elim (fun v => .inl ⟨.inr v.1, v.2⟩) fun e => .inr ⟨(.inr e.1.1, .inr e.1.2), e.2.1, e.2.2.1, (prism_ed _ _).2 e.2.2.2⟩,
    .inl ⟨.inr false, .inl v1, trivial, trivial⟩, .inl ⟨.inr true, .inr v1, hv1, trivial⟩, K, fun y v => rfl, ?_, fun y => rfl, fun y => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y (v | e)
    · rfl
    · show eu (pX h x y) (mu y) (.inr e.1.1, .inr e.1.2) = up (h y ⬝ᵥ eu (x y) (lam y) e.1) (eu (x y) (lam y) e.1)
      unfold eu
      rw [m2, m2]
      show _ • up _ _ + _ • up _ _ = _
      rw [up_smul, up_smul, up_add, dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl
  · rintro (⟨v | v, hv⟩ | ⟨⟨a, b⟩, h1, h2, h3⟩)
    · exact iff_of_true trivial ⟨v, rfl⟩
    · refine iff_of_false (fun q => q) ?_
      rintro ⟨u, hu⟩
      exact absurd (congrArg Subtype.val (Sum.inl.inj hu)) (by simp)
    · refine iff_of_false (fun q => ?_) ?_
      · rcases b with b | b
        · exact h2 trivial
        · exact q.2
      · rintro ⟨u, hu⟩; exact absurd hu (by simp)
  · rintro (⟨v | v, hv⟩ | ⟨⟨a, b⟩, h1, h2, h3⟩)
    · refine iff_of_false (fun q => q) ?_
      rintro ⟨u | u, hu⟩
      · exact absurd (congrArg Subtype.val (Sum.inl.inj hu)) (by simp)
      · exact absurd hu (by simp)
    · exact iff_of_true trivial ⟨.inl ⟨v, hv⟩, rfl⟩
    · rcases b with b | b
      · exact (h2 trivial).elim
      rcases a with a | a
      · refine iff_of_false (fun q => q.1) ?_
        rintro ⟨u | u, hu⟩
        · exact absurd hu (by simp)
        · have := congrArg (fun e => e.1.1) (Sum.inr.inj hu); exact absurd this (by simp)
      · exact iff_of_true ⟨trivial, trivial⟩ ⟨.inr ⟨(a, b), h1, h2, (prism_ed _ _).1 h3⟩, rfl⟩
  · intro q; exact absurd (congrArg Subtype.val (Sum.inl.inj q)) (by simp)
  · rintro (v | e) q
    · exact q
    · exact q.1
  · intro a b q
    exact Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj q))
  · rintro (a | a) (b | b) q
    · exact congrArg _ (Subtype.ext (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj q))))
    · exact absurd q (by simp)
    · exact absurd q (by simp)
    · have := congrArg Subtype.val (Sum.inr.inj q)
      exact congrArg _ (Subtype.ext (Prod.ext (Sum.inr.inj (congrArg Prod.fst this)) (Sum.inr.inj (congrArg Prod.snd this))))

/-! ## 3. The part at one vertex -/
abbrev KV {V Φ : Type} (Z : Φ → V → Prop) (a : V) : Type := Option {w // Ed Z a w}

def kX {n : ℕ} {V Φ : Type} (x : S → V → EV n) (Z : Φ → V → Prop) (a : V) (μ : S → V → ℝ) : S → KV Z a → EV n := fun y o => o.elim (x y a) fun w => x y w.1 + μ y w.1 • x y a

def kZ {V Φ : Type} (Z : Φ → V → Prop) (a : V) : {f // Z f a} ⊕ Unit → KV Z a → Prop
  | .inl _, none => True
  | .inl f, some w => Z f.1 w.1
  | .inr _, none => False
  | .inr _, some _ => True

/-- one vertex -/
def OneV {V : Type} (a v : V) : Prop := v = a

theorem keep (hF : FunCls F) {n : ℕ} (hn : 2 ≤ n) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV n} {l : S → Φ → EV n} {Z : Φ → V → Prop} (P : Fam F x l Z) {h : S → EV n} (hh : CV F h) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    (a : V) (ne : ∃ w, w ≠ a) {μ : S → V → ℝ} {lam : S → EV n} (lr : CV F lam) (l1 : ∀ y, lam y ⬝ᵥ x y a = 1) (l2 : ∀ y w, w ≠ a → lam y ⬝ᵥ x y w = -μ y w) (μ0 : ∀ y w, w ≠ a → 0 < μ y w) :
    Slab F h x (kX x Z a μ) ∧ ∃ l' : S → {f // Z f a} ⊕ Unit → EV n, Fam F (kX x Z a μ) l' (kZ Z a) := by
  have q1 : ∀ y v, OneV a v → 0 < lam y ⬝ᵥ x y v := fun y v q => by rw [show v = a from q, l1]; exact one_pos
  have q2 : ∀ y v, ¬ OneV a v → lam y ⬝ᵥ x y v < 0 := fun y v q => by rw [l2 y v q]; exact neg_neg_of_pos (μ0 y v q)
  let s : KV Z a → CVt (OneV a) Z := fun o => o.elim (.inl ⟨a, rfl⟩) fun w => .inr ⟨(a, w.1), rfl, w.2.1, w.2⟩
  have sb : Function.Bijective s := by
    refine ⟨?_, ?_⟩
    · rintro (_ | v) (_ | w) q
      · rfl
      · exact absurd q (by simp [s])
      · exact absurd q (by simp [s])
      · exact congrArg some (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj q))))
    · rintro (⟨v, rfl⟩ | ⟨⟨u, w⟩, h1, h2, h3⟩)
      · exact ⟨none, rfl⟩
      · obtain rfl : u = a := h1
        exact ⟨some ⟨w, h3⟩, rfl⟩
  let σ := Equiv.ofBijective s sb
  have eX : ∀ y o, kX x Z a μ y o = cX x lam (OneV a) Z y (s o) := by
    rintro y (_ | w)
    · rfl
    · show x y w.1 + μ y w.1 • x y a = eu (x y) (lam y) (a, w.1)
      unfold eu; rw [l1, l2 y _ w.2.1, one_smul, neg_neg]
  constructor
  · exact (Slab.cut hF hn P hh h0 lr q1 q2 ⟨a, rfl⟩ ne).rel hF σ (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun y o => by rw [one_smul]; exact eX y o
  · have K := (cut_fam hF P lr q1 q2 ⟨a, rfl⟩ ne).reix σ (Equiv.sumCongr (Equiv.subtypeEquivRight fun f => ⟨fun q => ⟨a, rfl, q⟩, fun ⟨v, e, q⟩ => (show v = a from e) ▸ q⟩) (Equiv.refl Unit) : {f // Z f a} ⊕ Unit ≃ CPt (OneV a) Z)
    refine ⟨_, ⟨fun y => ?_, fun y f o => ?_, fun o => ?_, K.lr⟩⟩
    · have := K.pol y
      convert this using 1
      funext o; exact eX y o
    · rw [eX]; refine (K.tab y f o).trans ?_
      rcases f with f | f <;> rcases o with _ | w
      · exact iff_of_true f.2 trivial
      · exact ⟨fun q => q.2, fun q => ⟨f.2, q⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
    · simp only [eX]; exact K.xr o

theorem keep1 (hF : FunCls F) {n : ℕ} (hn : 2 ≤ n) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV n} {l : S → Φ → EV n} {Z : Φ → V → Prop} (P : Fam F x l Z) {h : S → EV n} (hh : CV F h) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    (a : V) (ne : ∃ w, w ≠ a) : ∃ μ : S → V → ℝ, (∀ w, (fun y => μ y w) ∈ F) ∧ (∀ y w, w ≠ a → 0 < μ y w) ∧ Slab F h x (kX x Z a μ) ∧ ∃ l' : S → {f // Z f a} ⊕ Unit → EV n, Fam F (kX x Z a μ) l' (kZ Z a) := by
  let p : S → EV n := fun y => ∑ f, if Z f a then l y f else 0
  have pr : CV F p := CV.sum hF fun f => by by_cases q : Z f a; exacts [by simpa [q] using P.lr f, by simpa [q] using CV.zero hF]
  have pa : ∀ y, p y ⬝ᵥ x y a = 0 := fun y => by
    rw [sum_dotProduct]; exact Finset.sum_eq_zero fun f _ => by split_ifs with q; exacts [(P.tab y f a).2 q, zero_dotProduct _]
  have pw : ∀ y w, w ≠ a → 0 < p y ⬝ᵥ x y w := fun y w hw => by
    obtain ⟨f, f1, f2⟩ : ∃ f, Z f a ∧ ¬ Z f w := by
      by_contra k; push Not at k
      obtain ⟨c, hc⟩ := (P.pol y).kv a (x y w) fun f hf => (P.tab y f w).2 (k f ((P.tab y f a).1 hf))
      exact hw ((P.pol y).iv a w c hc)
    rw [sum_dotProduct]
    refine Finset.sum_pos' (fun f _ => by split_ifs; exacts [(P.pol y).nn f w, (zero_dotProduct _).ge]) ⟨f, Finset.mem_univ f, ?_⟩
    rw [ite_eq_left f1]; exact pol_pos (P.pol y) fun q => f2 ((P.tab y f w).1 q)
  obtain ⟨N, NF, -, hN⟩ := big hF (ι := {w // w ≠ a}) (a := fun y w => -(h y ⬝ᵥ x y w.1)) (b := fun y w => p y ⬝ᵥ x y w.1) (fun w => cls_neg hF (CV.dot hF hh (P.xr _))) (fun w => CV.dot hF pr (P.xr _)) fun y w => pw y w.1 w.2
  let t : S → ℝ := fun y => (h y ⬝ᵥ x y a)⁻¹
  have tr : t ∈ F := hF.inv _ (CV.dot hF hh (P.xr a)) fun y => (h0 y a).ne'
  have t0 : ∀ y, 0 < t y := fun y => inv_pos.2 (h0 y a)
  let lam : S → EV n := fun y => t y • (h y - N y • p y)
  have lr : CV F lam := CV.smul hF tr (CV.sub hF hh (CV.smul hF NF pr))
  have ev : ∀ y w, lam y ⬝ᵥ x y w = t y * (h y ⬝ᵥ x y w - N y * (p y ⬝ᵥ x y w)) := fun y w => by simp only [lam, smul_dotProduct, sub_dotProduct, smul_eq_mul]
  refine ⟨fun y w => -(lam y ⬝ᵥ x y w), fun w => cls_neg hF (CV.dot hF lr (P.xr w)), fun y w hw => ?_, keep hF hn P hh h0 a ne lr (fun y => ?_) (fun y w _ => (neg_neg _).symm) fun y w hw => ?_⟩
  · have := hN y ⟨w, hw⟩; simp only at this
    show 0 < -(lam y ⬝ᵥ x y w)
    rw [ev]; have := mul_pos (t0 y) this; linarith
  · rw [ev, pa, mul_zero, sub_zero]; exact inv_mul_cancel₀ (h0 y a).ne'
  · have := hN y ⟨w, hw⟩; simp only at this
    show 0 < -(lam y ⬝ᵥ x y w)
    rw [ev]; have := mul_pos (t0 y) this; linarith

end PT4.Jl
