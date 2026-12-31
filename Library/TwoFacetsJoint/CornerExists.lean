/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.CornerSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Each body has a corner.
(1) A has a vertex v besides a, b: else each form that is 0 at a and b is a multiple of l_A, and there is one that is not 0 and orthogonal to l_A. (2) An edge a b of A lies in a second facet: else all facets with a and b contain v. (3) It lies in at most two: for three forms f, g, h take a facet form k that is 0 at a and not at b; the 4x4 matrix f, g, h, k has a in its kernel, so there is a relation; at b it gives the coefficient 0 of k; and no form is a combination of two others (`ext3` for the polar). (4) a has a second neighbour in A: else let q be a facet form that is 0 at a, b and not at v; then l_A - e q is >= 0 at each neighbour of a, so by `facet_cone` for the polar at each vertex, but it is negative at v. (5) It has at most two neighbours b, c, w in A: the 4x4 matrix a, b, c, w has l_A in its kernel, so there is a relation; if one of the coefficients of b, c, w is positive and the others are <= 0, the facets with a and this vertex contain another one of the three, which is wrong for an edge; if they have one sign, a facet through a is 0 at them, so they are a.

Notes on the statements. No cited theorem.

=== STATEMENTS
* cor_ex : For each facet A and each vertex a of A, in a cone over a 3-polytope (`Pol` in R^4), there are b, c, d and A' with `Cor Z a b c d A A'`; more exactly b can be any neighbour of a in A.
* ed_sep : a facet with a, b and without v
* snd_nb : a second neighbour of a in A
* no_rel : Three neighbours of a: no relation with one positive coefficient
* cor_ed : EACH BODY HAS A CORNER at each edge a b in each facet A
-/

/-! # Two facets joint: corner exists

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc

section ex

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 4} {l : Φ → EV 4} (P : Pol x l)

include P

/-- a neighbour of a -/
theorem ed_iff {a b : V} : Ed (tb x l) a b ↔ Rdg (tb l x) a b := by
  have : (fun v f => tb x l f v) = tb l x := by funext v f; unfold tb; rw [dotProduct_comm]
  unfold Ed; rw [this]

theorem lne (f : Φ) : l f ≠ 0 := fun q => by obtain ⟨v, hv⟩ := P.nz f; rw [q, zero_dotProduct] at hv; exact lt_irrefl _ hv

theorem third (A : Φ) (a b : V) : ∃ v, l A ⬝ᵥ x v = 0 ∧ v ≠ a ∧ v ≠ b := by
  classical
  by_contra k; push Not at k
  have d : (Matrix.of ![x a, x b, l A, 0]).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 3 fun j => rfl
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  have h1 : x a ⬝ᵥ y = 0 := congrFun hy 0
  have h2 : x b ⬝ᵥ y = 0 := congrFun hy 1
  have h3 : l A ⬝ᵥ y = 0 := congrFun hy 2
  obtain ⟨c, hc⟩ := P.kf A y fun v hv => by
    rw [dotProduct_comm]
    by_cases q : v = a
    · rw [q]; exact h1
    · rw [k v hv q]; exact h2
  rw [hc, dotProduct_smul, smul_eq_mul] at h3
  rcases mul_eq_zero.1 h3 with q | q
  · exact y0 (by rw [hc, q, zero_smul])
  · exact lne P A (dotProduct_self_eq_zero.1 q)

theorem sep {v w : V} (h : w ≠ v) : ∃ f, l f ⬝ᵥ x v = 0 ∧ 0 < l f ⬝ᵥ x w := by
  by_contra k; push Not at k
  obtain ⟨c, hc⟩ := P.kv v (x w) fun f hf => le_antisymm (k f hf) (P.nn f w)
  exact h (P.iv v w c hc)

/-- a facet with a, b and without v -/
theorem ed_sep {a b v : V} (E : Ed (tb x l) a b) (h1 : v ≠ a) (h2 : v ≠ b) : ∃ f, l f ⬝ᵥ x a = 0 ∧ l f ⬝ᵥ x b = 0 ∧ 0 < l f ⬝ᵥ x v := by
  by_contra k; push Not at k
  rcases E.2 v fun f h1 h2 => le_antisymm (k f h1 h2) (P.nn f v) with q | q
  exacts [h1 q, h2 q]

theorem two_fac {a b : V} (E : Ed (tb x l) a b) {A : Φ} (h1 : l A ⬝ᵥ x a = 0) (h2 : l A ⬝ᵥ x b = 0) : ∃ A', A' ≠ A ∧ l A' ⬝ᵥ x a = 0 ∧ l A' ⬝ᵥ x b = 0 ∧ ∀ f, l f ⬝ᵥ x a = 0 → l f ⬝ᵥ x b = 0 → f = A ∨ f = A' := by
  classical
  obtain ⟨v, v1, v2, v3⟩ := third P A a b
  obtain ⟨A', f1, f2, f3⟩ := ed_sep P E v2 v3
  have ne : A' ≠ A := fun q => by rw [q, v1] at f3; exact lt_irrefl _ f3
  refine ⟨A', ne, f1, f2, fun f g1 g2 => ?_⟩
  by_contra k; push Not at k
  obtain ⟨g, k1, k2⟩ := sep P E.1
  have d : (Matrix.of ![l f, l A, l A', l g]).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨x a, fun q => ?_, ?_⟩
    · obtain ⟨p, hp⟩ := P.pos; have := hp a; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
    · funext i; fin_cases i <;> [exact g1; exact h1; exact f1; exact k1]
  obtain ⟨r, r0, hr⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  have e : r 0 • l f + r 1 • l A + r 2 • l A' + r 3 • l g = 0 := by
    funext j; have := congrFun hr j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at this
    simpa using this
  have r3 : r 3 = 0 := by
    have := congrArg (· ⬝ᵥ x b) e
    simp only [add_dotProduct, smul_dotProduct, g2, h2, f2, mul_zero, zero_add, zero_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right k2.ne'
  rw [r3, zero_smul, add_zero] at e
  have sol : ∀ {p q s : EV 4} {a b c : ℝ}, a • p + b • q + c • s = 0 → a ≠ 0 → p = (-(a⁻¹ * b)) • q + (-(a⁻¹ * c)) • s := fun {p q s a b c} h ha => by
    have : a • p = -(b • q + c • s) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h
    calc p = a⁻¹ • a • p := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = _ := by rw [this, smul_neg, smul_add, smul_smul, smul_smul, neg_smul, neg_smul, neg_add]
  by_cases q0 : r 0 = 0
  · rw [q0, zero_smul, zero_add] at e
    by_cases q1 : r 1 = 0
    · rw [q1, zero_smul, zero_add] at e
      refine r0 (funext fun i => ?_)
      have q2 := (smul_eq_zero.1 e).resolve_right (lne P A')
      fin_cases i <;> assumption
    · have := sol (p := l A) (q := l A') (s := 0) (a := r 1) (b := r 2) (c := 0) (by rw [smul_zero, add_zero]; exact e) q1
      rw [smul_zero, add_zero] at this
      exact ne (P.jf A' A _ this).symm
  · exact ext3 (Pol.sw P) ne k.1 k.2 _ _ (sol e q0)

/-- a second neighbour of a in A -/
theorem snd_nb {a b : V} (E : Ed (tb x l) a b) {A : Φ} (h1 : l A ⬝ᵥ x a = 0) (h2 : l A ⬝ᵥ x b = 0) : ∃ c, c ≠ b ∧ Ed (tb x l) a c ∧ l A ⬝ᵥ x c = 0 := by
  classical
  by_contra k; push Not at k
  obtain ⟨v, v1, v2, v3⟩ := third P A a b
  obtain ⟨q, f1, f2, f3⟩ := ed_sep P E v2 v3
  obtain ⟨e, e0, he⟩ := small (ι := {w // l A ⬝ᵥ x w ≠ 0}) (fun w => l A ⬝ᵥ x w.1) (fun w => l q ⬝ᵥ x w.1) fun w => pol_pos P w.2
  have := facet_cone (Pol.sw P) a (z := l A - e • l q) (by rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, h1, f1, smul_zero, sub_zero]) (fun w hw => by
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases z : l A ⬝ᵥ x w = 0
    · have : w = b := by by_contra n; exact k w n ((ed_iff P).2 hw) z
      rw [this, h2, f2, mul_zero, sub_zero]
    · exact (he ⟨w, z⟩).2.le) v
  rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, v1, smul_eq_mul, zero_sub] at this
  have := mul_pos e0 f3; linarith

/-- three neighbours of a: no relation with one positive coefficient -/
theorem no_rel {a b c w : V} (Ew : Ed (tb x l) a w) (ba : b ≠ a) (ca : c ≠ a) (bw : b ≠ w) (cw : c ≠ w) {p q r s : ℝ} (hr : 0 < r) (hp : p ≤ 0) (hq : q ≤ 0) (e : s • x a + p • x b + q • x c + r • x w = 0) : False := by
  have ev : ∀ f, l f ⬝ᵥ x a = 0 → r * (l f ⬝ᵥ x w) = -p * (l f ⬝ᵥ x b) + -q * (l f ⬝ᵥ x c) := fun f h => by
    have := congrArg (l f ⬝ᵥ ·) e
    simp only [dotProduct_add, dotProduct_smul, h, smul_zero, zero_add, dotProduct_zero, smul_eq_mul] at this; linarith
  have key : ∀ {b c : V} {p q : ℝ}, b ≠ a → b ≠ w → p ≤ 0 → q ≤ 0 → (∀ f, l f ⬝ᵥ x a = 0 → r * (l f ⬝ᵥ x w) = -p * (l f ⬝ᵥ x b) + -q * (l f ⬝ᵥ x c)) → p = 0 := fun {b c p q} h1 h2 hp hq ev => by
    by_contra n
    have p0 : 0 < -p := neg_pos.2 (lt_of_le_of_ne hp n)
    obtain ⟨f, f1, f2, f3⟩ := ed_sep P Ew h1 h2
    have := ev f f1
    rw [f2, mul_zero] at this
    have a1 := mul_pos p0 f3; have a2 := mul_nonneg (neg_nonneg.2 hq) (P.nn f c); linarith
  have p0 := key ba bw hp hq ev
  have q0 := key ca cw hq hp fun f h => by rw [ev f h]; ring
  obtain ⟨f, f1, f2⟩ := sep P Ew.1
  have := ev f f1
  rw [p0, q0] at this; have := mul_pos hr f2; linarith

theorem two_nb {a b c w : V} (Eb : Ed (tb x l) a b) (Ec : Ed (tb x l) a c) (Ew : Ed (tb x l) a w) {A : Φ} (ha : l A ⬝ᵥ x a = 0) (hb : l A ⬝ᵥ x b = 0) (hc : l A ⬝ᵥ x c = 0) (hw : l A ⬝ᵥ x w = 0) (bc : b ≠ c) : w = b ∨ w = c := by
  classical
  by_contra k; push Not at k
  have d : (Matrix.of ![x a, x b, x c, x w]).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨l A, lne P A, ?_⟩
    funext i; fin_cases i <;> [exact (dotProduct_comm _ _).trans ha; exact (dotProduct_comm _ _).trans hb; exact (dotProduct_comm _ _).trans hc; exact (dotProduct_comm _ _).trans hw]
  obtain ⟨r, r0, hr⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  have e : r 0 • x a + r 1 • x b + r 2 • x c + r 3 • x w = 0 := by
    funext j; have := congrFun hr j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four] at this
    simpa using this
  -- the same relation for the other orders and the other sign
  have R : ∀ {b c w : V}, Ed (tb x l) a b → Ed (tb x l) a c → Ed (tb x l) a w → b ≠ c → b ≠ w → c ≠ w → ∀ {s p q r : ℝ}, s • x a + p • x b + q • x c + r • x w = 0 → 0 < r → False := by
    intro b c w Eb Ec Ew h1 h2 h3 s p q r e hr
    have en : (-s) • x a + (-p) • x b + (-q) • x c + (-r) • x w = 0 := by
      rw [neg_smul, neg_smul, neg_smul, neg_smul, ← neg_add, ← neg_add, ← neg_add, e, neg_zero]
    rcases le_or_gt p 0 with hp | hp <;> rcases le_or_gt q 0 with hq | hq
    · exact no_rel P Ew Eb.1 Ec.1 h2 h3 hr hp hq e
    · -- b is alone, or all but b
      rcases hp.eq_or_lt with z | z
      · -- c and w positive: a facet through a
        obtain ⟨f, f1, f2⟩ := sep P Ew.1
        have := congrArg (l f ⬝ᵥ ·) e
        simp only [dotProduct_add, dotProduct_smul, f1, z, smul_zero, zero_smul, zero_add, dotProduct_zero, smul_eq_mul, zero_mul] at this
        have a1 := mul_pos hr f2; have a2 := mul_nonneg hq.le (P.nn f c); linarith
      · exact no_rel P Eb Ec.1 Ew.1 h1.symm h2.symm (neg_pos.2 z) (neg_nonpos.2 hq.le) (neg_nonpos.2 hr.le) (s := -s) (by rw [← en]; abel)
    · rcases hq.eq_or_lt with z | z
      · obtain ⟨f, f1, f2⟩ := sep P Ew.1
        have := congrArg (l f ⬝ᵥ ·) e
        simp only [dotProduct_add, dotProduct_smul, f1, z, smul_zero, zero_smul, zero_add, add_zero, dotProduct_zero, smul_eq_mul, zero_mul] at this
        have a1 := mul_pos hr f2; have a2 := mul_nonneg hp.le (P.nn f b); linarith
      · exact no_rel P Ec Eb.1 Ew.1 h1 h3.symm (neg_pos.2 z) (neg_nonpos.2 hp.le) (neg_nonpos.2 hr.le) (s := -s) (by rw [← en]; abel)
    · obtain ⟨f, f1, f2⟩ := sep P Ew.1
      have := congrArg (l f ⬝ᵥ ·) e
      simp only [dotProduct_add, dotProduct_smul, f1, smul_zero, zero_add, dotProduct_zero, smul_eq_mul] at this
      have a1 := mul_pos hr f2; have a2 := mul_nonneg hq.le (P.nn f c); have a3 := mul_nonneg hp.le (P.nn f b); linarith
  have R' : ∀ {b c w : V}, Ed (tb x l) a b → Ed (tb x l) a c → Ed (tb x l) a w → b ≠ c → b ≠ w → c ≠ w → ∀ {s p q r : ℝ}, s • x a + p • x b + q • x c + r • x w = 0 → r = 0 := by
    intro b c w Eb Ec Ew h1 h2 h3 s p q r e
    rcases lt_trichotomy r 0 with z | z | z
    · exact (R Eb Ec Ew h1 h2 h3 (s := -s) (p := -p) (q := -q) (r := -r) (by rw [neg_smul, neg_smul, neg_smul, neg_smul, ← neg_add, ← neg_add, ← neg_add, e, neg_zero]) (neg_pos.2 z)).elim
    · exact z
    · exact (R Eb Ec Ew h1 h2 h3 e z).elim
  have r3 := R' Eb Ec Ew bc (Ne.symm k.1) (Ne.symm k.2) e
  have r2 := R' Eb Ew Ec (Ne.symm k.1) bc k.2 (s := r 0) (p := r 1) (q := r 3) (r := r 2) (by rw [← e]; abel)
  have r1 := R' Ec Ew Eb (Ne.symm k.2) bc.symm k.1 (s := r 0) (p := r 2) (q := r 3) (r := r 1) (by rw [← e]; abel)
  rw [r1, r2, r3, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at e
  have q0 := (smul_eq_zero.1 e).resolve_right fun q => by obtain ⟨p, hp⟩ := P.pos; have := hp a; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
  exact r0 (funext fun i => by fin_cases i <;> assumption)

/-- EACH BODY HAS A CORNER at each edge a b in each facet A -/
theorem cor_ed {a b : V} (E : Ed (tb x l) a b) {A : Φ} (h1 : l A ⬝ᵥ x a = 0) (h2 : l A ⬝ᵥ x b = 0) : ∃ c d A', Cor (tb x l) a b c d A A' := by
  obtain ⟨A', ne, f1, f2, two⟩ := two_fac P E h1 h2
  obtain ⟨c, cb, Ec, hc⟩ := snd_nb P E h1 h2
  obtain ⟨d, db, Edd, hd⟩ := snd_nb P E f1 f2
  refine ⟨c, d, A', E, Ec, Edd, cb.symm, db.symm, fun q => ?_, h1, h2, hc, f1, f2, hd, two, fun w Ew hw => two_nb P E Ec Ew h1 h2 hc hw cb.symm, fun w Ew hw => two_nb P E Edd Ew f1 f2 hd hw db.symm⟩
  -- c = d is in both facets, so in all facets with a and b
  subst q
  rcases E.2 c fun f g1 g2 => by rcases two f g1 g2 with q | q <;> rw [q] <;> assumption with q | q
  exacts [Ec.1 q, cb q]

theorem cor_vtx {a : V} {A : Φ} (h1 : l A ⬝ᵥ x a = 0) : ∃ b c d A', Cor (tb x l) a b c d A A' := by
  obtain ⟨b, hb, h2⟩ := vtx_rdg (Pol.sw P) a (by norm_num) (v := A) (by rw [dotProduct_comm]; exact h1)
  rw [dotProduct_comm] at h2
  obtain ⟨c, d, A', C⟩ := cor_ed P ((ed_iff P).2 hb) h1 h2
  exact ⟨b, c, d, A', C⟩

end ex

/-- a family over a non-empty S has a corner at each vertex of each facet -/
theorem cor_ex {S : Type} {F : Set (S → ℝ)} [Nonempty S] {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F x l Z) {a : V} {A : Φ} (h : Z A a) : ∃ b c d A', Cor Z a b c d A A' := by
  obtain ⟨y⟩ := ‹Nonempty S›
  have t : tb (x y) (l y) = Z := by funext f v; exact propext (P.tab y f v)
  have := cor_vtx (P.pol y) ((P.tab y A a).2 h)
  rwa [t] at this

end PT4.Jl
