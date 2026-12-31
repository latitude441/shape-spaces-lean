/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Real

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Two tools for slabs.
Glue: let C, C' be the two cones and P the cone given by all forms but those of K. C and C' are in P by the positivity, and a point of P is in C or in C' as its value at the form of K is >= 0 or <= 0. So P = C + C' = C u C' (no topology). A point y with all tight forms of a vertex v of K equal to 0 lies in the hyperplane of K: else v + e y would be in one of the cones, off K, and a form of the other cone that is tight at v is positive there. Ridges: in a least set G' of neighbours that cuts out the cone of f0, each member g has a point q with g tight and the others positive; so a facet that contains the common face of f0 and g is f0 or g. Stack: a point y of the new cone with l_f0(y) < 0 is a w + z, a > 0, l_f0(z) = 0, and the new form of the ridge g is a positive multiple of l_g at z; so z is in the cone of f0.

Notes on the statements. `Pol x l` is the structure: x lists the extreme rays, l the facet forms. The dimension m is any number with the needed facets. No cited theorem.

=== STATEMENTS
* glue_pol2 : Two cones over polytopes in one space with a common facet K, on two sides of its hyperplane, such that each other facet form of one is positive at the vertices of the other outside K: the union is the cone over a polytope; its vertices are those of both, its facets are the facets of both but K.
* Rdg : Two facets with a common ridge, read from the table.
* facet_cone : The cone of a facet is cut out of its hyperplane by the forms of the neighbours.
* pol_dual : a nonnegative form is a nonnegative combination of the facet forms
* sub_eq : a facet form that vanishes on the vertices of another facet is a multiple of it
* small : Small moves keep finitely many strict inequalities
* gl_kv : a vertex of K: the tight forms of one side alone put y into the hyperplane of K
* rdg_kf : The forms that vanish on a ridge
* fac_int : a point of the relative interior of the facet
* vtx_rdg : a vertex of f0 is in a ridge of f0
-/

/-! # Two facets joint: slab tools

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm

section basic

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

theorem pol_pos (P : Pol x l) {f : Φ} {v : V} (h : l f ⬝ᵥ x v ≠ 0) : 0 < l f ⬝ᵥ x v := lt_of_le_of_ne (P.nn f v) h.symm

theorem rk1 (y : EV m) : finrank ℝ (Submodule.span ℝ {y}) ≤ 1 := (finrank_span_le_card ({y} : Set (EV m))).trans (by simp)

/-- a nonnegative form is a nonnegative combination of the facet forms -/
theorem pol_dual (P : Pol x l) {y : EV m} (h : ∀ v, 0 ≤ y ⬝ᵥ x v) : ∃ c : Φ → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • l f := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d⟩ := P.dc
  exact d y h

/-- a facet form that vanishes on the vertices of another facet is a multiple of it -/
theorem sub_eq (P : Pol x l) {f g : Φ} (h : ∀ v, l f ⬝ᵥ x v = 0 → l g ⬝ᵥ x v = 0) : g = f := by
  obtain ⟨c, hc⟩ := P.kf f (l g) h
  exact P.jf f g c hc

/-- small moves keep finitely many strict inequalities -/
theorem small {ι : Type} [Finite ι] (a b : ι → ℝ) (h : ∀ i, 0 < a i) : ∃ e : ℝ, 0 < e ∧ ∀ i, 0 < a i + e * b i ∧ 0 < a i - e * b i := by
  classical
  cases nonempty_fintype ι
  refine ⟨(1 + ∑ i, (a i)⁻¹ * |b i|)⁻¹, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i, (a i)⁻¹ * |b i| := Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (h i)).le (abs_nonneg _)
    exact inv_pos.2 (by linarith)
  · have s0 : 0 ≤ ∑ i, (a i)⁻¹ * |b i| := Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (h i)).le (abs_nonneg _)
    have s1 : (a i)⁻¹ * |b i| ≤ ∑ i, (a i)⁻¹ * |b i| := Finset.single_le_sum (f := fun i => (a i)⁻¹ * |b i|) (fun i _ => mul_nonneg (inv_pos.2 (h i)).le (abs_nonneg _)) (Finset.mem_univ i)
    set s := ∑ i, (a i)⁻¹ * |b i|
    have p : 0 < 1 + s := by linarith
    have k : (1 + s)⁻¹ * |b i| < a i := by
      rw [inv_mul_lt_iff₀ p]
      have : |b i| ≤ a i * s := by
        have := mul_le_mul_of_nonneg_left s1 (h i).le
        rwa [mul_inv_cancel_left₀ (h i).ne'] at this
      nlinarith [h i]
    have k1 := mul_le_mul_of_nonneg_left (le_abs_self (b i)) (inv_pos.2 p).le
    have k2 := mul_le_mul_of_nonneg_left (neg_abs_le (b i)) (inv_pos.2 p).le
    constructor <;> linarith

end basic

section glue

variable {m : ℕ} {V Φ V' Φ' : Type} [Fintype V] [Fintype Φ] [Fintype V'] [Fintype Φ'] {x : V → EV m} {l : Φ → EV m} {x' : V' → EV m} {l' : Φ' → EV m}
  (P : Pol x l) (P' : Pol x' l') {f0 : Φ} {f0' : Φ'} {r : ℝ} (hr : 0 < r) (hf : l' f0' = -(r • l f0))
  (k1 : ∀ v, l f0 ⬝ᵥ x v = 0 → ∃ (v' : V') (c : ℝ), 0 < c ∧ l' f0' ⬝ᵥ x' v' = 0 ∧ x v = c • x' v')
  (k2 : ∀ v', l' f0' ⬝ᵥ x' v' = 0 → ∃ (v : V) (c : ℝ), 0 < c ∧ l f0 ⬝ᵥ x v = 0 ∧ x' v' = c • x v)
  (s1 : ∀ f, f ≠ f0 → ∀ v', l' f0' ⬝ᵥ x' v' ≠ 0 → 0 < l f ⬝ᵥ x' v')
  (s2 : ∀ f', f' ≠ f0' → ∀ v, l f0 ⬝ᵥ x v ≠ 0 → 0 < l' f' ⬝ᵥ x v)

/-- the vertices of the union -/
def gx (x : V → EV m) (x' : V' → EV m) (l' : Φ' → EV m) (f0' : Φ') : V ⊕ {v' // l' f0' ⬝ᵥ x' v' ≠ 0} → EV m := Sum.elim x fun v' => x' v'.1

/-- the facet forms of the union -/
def gl (l : Φ → EV m) (l' : Φ' → EV m) (f0 : Φ) (f0' : Φ') : {f // f ≠ f0} ⊕ {f' // f' ≠ f0'} → EV m := Sum.elim (fun f => l f.1) fun f' => l' f'.1

include P P' hr hf k1 k2 s1 s2

omit P' hr hf k1 s2 in
theorem gl_nn1 {f : Φ} (h : f ≠ f0) (v' : V') : 0 ≤ l f ⬝ᵥ x' v' := by
  by_cases q : l' f0' ⬝ᵥ x' v' = 0
  · obtain ⟨v, c, c0, -, e⟩ := k2 v' q
    rw [e, dotProduct_smul]; exact mul_nonneg c0.le (P.nn f v)
  · exact (s1 f h v' q).le

omit P hr hf k2 s1 in
theorem gl_nn2 {f' : Φ'} (h : f' ≠ f0') (v : V) : 0 ≤ l' f' ⬝ᵥ x v := by
  by_cases q : l f0 ⬝ᵥ x v = 0
  · obtain ⟨v', c, c0, -, e⟩ := k1 v q
    rw [e, dotProduct_smul]; exact mul_nonneg c0.le (P'.nn f' v')
  · exact (s2 f' h v q).le

/-- a vertex of K: the tight forms of one side alone put y into the hyperplane of K -/
theorem gl_kv {v : V} (hv : l f0 ⬝ᵥ x v = 0) {y : EV m} (h1 : ∀ f, f ≠ f0 → l f ⬝ᵥ x v = 0 → l f ⬝ᵥ y = 0) (h2 : ∀ f', f' ≠ f0' → l' f' ⬝ᵥ x v = 0 → l' f' ⬝ᵥ y = 0)
    (e2 : ∃ f', f' ≠ f0' ∧ l' f' ⬝ᵥ x v = 0) : ¬ 0 < l f0 ⬝ᵥ y := by
  classical
  intro p
  obtain ⟨e, e0, he⟩ := small (ι := {f // l f ⬝ᵥ x v ≠ 0}) (fun f => l f.1 ⬝ᵥ x v) (fun f => l f.1 ⬝ᵥ y) fun f => pol_pos P f.2
  obtain ⟨c, c0, hc⟩ := P.comp (x v + e • y) fun f => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases q : l f ⬝ᵥ x v = 0
    · by_cases q' : f = f0
      · subst q'; rw [q, zero_add]; exact (mul_pos e0 p).le
      · rw [q, h1 f q' q, mul_zero, add_zero]
    · exact (he ⟨f, q⟩).1.le
  have a : 0 < l f0 ⬝ᵥ (x v + e • y) := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv, zero_add]; exact mul_pos e0 p
  obtain ⟨u, hu⟩ : ∃ u, 0 < c u * (l f0 ⬝ᵥ x u) := by
    by_contra q
    push Not at q
    rw [hc, dotProduct_sum] at a
    exact absurd a (not_lt.2 (Finset.sum_nonpos fun u _ => by rw [dotProduct_smul]; exact q u))
  have u0 : l f0 ⬝ᵥ x u ≠ 0 := fun q => by rw [q, mul_zero] at hu; exact lt_irrefl _ hu
  have cu : 0 < c u := (mul_pos_iff_of_pos_right (pol_pos P u0)).1 hu
  obtain ⟨f', f1, f2⟩ := e2
  have b : 0 < l' f' ⬝ᵥ (x v + e • y) := by
    rw [hc, dotProduct_sum]
    exact Finset.sum_pos' (fun w _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 w) (gl_nn2 P' k1 s2 f1 w)) ⟨u, Finset.mem_univ u, by rw [dotProduct_smul]; exact mul_pos cu (s2 f' f1 u u0)⟩
  rw [dotProduct_add, dotProduct_smul, f2, h2 f' f1 f2, smul_zero, add_zero] at b
  exact lt_irrefl _ b

/-- THE GLUE -/
theorem glue_pol2 (h3 : 3 ≤ m) [Fintype {v' // l' f0' ⬝ᵥ x' v' ≠ 0}] [Fintype {f // f ≠ f0}] [Fintype {f' // f' ≠ f0'}] : Pol (gx x x' l' f0') (gl l l' f0 f0') := by
  classical
  -- the same with the sides exchanged
  have hf' : l f0 = -(r⁻¹ • l' f0') := by rw [hf, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have ri := inv_pos.2 hr
  have fv : ∀ y, l' f0' ⬝ᵥ y = -(r * (l f0 ⬝ᵥ y)) := fun y => by rw [hf, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  -- a second facet at each vertex
  have two : ∀ {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m} (_ : Pol x l) (f0 : Φ) (v : V), ∃ f, f ≠ f0 ∧ l f ⬝ᵥ x v = 0 := by
    intro V Φ _ _ x l P f0 v
    by_contra q
    push Not at q
    obtain ⟨z, z1, z2⟩ : ∃ z : EV m, l f0 ⬝ᵥ z = 0 ∧ ∀ c : ℝ, z ≠ c • x v := by
      by_contra k
      push Not at k
      have a : LinearMap.ker (dotProductBilin ℝ ℝ (l f0)) ≤ Submodule.span ℝ {x v} := fun z hz => by
        obtain ⟨c, hc⟩ := k z hz
        exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
      have b := (Submodule.finrank_mono a).trans (rk1 (x v))
      have c := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ (l f0) : EV m →ₗ[ℝ] ℝ)
      have d := (LinearMap.range (dotProductBilin ℝ ℝ (l f0) : EV m →ₗ[ℝ] ℝ)).finrank_le
      rw [finrank_self] at d
      rw [finrank_fin_fun] at c
      omega
    obtain ⟨c, hc⟩ := P.kv v z fun f hf => by
      by_cases q' : f = f0
      · rw [q']; exact z1
      · exact absurd hf (q f q')
    exact z2 c hc
  have nn1 := fun f h => gl_nn1 (f0 := f0) P k2 s1 (f := f) h
  have nn2 := fun f' h => gl_nn2 (f0' := f0') P' k1 s2 (f' := f') h
  -- the common vertices, seen from the other side
  have k1' : ∀ {v}, l f0 ⬝ᵥ x v = 0 → l' f0' ⬝ᵥ x v = 0 := fun h => by rw [fv, h, mul_zero, neg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- signs
    rintro (f | f') (v | v')
    exacts [P.nn f.1 v, nn1 f.1 f.2 v'.1, nn2 f'.1 f'.2 v, P'.nn f'.1 v'.1]
  · -- a positive form
    refine ⟨∑ f, gl l l' f0 f0' f, fun w => ?_⟩
    rw [sum_dotProduct]
    have nn : ∀ f, 0 ≤ gl l l' f0 f0' f ⬝ᵥ gx x x' l' f0' w := by
      intro f
      rcases f with f | f' <;> rcases w with v | v'
      exacts [P.nn f.1 v, nn1 f.1 f.2 v'.1, nn2 f'.1 f'.2 v, P'.nn f'.1 v'.1]
    obtain ⟨z, hz⟩ : ∃ f, 0 < gl l l' f0 f0' f ⬝ᵥ gx x x' l' f0' w := by
      rcases w with v | v'
      · by_cases q : l f0 ⬝ᵥ x v = 0
        · obtain ⟨p, hp⟩ := P.pos
          by_contra k
          push Not at k
          obtain ⟨-, -, -, -, a, -⟩ := P.dc
          obtain ⟨f, hf⟩ := a v
          have : f ≠ f0 := fun e => hf (e ▸ q)
          exact hf (le_antisymm (k (.inl ⟨f, this⟩)) (P.nn f v))
        · obtain ⟨i⟩ : Nonempty V' := by
            by_contra h; rw [not_nonempty_iff] at h
            obtain ⟨i, -⟩ := P'.nz f0'; exact h.false i
          obtain ⟨f', f1, -⟩ := two P' f0' i
          exact ⟨.inr ⟨f', f1⟩, s2 f' f1 v q⟩
      · obtain ⟨i, -⟩ := P.nz f0
        obtain ⟨f, f1, -⟩ := two P f0 i
        exact ⟨.inl ⟨f, f1⟩, s1 f f1 v'.1 v'.2⟩
    exact Finset.sum_pos' (fun f _ => nn f) ⟨z, Finset.mem_univ z, hz⟩
  · -- no form is 0
    rintro (f | f')
    · obtain ⟨i, hi⟩ := P.nz f.1; exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := P'.nz f'.1
      by_cases q : l' f0' ⬝ᵥ x' i = 0
      · obtain ⟨v, c, c0, -, e⟩ := k2 i q
        rw [e, dotProduct_smul] at hi
        exact ⟨.inl v, (mul_pos_iff_of_pos_left c0).1 hi⟩
      · exact ⟨.inr ⟨i, q⟩, hi⟩
  · -- the vertices
    rintro (v | v') y h
    · by_cases q : l f0 ⬝ᵥ x v = 0
      · obtain ⟨v', c, c0, q', e⟩ := k1 v q
        have t1 : ∀ f, f ≠ f0 → l f ⬝ᵥ x v = 0 → l f ⬝ᵥ y = 0 := fun f hf ht => h (.inl ⟨f, hf⟩) ht
        have t2 : ∀ f', f' ≠ f0' → l' f' ⬝ᵥ x v = 0 → l' f' ⬝ᵥ y = 0 := fun f hf ht => h (.inr ⟨f, hf⟩) ht
        have e2 : ∃ f', f' ≠ f0' ∧ l' f' ⬝ᵥ x v = 0 := by
          obtain ⟨f', a, b⟩ := two P' f0' v'
          exact ⟨f', a, by rw [e, dotProduct_smul, b, smul_zero]⟩
        have a1 := gl_kv P P' hr hf k1 k2 s1 s2 q t1 t2 e2
        have a2 := gl_kv P P' hr hf k1 k2 s1 s2 q (y := -y) (fun f hf ht => by rw [dotProduct_neg, t1 f hf ht, neg_zero]) (fun f hf ht => by rw [dotProduct_neg, t2 f hf ht, neg_zero]) e2
        rw [dotProduct_neg] at a2
        refine P.kv v y fun f hf => ?_
        by_cases k : f = f0
        · rw [k]; linarith
        · exact t1 f k hf
      · refine P.kv v y fun f hf => ?_
        exact h (.inl ⟨f, fun k => q (k ▸ hf)⟩) hf
    · refine P'.kv v'.1 y fun f hf => ?_
      exact h (.inr ⟨f, fun k => v'.2 (k ▸ hf)⟩) hf
  · -- the facets
    rintro (f | f') y h
    · exact P.kf f.1 y fun v hv => h (.inl v) hv
    · refine P'.kf f'.1 y fun i hi => ?_
      by_cases q : l' f0' ⬝ᵥ x' i = 0
      · obtain ⟨v, c, c0, -, e⟩ := k2 i q
        rw [e, dotProduct_smul, smul_eq_mul] at hi ⊢
        have t : y ⬝ᵥ x v = 0 := h (.inl v) ((mul_eq_zero.1 hi).resolve_left c0.ne')
        rw [t, mul_zero]
      · exact h (.inr ⟨i, q⟩) hi
  · -- different vertices
    obtain ⟨p, hp⟩ := P.pos
    obtain ⟨p', hp'⟩ := P'.pos
    have cr : ∀ (v : V) (v' : V') (c : ℝ), l' f0' ⬝ᵥ x' v' ≠ 0 → x v ≠ c • x' v' := by
      intro v v' c hv' e
      obtain ⟨f, f1, -⟩ := two P f0 v
      have a := s1 f f1 v' hv'
      have b := P.nn f0 v
      have d := pol_pos P' hv'
      have b' := fv (x v)
      have c1 : 0 ≤ c := by
        by_contra k; push Not at k
        have := P.nn f v
        rw [e, dotProduct_smul, smul_eq_mul] at this
        nlinarith
      rw [e, dotProduct_smul, smul_eq_mul] at b'
      rw [e] at b
      have b2 : c * (l' f0' ⬝ᵥ x' v') = 0 := by nlinarith [mul_nonneg hr.le b, mul_nonneg c1 d.le]
      have c2 : c = 0 := (mul_eq_zero.1 b2).resolve_right hv'
      have := hp v
      rw [e, c2, zero_smul, dotProduct_zero] at this
      exact lt_irrefl _ this
    have cr' : ∀ (v : V) (v' : V') (c : ℝ), l' f0' ⬝ᵥ x' v' ≠ 0 → x' v' ≠ c • x v := by
      intro v v' c hv' e
      have c0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at e; rw [e, dotProduct_zero] at hv'; exact hv' rfl
      exact cr v v' c⁻¹ hv' (by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul])
    rintro (v | v') (w | w') c e
    · exact congrArg _ (P.iv v w c e)
    · exact absurd e (cr' v w'.1 c w'.2)
    · exact absurd e (cr w v'.1 c v'.2)
    · exact congrArg _ (Subtype.ext (P'.iv v'.1 w'.1 c e))
  · -- different facets
    have mix : ∀ (f : Φ) (f' : Φ') (c : ℝ), f ≠ f0 → f' ≠ f0' → l' f' ≠ c • l f := by
      intro f f' c h1 h2 e
      obtain ⟨i, i1, i2⟩ : ∃ i, l' f' ⬝ᵥ x' i = 0 ∧ l' f0' ⬝ᵥ x' i ≠ 0 := by
        by_contra k; push Not at k
        exact h2 (sub_eq P' k).symm
      have a := s1 f h1 i i2
      rw [e, smul_dotProduct, smul_eq_mul] at i1
      have c0 := (mul_eq_zero.1 i1).resolve_right a.ne'
      obtain ⟨j, hj⟩ := P'.nz f'
      rw [e, c0, zero_smul, zero_dotProduct] at hj
      exact lt_irrefl _ hj
    rintro (f | f') (g | g') c e
    · exact congrArg _ (Subtype.ext (P.jf f.1 g.1 c e))
    · exact absurd e (mix f.1 g'.1 c f.2 g'.2)
    · have e : l g.1 = c • l' f'.1 := e
      have c0 : c ≠ 0 := by
        rintro rfl
        obtain ⟨j, hj⟩ := P.nz g.1
        rw [e, zero_smul, zero_dotProduct] at hj; exact lt_irrefl _ hj
      exact absurd (show l' f'.1 = c⁻¹ • l g.1 by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul]) (mix g.1 f'.1 _ g.2 f'.2)
    · exact congrArg _ (Subtype.ext (P'.jf f'.1 g'.1 c e))
  · -- the cone
    intro y h
    have h1 : ∀ f, f ≠ f0 → 0 ≤ l f ⬝ᵥ y := fun f hf => h (.inl ⟨f, hf⟩)
    have h2 : ∀ f, f ≠ f0' → 0 ≤ l' f ⬝ᵥ y := fun f hf => h (.inr ⟨f, hf⟩)
    rcases le_total 0 (l f0 ⬝ᵥ y) with q | q
    · obtain ⟨c, c0, hc⟩ := P.comp y fun f => by by_cases k : f = f0; exacts [k ▸ q, h1 f k]
      refine ⟨Sum.elim c 0, ?_, ?_⟩
      · rintro (v | v'); exacts [c0 v, le_rfl]
      · rw [Fintype.sum_sum_type]; simp [gx, ← hc]
    · obtain ⟨c, c0, hc⟩ := P'.comp y fun f => by
        by_cases k : f = f0'
        · rw [k, fv]; nlinarith
        · exact h2 f k
      -- each vertex of the second cone is a nonnegative combination of the new list
      have lin : ∀ v', ∃ a : V ⊕ {v' // l' f0' ⬝ᵥ x' v' ≠ 0} → ℝ, (∀ i, 0 ≤ a i) ∧ x' v' = ∑ i, a i • gx x x' l' f0' i := by
        intro v'
        by_cases k : l' f0' ⬝ᵥ x' v' = 0
        · obtain ⟨v, c, c0, -, e⟩ := k2 v' k
          refine ⟨Pi.single (.inl v) c, fun i => ?_, ?_⟩
          · by_cases j : i = .inl v
            · rw [j, Pi.single_eq_same]; exact c0.le
            · rw [Pi.single_eq_of_ne j]
          · rw [Finset.sum_eq_single (.inl v) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]; exact e
        · refine ⟨Pi.single (.inr ⟨v', k⟩) 1, fun i => ?_, ?_⟩
          · by_cases j : i = .inr ⟨v', k⟩
            · rw [j, Pi.single_eq_same]; exact zero_le_one
            · rw [Pi.single_eq_of_ne j]
          · rw [Finset.sum_eq_single (.inr ⟨v', k⟩) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_smul]; rfl
      choose a a0 ha using lin
      refine ⟨fun i => ∑ v', c v' * a v' i, fun i => Finset.sum_nonneg fun v' _ => mul_nonneg (c0 v') (a0 v' i), ?_⟩
      rw [hc]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      conv_lhs => rw [ha v', Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

end glue

section stack

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

/-- g is a neighbour of f0: no third facet contains the common face; read from the table -/
def Rdg (Z : Φ → V → Prop) (f0 g : Φ) : Prop := g ≠ f0 ∧ ∀ h, (∀ v, Z f0 v → Z g v → Z h v) → h = f0 ∨ h = g

/-- the table of the forms -/
def tb (x : V → EV m) (l : Φ → EV m) (f : Φ) (v : V) : Prop := l f ⬝ᵥ x v = 0

variable (P : Pol x l) (f0 : Φ)

include P

/-- the forms that vanish on a ridge -/
theorem rdg_kf {g : Φ} (R : Rdg (tb x l) f0 g) {y : EV m} (h : ∀ v, l f0 ⬝ᵥ x v = 0 → l g ⬝ᵥ x v = 0 → y ⬝ᵥ x v = 0) : ∃ a b : ℝ, y = a • l f0 + b • l g := by
  classical
  obtain ⟨e, e0, he⟩ := small (ι := {v // ¬ (l f0 ⬝ᵥ x v = 0 ∧ l g ⬝ᵥ x v = 0)}) (fun v => l f0 ⬝ᵥ x v.1 + l g ⬝ᵥ x v.1) (fun v => y ⬝ᵥ x v.1) fun v => by
    have a := P.nn f0 v.1; have b := P.nn g v.1
    rcases a.eq_or_lt with q | q
    · rcases b.eq_or_lt with q' | q'
      · exact absurd ⟨q.symm, q'.symm⟩ v.2
      · linarith
    · linarith
  have nn : ∀ v, 0 ≤ (l f0 + l g + e • y) ⬝ᵥ x v := fun v => by
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases q : l f0 ⬝ᵥ x v = 0 ∧ l g ⬝ᵥ x v = 0
    · rw [q.1, q.2, h v q.1 q.2]; simp
    · exact (he ⟨v, q⟩).1.le
  obtain ⟨c, c0, hc⟩ := pol_dual P nn
  have z : ∀ f, f ≠ f0 → f ≠ g → c f = 0 := by
    intro f h1 h2
    by_contra k
    have cf : 0 < c f := lt_of_le_of_ne (c0 f) (Ne.symm k)
    have : ∀ v, l f0 ⬝ᵥ x v = 0 → l g ⬝ᵥ x v = 0 → l f ⬝ᵥ x v = 0 := fun v a b => by
      have q := congrArg (· ⬝ᵥ x v) hc
      simp only [add_dotProduct, smul_dotProduct, a, b, h v a b, smul_zero, add_zero, sum_dotProduct] at q
      have q2 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (P.nn f v)).1 q.symm f (Finset.mem_univ f)
      exact (mul_eq_zero.1 q2).resolve_left k
    rcases R.2 f this with q | q
    exacts [h1 q, h2 q]
  have s : ∑ f, c f • l f = c f0 • l f0 + c g • l g := by
    rw [← Finset.sum_subset (Finset.subset_univ {f0, g}) fun f _ hf => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
      rw [z f hf.1 hf.2, zero_smul]]
    exact Finset.sum_pair R.1.symm
  rw [s] at hc
  refine ⟨e⁻¹ * (c f0 - 1), e⁻¹ * (c g - 1), ?_⟩
  have : e • y = (c f0 - 1) • l f0 + (c g - 1) • l g := by rw [sub_smul, sub_smul, one_smul, one_smul]; linear_combination (exp := 1) hc
  calc y = e⁻¹ • e • y := by rw [smul_smul, inv_mul_cancel₀ e0.ne', one_smul]
    _ = _ := by rw [this, smul_add, smul_smul, smul_smul]

/-- a point of the relative interior of the facet -/
theorem fac_int : ∃ p : EV m, l f0 ⬝ᵥ p = 0 ∧ ∀ g, g ≠ f0 → 0 < l g ⬝ᵥ p := by
  classical
  refine ⟨∑ v, if l f0 ⬝ᵥ x v = 0 then x v else 0, ?_, fun g hg => ?_⟩
  · rw [dotProduct_sum]; exact Finset.sum_eq_zero fun v _ => by split_ifs with q; exacts [q, dotProduct_zero _]
  · rw [dotProduct_sum]
    obtain ⟨v, a, b⟩ : ∃ v, l f0 ⬝ᵥ x v = 0 ∧ l g ⬝ᵥ x v ≠ 0 := by
      by_contra k; push Not at k; exact hg (sub_eq P k)
    refine Finset.sum_pos' (fun v _ => by split_ifs; exacts [P.nn g v, (dotProduct_zero _).ge]) ⟨v, Finset.mem_univ v, ?_⟩
    rw [ite_eq_left a]; exact pol_pos P b

/-- THE CONE OF A FACET is cut out of its hyperplane by the neighbours -/
theorem facet_cone {z : EV m} (h0 : l f0 ⬝ᵥ z = 0) (h : ∀ g, Rdg (tb x l) f0 g → 0 ≤ l g ⬝ᵥ z) : ∀ g, 0 ≤ l g ⬝ᵥ z := by
  classical
  -- sets of neighbours that cut out the cone
  let Ok : Finset Φ → Prop := fun G => f0 ∉ G ∧ ∀ z, l f0 ⬝ᵥ z = 0 → (∀ g ∈ G, 0 ≤ l g ⬝ᵥ z) → ∀ g, 0 ≤ l g ⬝ᵥ z
  have ex : ∃ G, Ok G := ⟨Finset.univ.erase f0, Finset.notMem_erase f0 _, fun z h0 h g => by
    by_cases q : g = f0
    · rw [q, h0]
    · exact h g (Finset.mem_erase.2 ⟨q, Finset.mem_univ g⟩)⟩
  obtain ⟨G, hG, hmin⟩ := WellFounded.has_min (InvImage.wf Finset.card Nat.lt_wfRel.wf) {G | Ok G} ex
  obtain ⟨p, p0, pp⟩ := fac_int P f0
  refine hG.2 z h0 fun g hg => h g ?_
  have gne : g ≠ f0 := fun q => hG.1 (q ▸ hg)
  -- g is needed
  obtain ⟨u, u0, u1, u2⟩ : ∃ u, l f0 ⬝ᵥ u = 0 ∧ (∀ g' ∈ G, g' ≠ g → 0 ≤ l g' ⬝ᵥ u) ∧ l g ⬝ᵥ u < 0 := by
    by_contra k
    push Not at k
    refine hmin (G.erase g) ⟨fun q => hG.1 (Finset.mem_of_mem_erase q), fun z h0 h => hG.2 z h0 fun g' hg' => ?_⟩ (Finset.card_erase_lt_of_mem hg)
    by_cases q : g' = g
    · rw [q]; exact k z h0 fun g' a b => h g' (Finset.mem_erase.2 ⟨b, a⟩)
    · exact h g' (Finset.mem_erase.2 ⟨q, hg'⟩)
  -- the point of the ridge
  let q : EV m := (-(l g ⬝ᵥ u)) • p + (l g ⬝ᵥ p) • u
  have gp := pp g gne
  have q0 : l f0 ⬝ᵥ q = 0 := by simp only [q, dotProduct_add, dotProduct_smul, p0, u0, smul_zero, add_zero]
  have q1 : l g ⬝ᵥ q = 0 := by simp only [q, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have q2 : ∀ g' ∈ G, g' ≠ g → 0 < l g' ⬝ᵥ q := fun g' a b => by
    simp only [q, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.2 u2) (pp g' fun k => hG.1 (k ▸ a))) (mul_nonneg gp.le (u1 g' a b))
  have qn := hG.2 q q0 fun g' a => by
    by_cases b : g' = g
    · rw [b, q1]
    · exact (q2 g' a b).le
  refine ⟨gne, fun f hf => ?_⟩
  by_contra k
  push Not at k
  -- f vanishes at q
  have fq : l f ⬝ᵥ q = 0 := by
    obtain ⟨c, c0, hc⟩ := P.comp q qn
    have t : ∀ f', l f' ⬝ᵥ q = 0 → ∀ v, c v * (l f' ⬝ᵥ x v) = 0 := fun f' e v => by
      rw [hc, dotProduct_sum] at e
      simp only [dotProduct_smul, smul_eq_mul] at e
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (c0 v) (P.nn f' v)).1 e v (Finset.mem_univ v)
    rw [hc, dotProduct_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    by_cases cv : c v = 0
    · rw [cv, zero_mul]
    · rw [hf v ((mul_eq_zero.1 (t f0 q0 v)).resolve_left cv) ((mul_eq_zero.1 (t g q1 v)).resolve_left cv), mul_zero]
  -- so f >= 0 on the half space of g
  have half : ∀ w, l f0 ⬝ᵥ w = 0 → 0 ≤ l g ⬝ᵥ w → 0 ≤ l f ⬝ᵥ w := by
    intro w w0 w1
    obtain ⟨e, e0, he⟩ := small (ι := {g' // g' ∈ G ∧ g' ≠ g}) (fun g' => l g'.1 ⬝ᵥ q) (fun g' => l g'.1 ⬝ᵥ w) fun g' => q2 g'.1 g'.2.1 g'.2.2
    have := hG.2 (q + e • w) (by rw [dotProduct_add, dotProduct_smul, q0, w0, smul_zero, add_zero]) (fun g' a => by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases b : g' = g
      · rw [b, q1, zero_add]; exact mul_nonneg e0.le w1
      · exact (he ⟨g', a, b⟩).1.le) f
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, fq, zero_add] at this
    exact (mul_nonneg_iff_of_pos_left e0).1 this
  -- f is a combination of f0 and g
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, l f = a • l f0 + b • l g := by
    have n0 : l f0 ⬝ᵥ l f0 ≠ 0 := fun e => by
      obtain ⟨i, hi⟩ := P.nz f0
      rw [dotProduct_self_eq_zero.1 e, zero_dotProduct] at hi; exact lt_irrefl _ hi
    let b := (l f ⬝ᵥ p) / (l g ⬝ᵥ p)
    have on : ∀ w, l f0 ⬝ᵥ w = 0 → l f ⬝ᵥ w = b * (l g ⬝ᵥ w) := fun w w0 => by
      let w' := w - ((l g ⬝ᵥ w) / (l g ⬝ᵥ p)) • p
      have e0 : l f0 ⬝ᵥ w' = 0 := by simp only [w', dotProduct_sub, dotProduct_smul, w0, p0, smul_zero, sub_zero]
      have e1 : l g ⬝ᵥ w' = 0 := by simp only [w', dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [div_mul_cancel₀ _ gp.ne', sub_self]
      have e2 := half w' e0 e1.ge
      have e3 := half (-w') (by rw [dotProduct_neg, e0, neg_zero]) (by rw [dotProduct_neg, e1, neg_zero])
      rw [dotProduct_neg] at e3
      have e4 : l f ⬝ᵥ w' = 0 := by linarith
      simp only [w', dotProduct_sub, dotProduct_smul, smul_eq_mul] at e4
      simp only [b]; rw [sub_eq_zero] at e4; rw [e4]; ring
    let d := l f - b • l g
    refine ⟨(l f0 ⬝ᵥ d) / (l f0 ⬝ᵥ l f0), b, ?_⟩
    have z : d - ((l f0 ⬝ᵥ d) / (l f0 ⬝ᵥ l f0)) • l f0 = 0 := by
      set z := d - ((l f0 ⬝ᵥ d) / (l f0 ⬝ᵥ l f0)) • l f0 with hz
      have z0 : l f0 ⬝ᵥ z = 0 := by rw [hz, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ n0, sub_self]
      have z1 : d ⬝ᵥ z = 0 := by simp only [d, sub_dotProduct, smul_dotProduct, smul_eq_mul]; rw [on z z0, sub_self]
      apply dotProduct_self_eq_zero.1
      conv_lhs => rw [hz, sub_dotProduct, smul_dotProduct]
      rw [← hz, z1, z0, smul_zero, sub_zero]
    rw [← sub_eq_zero.1 z]; simp only [d]; rw [sub_add_cancel]
  have v1 : ∀ v, l f ⬝ᵥ x v = a * (l f0 ⬝ᵥ x v) + b * (l g ⬝ᵥ x v) := fun v => by rw [hab, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  have b0 : 0 < b := by
    have := pp f k.1
    rw [hab, add_dotProduct, smul_dotProduct, smul_dotProduct, p0, smul_zero, zero_add, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_right gp).1 this
  rcases lt_trichotomy a 0 with a0 | a0 | a0
  · -- the facet g is in f0
    apply gne
    refine (sub_eq P (f := g) (g := f0) fun v hv => ?_).symm
    have e := v1 v; rw [hv, mul_zero, add_zero] at e
    have := P.nn f v; have := P.nn f0 v
    nlinarith
  · apply k.2
    exact P.jf g f b (by rw [hab, a0, zero_smul, zero_add])
  · apply k.2
    refine (sub_eq P (f := f) (g := g) fun v hv => ?_).symm
    have e := v1 v; rw [hv] at e
    have h1 := mul_nonneg a0.le (P.nn f0 v); have h2 := mul_nonneg b0.le (P.nn g v)
    exact (mul_eq_zero.1 (le_antisymm (by linarith) h2 : b * (l g ⬝ᵥ x v) = 0)).resolve_left b0.ne'

/-! ## 3. A point beyond one facet -/
/-- a vertex of f0 is in a ridge of f0 -/
theorem vtx_rdg (h3 : 3 ≤ m) {v : V} (hv : l f0 ⬝ᵥ x v = 0) : ∃ g, Rdg (tb x l) f0 g ∧ l g ⬝ᵥ x v = 0 := by
  classical
  by_contra k
  push Not at k
  -- a second direction in the hyperplane
  obtain ⟨z, z1, z2⟩ : ∃ z : EV m, l f0 ⬝ᵥ z = 0 ∧ ∀ c : ℝ, z ≠ c • x v := by
    by_contra k
    push Not at k
    have a : LinearMap.ker (dotProductBilin ℝ ℝ (l f0)) ≤ Submodule.span ℝ {x v} := fun z hz => by
      obtain ⟨c, hc⟩ := k z hz
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    have b := (Submodule.finrank_mono a).trans (rk1 (x v))
    have c := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ (l f0) : EV m →ₗ[ℝ] ℝ)
    have d := (LinearMap.range (dotProductBilin ℝ ℝ (l f0) : EV m →ₗ[ℝ] ℝ)).finrank_le
    rw [finrank_self] at d
    rw [finrank_fin_fun] at c
    omega
  obtain ⟨e, e0, he⟩ := small (ι := {g // Rdg (tb x l) f0 g}) (fun g => l g.1 ⬝ᵥ x v) (fun g => l g.1 ⬝ᵥ z) fun g => pol_pos P (k g.1 g.2)
  have a1 := facet_cone P f0 (z := x v + e • z) (by rw [dotProduct_add, dotProduct_smul, hv, z1, smul_zero, add_zero]) fun g hg => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact (he ⟨g, hg⟩).1.le
  have a2 := facet_cone P f0 (z := x v - e • z) (by rw [dotProduct_sub, dotProduct_smul, hv, z1, smul_zero, sub_zero]) fun g hg => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; exact (he ⟨g, hg⟩).2.le
  obtain ⟨c, hc⟩ := P.kv v z fun g hg => by
    have b1 := a1 g; have b2 := a2 g
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hg, zero_add] at b1
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hg, zero_sub] at b2
    exact (mul_eq_zero.1 (le_antisymm (by linarith) b1)).resolve_left e0.ne'
  exact z2 c hc

variable {w : EV m} (hw : l f0 ⬝ᵥ w < 0) (hw' : ∀ f, f ≠ f0 → 0 < l f ⬝ᵥ w)

/-- the form of the pyramid over the ridge of f0 and g -/
def rf (l : Φ → EV m) (f0 : Φ) (w : EV m) (g : Φ) : EV m := (-(l f0 ⬝ᵥ w)) • l g + (l g ⬝ᵥ w) • l f0

include hw hw'

end stack

end PT4.Jl
