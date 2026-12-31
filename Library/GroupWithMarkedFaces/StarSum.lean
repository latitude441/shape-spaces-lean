/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Cutcone
public import Library.FacesAnyDim.FamilySum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.2. Written from the Lean proof.

At each vertex x_p, p in a set of simple vertices, a block is glued. In the coordinates that are used the block has the vertex -x_p, and its forms at this vertex are the forms of the polytope at x_p.
val. All forms are >= 0 at all vertices, with the zeros of the table: a form of the polytope is, at a vertex of the block at p, a form of the block at its corner, or it is positive; a form of a block is positive at each vertex that is not in this block.
comp. Let all forms be >= 0 at y. Then y is a sum of a_u x_u with a_u >= 0 over the vertices of the polytope. For each p the forms of the block at p are >= 0 at y, so y + e_p x_p is a sum of non-negative multiples of the other vertices of the block, for some e_p >= 0. If some e_p is 0, this is the wanted sum. If not, multiply the equation for p by a_p/e_p and add all of them to the first equation. The terms a_p x_p go out, and (1 + the sum of the a_p/e_p) y is a sum of non-negative multiples of vertices of the new polytope.
kfl. Let a form f be 0 at all vertices of the sum that are on the facet j at x_p. There is a point z of the sum on this facet with f(z) = 0 at which all forms of the block are positive. For a small c > 0 all forms are >= 0 at z + c x_p. So this vector is a sum of non-negative multiples of vertices on the facet, and f is 0 at them; so f(x_p) = 0. Thus a facet is determined by its vertices.

=== STATEMENTS
* StarD.pol : The polytope with blocks glued at many simple vertices is a polytope: its vertices are the vertices that stay and the other vertices of the blocks, and its facet forms are the forms of the polytope and the other forms of the blocks.
* StarD.tab : The table of the zeros of these forms at these vertices is the expected one.
-/

/-! # Group with marked faces: star sum

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm

variable {m : ℕ} {Γ V0 V' Φ0 K' J : Type} [Fintype Γ] [Fintype V0] [Fintype V'] [Fintype Φ0] [Fintype K'] [Fintype J]

/-- the vertices and the forms of the sum: at each vertex p in Γ of one polytope a block is glued -/
def stX (x0 : Γ ⊕ V0 → EV m) (b : Γ → Option V' → EV m) : V0 ⊕ Γ × V' → EV m := Sum.elim (fun v => x0 (.inr v)) fun p => b p.1 (some p.2)

def stL (l0 : Φ0 → EV m) (c : Γ → J ⊕ K' → EV m) : Φ0 ⊕ Γ × K' → EV m := Sum.elim l0 fun p => c p.1 (.inr p.2)

/-- the hypotheses: block p has the vertex - x0 p, its forms at that vertex are the forms of the polytope at p, all others see the rest from one side -/
structure StarD (x0 : Γ ⊕ V0 → EV m) (l0 : Φ0 → EV m) (b : Γ → Option V' → EV m) (c : Γ → J ⊕ K' → EV m) (fa : Γ → J → Φ0) : Prop where
  P : Pol x0 l0
  Q : ∀ p, Pol (b p) (c p)
  z : ∀ p f, l0 f ⬝ᵥ x0 (.inl p) = 0 ↔ ∃ j, fa p j = f
  lh : ∀ p j, c p (.inl j) = l0 (fa p j)
  v0 : ∀ p, b p none = -x0 (.inl p)
  k0 : ∀ p k, 0 < c p (.inr k) ⬝ᵥ b p none
  k1 : ∀ p k v, 0 < c p (.inr k) ⬝ᵥ x0 (.inr v)
  k2 : ∀ p p' k v, p' ≠ p → 0 < c p (.inr k) ⬝ᵥ b p' (some v)
  l1 : ∀ p f v, (∀ j, fa p j ≠ f) → 0 < l0 f ⬝ᵥ b p (some v)
  two : ∀ p j, ∃ u, u ≠ .inl p ∧ l0 (fa p j) ⬝ᵥ x0 u = 0
  exh : ∀ p j, ∃ v, c p (.inl j) ⬝ᵥ b p (some v) = 0
  jn : Nonempty J
  gn : Nonempty Γ
  vn : Nonempty V0

variable {x0 : Γ ⊕ V0 → EV m} {l0 : Φ0 → EV m} {b : Γ → Option V' → EV m} {c : Γ → J ⊕ K' → EV m} {fa : Γ → J → Φ0} (S : StarD x0 l0 b c fa)

include S

theorem StarD.h0 (p j) : c p (.inl j) ⬝ᵥ b p none = 0 := by rw [S.lh, S.v0, dotProduct_neg, (S.z p _).2 ⟨j, rfl⟩, neg_zero]

theorem StarD.exk (p v) : ∃ k, c p (.inr k) ⬝ᵥ b p (some v) = 0 := by
  by_contra h; push Not at h
  obtain ⟨t, ht⟩ := (S.Q p).kv (some v) (b p none) fun f hf => by
    rcases f with j | k
    · exact S.h0 p j
    · exact absurd hf (h k)
  exact absurd ((S.Q p).iv _ _ t ht) (by simp)

/-- the values of the forms -/
theorem StarD.val (f u) : 0 ≤ stL l0 c f ⬝ᵥ stX x0 b u := by
  classical
  rcases f with f | ⟨p, k⟩ <;> rcases u with v | ⟨p', v⟩
  · exact S.P.nn _ _
  · by_cases h : ∃ j, fa p' j = f
    · obtain ⟨j, rfl⟩ := h
      show 0 ≤ l0 _ ⬝ᵥ b p' (some v); rw [← S.lh]; exact (S.Q p').nn _ _
    · push Not at h; exact (S.l1 p' f v h).le
  · exact (S.k1 p k v).le
  · by_cases h : p' = p
    · subst h; exact (S.Q p').nn _ _
    · exact (S.k2 p p' k v h).le

theorem StarD.comp (y : EV m) (hy : ∀ f, 0 ≤ stL l0 c f ⬝ᵥ y) : ∃ d : V0 ⊕ Γ × V' → ℝ, (∀ i, 0 ≤ d i) ∧ y = ∑ i, d i • stX x0 b i := by
  classical
  obtain ⟨a, a0, ha⟩ := S.P.comp y fun f => hy (.inl f)
  have hb : ∀ p, ∃ e : Option V' → ℝ, (∀ i, 0 ≤ e i) ∧ y = ∑ i, e i • b p i := fun p => (S.Q p).comp y (by
    rintro (j | k)
    · rw [S.lh]; exact hy (.inl _)
    · exact hy (.inr (p, k)))
  choose e e0 he using hb
  have he' : ∀ p, y + e p none • x0 (.inl p) = ∑ v, e p (some v) • b p (some v) := fun p => by
    conv_lhs => rw [he p]
    rw [Fintype.sum_option, S.v0, smul_neg]; abel
  by_cases h : ∃ p, e p none = 0
  · obtain ⟨p, hp⟩ := h
    refine ⟨Sum.elim (fun _ => 0) fun q => if q.1 = p then e p (some q.2) else 0, by rintro (v | q); exacts [le_rfl, by simp only [Sum.elim_inr]; split_ifs; exacts [e0 _ _, le_rfl]], ?_⟩
    have := he' p
    rw [hp, zero_smul, add_zero] at this
    rw [Fintype.sum_sum_type, this, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, ite_smul]
    rw [Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun v _ => ite_eq_right hq) (by simp)]
    exact Finset.sum_congr rfl fun v _ => (ite_eq_left rfl).symm
  · push Not at h
    have ep : ∀ p, 0 < e p none := fun p => lt_of_le_of_ne (e0 _ _) (h p).symm
    obtain ⟨t, ht⟩ : ∃ t, t = 1 + ∑ p, a (.inl p) * (e p none)⁻¹ := ⟨_, rfl⟩
    have tp : 0 < t := by rw [ht]; exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => mul_nonneg (a0 _) (inv_nonneg.2 (ep p).le))
    refine ⟨Sum.elim (fun v => t⁻¹ * a (.inr v)) fun q => t⁻¹ * (a (.inl q.1) * (e q.1 none)⁻¹ * e q.1 (some q.2)), by
      rintro (v | q)
      exacts [mul_nonneg (inv_nonneg.2 tp.le) (a0 _), mul_nonneg (inv_nonneg.2 tp.le) (mul_nonneg (mul_nonneg (a0 _) (inv_nonneg.2 (ep _).le)) (e0 _ _))], ?_⟩
    have key : t • y = ∑ v, a (.inr v) • x0 (.inr v) + ∑ p, (a (.inl p) * (e p none)⁻¹) • ∑ v, e p (some v) • b p (some v) := by
      have h1 : y - ∑ p, a (.inl p) • x0 (.inl p) = ∑ v, a (.inr v) • x0 (.inr v) := by
        conv_lhs => rw [ha]
        rw [Fintype.sum_sum_type]; abel
      have h2 : ∑ p, (a (.inl p) * (e p none)⁻¹) • ∑ v, e p (some v) • b p (some v) = ∑ p, ((a (.inl p) * (e p none)⁻¹) • y + a (.inl p) • x0 (.inl p)) := Finset.sum_congr rfl fun p _ => by
        rw [← he' p, smul_add, smul_smul, inv_mul_cancel_right₀ (ep p).ne']
      rw [← h1, h2, ht, add_smul, one_smul, Finset.sum_smul, Finset.sum_add_distrib]; abel
    have : y = t⁻¹ • t • y := by rw [smul_smul, inv_mul_cancel₀ tp.ne', one_smul]
    rw [this, key, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, stX, smul_add, Finset.smul_sum, smul_smul]

theorem StarD.kfl (p : Γ) (j : J) (y : EV m) (hy : ∀ u, l0 (fa p j) ⬝ᵥ stX x0 b u = 0 → y ⬝ᵥ stX x0 b u = 0) : y ⬝ᵥ x0 (.inl p) = 0 := by
  classical
  -- a point on the facet that all forms of the blocks see from one side
  obtain ⟨q, q1, q2, q3, q4⟩ : ∃ q : EV m, l0 (fa p j) ⬝ᵥ q = 0 ∧ y ⬝ᵥ q = 0 ∧ (∀ f, 0 ≤ l0 f ⬝ᵥ q) ∧ ∀ p' k, 0 < c p' (.inr k) ⬝ᵥ q := by
    obtain ⟨u, u1, u2⟩ := S.two p j
    rcases u with p2 | v
    · have np : p2 ≠ p := fun h => u1 (by rw [h])
      obtain ⟨j2, h2⟩ := (S.z p2 _).1 u2
      obtain ⟨v1, w1⟩ := S.exh p j
      obtain ⟨v2, w2⟩ := S.exh p2 j2
      rw [S.lh] at w1 w2
      rw [h2] at w2
      have y1 : y ⬝ᵥ b p (some v1) = 0 := hy (.inr (p, v1)) w1
      have y2 : y ⬝ᵥ b p2 (some v2) = 0 := hy (.inr (p2, v2)) w2
      refine ⟨b p (some v1) + b p2 (some v2), by rw [dotProduct_add, w1, w2, add_zero], by rw [dotProduct_add, y1, y2, add_zero], fun f => ?_, fun p' k => ?_⟩
      · rw [dotProduct_add]; exact add_nonneg (S.val (.inl f) (.inr (p, v1))) (S.val (.inl f) (.inr (p2, v2)))
      · rw [dotProduct_add]
        by_cases h : p = p'
        · exact add_pos_of_nonneg_of_pos (S.val (.inr (p', k)) (.inr (p, v1))) (S.k2 p' p2 k v2 (by rw [← h]; exact np))
        · exact add_pos_of_pos_of_nonneg (S.k2 p' p k v1 h) (S.val (.inr (p', k)) (.inr (p2, v2)))
    · exact ⟨x0 (.inr v), u2, hy (.inl v) u2, fun f => S.P.nn _ _, fun p' k => S.k1 p' k v⟩
  obtain ⟨ε, ε0, he⟩ := PT4.Sm2.small (fun f : Φ0 ⊕ Γ × K' => stL l0 c f ⬝ᵥ q) (fun f => stL l0 c f ⬝ᵥ x0 (.inl p)) (by
    rintro (f | ⟨p', k⟩)
    · exact ⟨q3 f, fun _ => S.P.nn _ _⟩
    · exact ⟨(q4 p' k).le, fun h => absurd h (q4 p' k).ne'⟩)
  have hv' : ∀ t : EV m, t ⬝ᵥ (q + ε • x0 (.inl p)) = t ⬝ᵥ q + ε * (t ⬝ᵥ x0 (.inl p)) := fun t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  obtain ⟨d, d0, hd⟩ := S.comp (q + ε • x0 (.inl p)) fun f => by rw [hv']; exact he f
  have val : ∀ t : EV m, t ⬝ᵥ (q + ε • x0 (.inl p)) = ∑ j, d j * (t ⬝ᵥ stX x0 b j) := fun t => by rw [hd, dotProduct_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
  have z := val (l0 (fa p j))
  rw [hv', q1, (S.z p _).2 ⟨j, rfl⟩, mul_zero, add_zero] at z
  have z' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (d0 i) (S.val (.inl (fa p j)) i)).1 z.symm
  have : y ⬝ᵥ (q + ε • x0 (.inl p)) = 0 := by
    rw [val]; refine Finset.sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.1 (z' i hi) with h | h
    · rw [h, zero_mul]
    · rw [hy i h, mul_zero]
  rw [hv', q2, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_left ε0.ne'

/-- THE SUM AT MANY VERTICES -/
theorem StarD.pol : Pol (stX x0 b) (stL l0 c) := by
  classical
  obtain ⟨v0⟩ := S.vn
  obtain ⟨p0⟩ := S.gn
  obtain ⟨j0⟩ := S.jn
  obtain ⟨w0, -⟩ := S.exh p0 j0
  have exkv : ∀ p k, ∃ v, c p (.inr k) ⬝ᵥ b p (some v) = 0 := fun p k => by
    by_contra h; push Not at h
    -- all vectors are multiples of the form k: the forms j0 and k would be parallel
    obtain ⟨t, ht⟩ := (S.Q p).kf (.inr k) (c p (.inl j0)) fun u hu => by
      rcases u with _ | v
      · exact absurd hu (S.k0 p k).ne'
      · exact absurd hu (h v)
    exact absurd ((S.Q p).jf _ _ t ht) (by simp)
  refine ⟨S.val, ?_, ?_, ?_, ?_, ?_, ?_, S.comp⟩
  · refine ⟨∑ f, l0 f, ?_⟩
    rintro (v | ⟨p, v⟩) <;> rw [sum_dotProduct]
    · obtain ⟨f, hf⟩ := S.P.dc.zx (.inr v)
      exact Finset.sum_pos' (fun f _ => S.P.nn _ _) ⟨f, Finset.mem_univ f, lt_of_le_of_ne (S.P.nn _ _) hf.symm⟩
    · obtain ⟨f, hf⟩ := S.P.dc.zx (.inl p)
      refine Finset.sum_pos' (fun f _ => S.val (.inl f) (.inr (p, v))) ⟨f, Finset.mem_univ f, S.l1 p f v fun j hj => hf ((S.z p f).2 ⟨j, hj⟩)⟩
  · rintro (f | ⟨p, k⟩)
    · by_cases h : ∃ j, fa p0 j = f
      · obtain ⟨j, rfl⟩ := h
        obtain ⟨i, hi⟩ := (S.Q p0).nz (.inl j)
        rcases i with _ | v
        · rw [S.h0] at hi; exact absurd hi (lt_irrefl _)
        · exact ⟨.inr (p0, v), by rw [S.lh] at hi; exact hi⟩
      · push Not at h; exact ⟨.inr (p0, w0), S.l1 p0 f w0 h⟩
    · exact ⟨.inl v0, S.k1 p k v0⟩
  · rintro (v | ⟨p, v⟩) y hy
    · exact S.P.kv (.inr v) y fun f hf => hy (.inl f) hf
    · refine (S.Q p).kv (some v) y fun f hf => ?_
      rcases f with j | k
      · rw [S.lh] at hf ⊢; exact hy (.inl _) hf
      · exact hy (.inr (p, k)) hf
  · rintro (f | ⟨p, k⟩) y hy
    · refine S.P.kf f y fun u hu => ?_
      rcases u with p | v
      · obtain ⟨j, rfl⟩ := (S.z p f).1 hu; exact S.kfl p j y hy
      · exact hy (.inl v) hu
    · refine (S.Q p).kf (.inr k) y fun u hu => ?_
      rcases u with _ | v
      · exact absurd hu (S.k0 p k).ne'
      · exact hy (.inr (p, v)) hu
  · rintro (v | ⟨p, v⟩) (w | ⟨p', w⟩) t h
    · exact congrArg Sum.inl (Sum.inr.inj (S.P.iv _ _ t h))
    · obtain ⟨k, hk⟩ := S.exk p' w
      by_cases t0 : t = 0
      · have h : b p' (some w) = t • x0 (.inr v) := h
        rw [t0, zero_smul] at h
        obtain ⟨q, hq⟩ := (S.Q p').pos; have := hq (some w); rw [h, dotProduct_zero] at this; exact absurd this (lt_irrefl _)
      · have h : b p' (some w) = t • x0 (.inr v) := h
        rw [h, dotProduct_smul, smul_eq_mul] at hk
        exact absurd ((mul_eq_zero.1 hk).resolve_left t0) (S.k1 p' k v).ne'
    · obtain ⟨k, hk⟩ := S.exk p v
      have h : x0 (.inr w) = t • b p (some v) := h
      have := S.k1 p k w; rw [h, dotProduct_smul, hk, smul_zero] at this; exact absurd this (lt_irrefl _)
    · have h : b p' (some w) = t • b p (some v) := h
      by_cases e : p' = p
      · subst e; have := (S.Q p').iv _ _ t h; rw [Option.some_injective _ this]
      · obtain ⟨k, hk⟩ := S.exk p v
        have := S.k2 p p' k w e; rw [h, dotProduct_smul, hk, smul_zero] at this; exact absurd this (lt_irrefl _)
  · -- different forms
    have a1 : ∀ p f k (t : ℝ), c p (.inr k) = t • l0 f → False := fun p f k t h => by
      by_cases e : ∃ j, fa p j = f
      · obtain ⟨j, rfl⟩ := e; exact absurd ((S.Q p).jf (.inl j) (.inr k) t (by rw [S.lh]; exact h)) (by simp)
      · push Not at e
        obtain ⟨v, hv⟩ := exkv p k
        rw [h, smul_dotProduct, smul_eq_mul] at hv
        have t0 := (mul_eq_zero.1 hv).resolve_right (S.l1 p f v e).ne'
        have := S.k0 p k; rw [h, t0, zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this
    have a2 : ∀ p f k (t : ℝ), l0 f = t • c p (.inr k) → False := fun p f k t h => by
      by_cases e : ∃ j, fa p j = f
      · obtain ⟨j, rfl⟩ := e; exact absurd ((S.Q p).jf (.inr k) (.inl j) t (by rw [S.lh]; exact h)) (by simp)
      · push Not at e
        obtain ⟨v, hv⟩ := exkv p k
        have := S.l1 p f v e; rw [h, smul_dotProduct, hv, smul_zero] at this; exact lt_irrefl _ this
    rintro (f | ⟨p, k⟩) (g | ⟨p', k'⟩) t h
    · exact congrArg Sum.inl (S.P.jf _ _ t h)
    · exact (a1 p' f k' t h).elim
    · exact (a2 p g k t h).elim
    · have h : c p' (.inr k') = t • c p (.inr k) := h
      by_cases e : p' = p
      · subst e; have := (S.Q p').jf _ _ t h; rw [Sum.inr_injective this]
      · obtain ⟨v, hv⟩ := exkv p k
        have := S.k2 p' p k' v (Ne.symm e); rw [h, smul_dotProduct, hv, smul_zero] at this; exact absurd this (lt_irrefl _)

/-- the table of the sum -/
theorem StarD.tab (f u) : stL l0 c f ⬝ᵥ stX x0 b u = 0 ↔ match f, u with
    | .inl f, .inl v => l0 f ⬝ᵥ x0 (.inr v) = 0
    | .inl f, .inr (p, v) => ∃ j, fa p j = f ∧ c p (.inl j) ⬝ᵥ b p (some v) = 0
    | .inr _, .inl _ => False
    | .inr (p, k), .inr (p', v) => p' = p ∧ c p (.inr k) ⬝ᵥ b p (some v) = 0 := by
  classical
  rcases f with f | ⟨p, k⟩ <;> rcases u with v | ⟨p', v⟩
  · exact Iff.rfl
  · by_cases h : ∃ j, fa p' j = f
    · obtain ⟨j, rfl⟩ := h
      refine ⟨fun h => ⟨j, rfl, by rw [S.lh]; exact h⟩, ?_⟩
      rintro ⟨j', e, h⟩; rw [S.lh, e] at h; exact h
    · push Not at h
      exact iff_of_false (S.l1 p' f v h).ne' (by rintro ⟨j, e, -⟩; exact h j e)
  · exact iff_of_false (S.k1 p k v).ne' id
  · by_cases h : p' = p
    · subst h; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
    · exact iff_of_false (S.k2 p p' k v h).ne' fun q => h q.1

end PT4.Gf
