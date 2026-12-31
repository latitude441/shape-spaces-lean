/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.FacetEveryDimension.PrismDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The vertex sum of two polytopes, in every dimension.
Spanning: a point y of the intersection is c e + p and -c' e + p' with e the ray +s, c, c' >= 0 and p, p' sums of the other vertices; so (c + c') y = c' p + c p'. A facet h_j: with a vertex p of P on h_j also p + t e is in the sum for a small t > 0, so e is in the span of the facet. The other clauses are read from P and P'.

Notes on the statements. This is the vertex sum of Lemma 3.2 at one state, after the change of coordinates and the shear that make the positivity clauses true. No cited theorem.

=== STATEMENTS
* pol_sum : The vertex sum of two polytopes, in every dimension.
* exk : Each other vertex is on a facet that does not contain the corner
* exh : Each form of the corner is zero at another vertex
-/

/-! # Faces any dim: vertex sum

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Finset

namespace PT4.Dd

open PT4.Dm PT4.Fp

variable {D : ℕ} {V V' K K' : Type} [Fintype V] [Fintype V'] [Fintype K] [Fintype K']

/-- the ray of the corner -/
def ez (D : ℕ) : EV (D + 2) := Pi.single (Fin.last (D + 1)) 1

/-- the forms of the corner -/
def eh (D : ℕ) (j : Fin (D + 1)) : EV (D + 2) := Pi.single j.castSucc 1

theorem eh_ez (j : Fin (D + 1)) : eh D j ⬝ᵥ ez D = 0 := by simp [eh, ez, Fin.castSucc_ne_last]

/-- a polytope in the coordinates of a corner, t = 1 or -1 the side -/
structure Cor1 (t : ℝ) (x : Option V → EV (D + 2)) (l : Fin (D + 1) ⊕ K → EV (D + 2)) : Prop where
  pol : Pol x l
  v0 : x none = t • ez D
  lh : ∀ j, l (.inl j) = eh D j
  k0 : ∀ k, 0 < l (.inr k) ⬝ᵥ x none

/-- the vertices and the forms of the sum -/
def xs (x : Option V → EV (D + 2)) (x' : Option V' → EV (D + 2)) : V ⊕ V' → EV (D + 2) := Sum.elim (fun v => x (some v)) fun v => x' (some v)

def ls (l : Fin (D + 1) ⊕ K → EV (D + 2)) (l' : Fin (D + 1) ⊕ K' → EV (D + 2)) : Fin (D + 1) ⊕ (K ⊕ K') → EV (D + 2) := Sum.elim (eh D) (Sum.elim (fun k => l (.inr k)) fun k => l' (.inr k))

variable {t : ℝ} {x : Option V → EV (D + 2)} {l : Fin (D + 1) ⊕ K → EV (D + 2)} {x' : Option V' → EV (D + 2)} {l' : Fin (D + 1) ⊕ K' → EV (D + 2)}

theorem Cor1.h0 (C : Cor1 t x l) (j) : l (.inl j) ⬝ᵥ x none = 0 := by rw [C.v0, C.lh, dotProduct_smul, eh_ez, smul_zero]

/-- each other vertex is on a facet that does not contain the corner -/
theorem Cor1.exk (C : Cor1 t x l) (v : V) : ∃ k, l (.inr k) ⬝ᵥ x (some v) = 0 := by
  by_contra h; push Not at h
  obtain ⟨c, hc⟩ := C.pol.kv (some v) (x none) fun f hf => by
    rcases f with j | k
    · exact C.h0 j
    · exact absurd hf (h k)
  exact absurd (C.pol.iv _ _ c hc) (by simp)

/-- each form of the corner is zero at another vertex -/
theorem Cor1.exh (C : Cor1 t x l) (hD : 1 ≤ D) (j) : ∃ v, eh D j ⬝ᵥ x (some v) = 0 := by
  by_contra h; push Not at h
  obtain ⟨i, hi⟩ : ∃ i : Fin (D + 1), i ≠ j := by
    have : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne j
  obtain ⟨c, hc⟩ := C.pol.kf (.inl j) (eh D i) fun u hu => by
    rcases u with _ | v
    · rw [C.v0, dotProduct_smul, eh_ez, smul_zero]
    · exact absurd (by rw [← C.lh]; exact hu) (h v)
  have := congrFun hc i.castSucc
  rw [C.lh] at this
  simp [eh, hi] at this

theorem Cor1.exkv (C : Cor1 t x l) (k) : ∃ v, l (.inr k) ⬝ᵥ x (some v) = 0 := by
  by_contra h; push Not at h
  have : ∀ y : EV (D + 2), ∃ c : ℝ, y = c • l (.inr k) := fun y => C.pol.kf (.inr k) y fun u hu => by
    rcases u with _ | v
    · exact absurd hu (C.k0 k).ne'
    · exact absurd hu (h v)
  obtain ⟨c, hc⟩ := this (ez D)
  obtain ⟨c', hc'⟩ := this (eh D 0)
  have h1 : (1 : ℝ) = c * l (.inr k) (Fin.last (D + 1)) := by have := congrFun hc (Fin.last (D + 1)); simpa only [ez, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] using this
  have h2 : (0 : ℝ) = c' * l (.inr k) (Fin.last (D + 1)) := by
    have := congrFun hc' (Fin.last (D + 1))
    rwa [eh, Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm, Pi.smul_apply, smul_eq_mul] at this
  have h3 : (1 : ℝ) = c' * l (.inr k) (Fin.castSucc 0) := by have := congrFun hc' (Fin.castSucc 0); simpa only [eh, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] using this
  rcases mul_eq_zero.1 h2.symm with h | h
  · rw [h, zero_mul] at h3; exact one_ne_zero h3
  · rw [h, mul_zero] at h1; exact one_ne_zero h1

theorem Cor1.sumpos (C : Cor1 t x l) (v : V) : 0 < (∑ j, eh D j) ⬝ᵥ x (some v) := by
  rw [sum_dotProduct]
  have nn : ∀ j, 0 ≤ eh D j ⬝ᵥ x (some v) := fun j => by rw [← C.lh]; exact C.pol.nn _ _
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => nn j) fun e => ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn j).1 e.symm
  have hx : x none = (t * (x (some v) (Fin.last (D + 1)))⁻¹) • x (some v) ∨ x (some v) = 0 := by
    by_cases q : x (some v) (Fin.last (D + 1)) = 0
    · right; funext i; refine Fin.lastCases q (fun j => ?_) i
      have := z j (mem_univ j); simpa [eh] using this
    · left; rw [C.v0]; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ez, q]
      · have := z j (mem_univ j)
        have h2 : x (some v) j.castSucc = 0 := by simpa [eh] using this
        simp [ez, h2, Fin.castSucc_ne_last]
  rcases hx with h | h
  · exact absurd (C.pol.iv _ _ _ h) (by simp)
  · obtain ⟨m, hm⟩ := C.pol.pos; have := hm (some v); rw [h, dotProduct_zero] at this; exact lt_irrefl _ this

theorem opt_sum (c : Option V → ℝ) (x : Option V → EV (D + 2)) : ∑ i, c i • x i = c none • x none + ∑ v, c (some v) • x (some v) := by rw [Fintype.sum_option]

theorem pol_sum (hD : 1 ≤ D) (C : Cor1 1 x l) (C' : Cor1 (-1) x' l') (h1 : ∀ k v, 0 < l (.inr k) ⬝ᵥ x' (some v)) (h2 : ∀ k v, 0 < l' (.inr k) ⬝ᵥ x (some v)) : Pol (xs x x') (ls l l') := by
  have comp : ∀ y, (∀ f, 0 ≤ ls l l' f ⬝ᵥ y) → ∃ c : V ⊕ V' → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • xs x x' i := by
    intro y hy
    obtain ⟨c, c0, hc⟩ := C.pol.comp y (by
      rintro (j | k)
      · rw [C.lh]; exact hy (.inl j)
      · exact hy (.inr (.inl k)))
    obtain ⟨d, d0, hd⟩ := C'.pol.comp y (by
      rintro (j | k)
      · rw [C'.lh]; exact hy (.inl j)
      · exact hy (.inr (.inr k)))
    rw [opt_sum, C.v0, one_smul] at hc
    rw [opt_sum, C'.v0, neg_smul, one_smul] at hd
    rcases eq_or_lt_of_le (add_nonneg (c0 none) (d0 none)) with e | p
    · have c1 : c none = 0 := by linarith [c0 none, d0 none]
      refine ⟨Sum.elim (fun v => c (some v)) fun _ => 0, by rintro (v | v); exacts [c0 _, le_rfl], ?_⟩
      rw [Fintype.sum_sum_type]; simpa [xs, c1] using hc
    · refine ⟨Sum.elim (fun v => (c none + d none)⁻¹ * d none * c (some v)) fun v => (c none + d none)⁻¹ * c none * d (some v), by
        rintro (v | v)
        · exact mul_nonneg (mul_nonneg (inv_nonneg.2 p.le) (d0 _)) (c0 _)
        · exact mul_nonneg (mul_nonneg (inv_nonneg.2 p.le) (c0 _)) (d0 _), ?_⟩
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, xs, mul_smul, ← Finset.smul_sum]
      set A := ∑ v, c (some v) • x (some v)
      set B := ∑ v, d (some v) • x' (some v)
      have hA : A = y - c none • ez D := by rw [hc]; abel
      have hB : B = y + d none • ez D := by nth_rewrite 1 [hd]; simp
      rw [hA, hB, ← smul_add]
      rw [show d none • (y - c none • ez D) + c none • (y + d none • ez D) = (c none + d none) • y by
        simp only [smul_sub, smul_add, add_smul, smul_smul, mul_comm (d none)]; abel, smul_smul, inv_mul_cancel₀ p.ne', one_smul]
  have nn : ∀ f i, 0 ≤ ls l l' f ⬝ᵥ xs x x' i := by
    rintro (j | k | k) (v | v)
    · show 0 ≤ eh D j ⬝ᵥ _; rw [← C.lh]; exact C.pol.nn _ _
    · show 0 ≤ eh D j ⬝ᵥ _; rw [← C'.lh]; exact C'.pol.nn _ _
    · exact C.pol.nn _ _
    · exact (h1 k v).le
    · exact (h2 k v).le
    · exact C'.pol.nn _ _
  obtain ⟨v0, -⟩ := C.exh hD 0
  obtain ⟨v0', -⟩ := C'.exh hD 0
  refine ⟨nn, ⟨∑ j, eh D j, by rintro (v | v); exacts [C.sumpos v, C'.sumpos v]⟩, ?_, ?_, ?_, ?_, ?_, comp⟩
  · rintro (j | k | k)
    · obtain ⟨i, hi⟩ := C.pol.nz (.inl j)
      rcases i with _ | v
      · rw [C.h0] at hi; exact absurd hi (lt_irrefl _)
      · exact ⟨.inl v, by show 0 < eh D j ⬝ᵥ _; rw [← C.lh]; exact hi⟩
    · exact ⟨.inr v0', h1 k v0'⟩
    · exact ⟨.inl v0, h2 k v0⟩
  · rintro (v | v) y hy
    · refine C.pol.kv (some v) y fun f hf => ?_
      rcases f with j | k
      · rw [C.lh] at hf ⊢; exact hy (.inl j) hf
      · exact hy (.inr (.inl k)) hf
    · refine C'.pol.kv (some v) y fun f hf => ?_
      rcases f with j | k
      · rw [C'.lh] at hf ⊢; exact hy (.inl j) hf
      · exact hy (.inr (.inr k)) hf
  · rintro (j | k | k) y hy
    · -- the ray e is in the span of the facet h_j
      have ye : y ⬝ᵥ ez D = 0 := by
        obtain ⟨v, hv⟩ := C.exh hD j
        obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 ≤ l' (.inr k) ⬝ᵥ (x (some v) + ε • ez D) := by
          refine ⟨(1 + ∑ k, |l' (.inr k) ⬝ᵥ ez D| * (l' (.inr k) ⬝ᵥ x (some v))⁻¹)⁻¹, inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (h2 k v).le))), fun k => ?_⟩
          set M := 1 + ∑ k, |l' (.inr k) ⬝ᵥ ez D| * (l' (.inr k) ⬝ᵥ x (some v))⁻¹
          have hM : |l' (.inr k) ⬝ᵥ ez D| * (l' (.inr k) ⬝ᵥ x (some v))⁻¹ ≤ M := by
            have := Finset.single_le_sum (f := fun k => |l' (.inr k) ⬝ᵥ ez D| * (l' (.inr k) ⬝ᵥ x (some v))⁻¹) (fun k _ => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (h2 k v).le)) (mem_univ k)
            simp only [M]; linarith
          have Mp : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (h2 k v).le))
          have h3 : |l' (.inr k) ⬝ᵥ ez D| ≤ M * (l' (.inr k) ⬝ᵥ x (some v)) := by
            rw [← div_eq_mul_inv, div_le_iff₀ (h2 k v)] at hM; exact hM
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have h4 : -|l' (.inr k) ⬝ᵥ ez D| ≤ l' (.inr k) ⬝ᵥ ez D := neg_abs_le _
          have h5 : M⁻¹ * -(M * (l' (.inr k) ⬝ᵥ x (some v))) ≤ M⁻¹ * (l' (.inr k) ⬝ᵥ ez D) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 Mp.le)
          rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ Mp.ne', one_mul] at h5
          linarith
        obtain ⟨c, c0, hc⟩ := comp (x (some v) + ε • ez D) (by
          rintro (i | k | k)
          · show 0 ≤ eh D i ⬝ᵥ _
            rw [dotProduct_add, dotProduct_smul, eh_ez, smul_zero, add_zero, ← C.lh]; exact C.pol.nn _ _
          · show 0 ≤ l (.inr k) ⬝ᵥ _
            rw [dotProduct_add, dotProduct_smul]
            have := C.k0 k; rw [C.v0, one_smul] at this
            exact add_nonneg (C.pol.nn _ _) (mul_nonneg ε0.le this.le)
          · exact hε k)
        have z : eh D j ⬝ᵥ (x (some v) + ε • ez D) = 0 := by rw [dotProduct_add, dotProduct_smul, eh_ez, hv, smul_zero, add_zero]
        rw [hc, dotProduct_sum] at z
        have z' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 i) (nn (.inl j) i)).1 z
        have y1 : y ⬝ᵥ (x (some v) + ε • ez D) = 0 := by
          rw [hc, dotProduct_sum]; refine Finset.sum_eq_zero fun i hi => ?_
          have := z' i hi
          rw [dotProduct_smul, smul_eq_mul] at this ⊢
          rcases mul_eq_zero.1 this with h | h
          · rw [h, zero_mul]
          · rw [hy i h, mul_zero]
        have y2 : y ⬝ᵥ x (some v) = 0 := hy (.inl v) hv
        rw [dotProduct_add, dotProduct_smul, y2, zero_add, smul_eq_mul] at y1
        exact (mul_eq_zero.1 y1).resolve_left ε0.ne'
      obtain ⟨c, hc⟩ := C.pol.kf (.inl j) y fun u hu => by
        rcases u with _ | v
        · rw [C.v0, one_smul]; exact ye
        · exact hy (.inl v) (by rw [C.lh] at hu; exact hu)
      exact ⟨c, by rw [hc, C.lh]; rfl⟩
    · refine C.pol.kf (.inr k) y fun u hu => ?_
      rcases u with _ | v
      · exact absurd hu (C.k0 k).ne'
      · exact hy (.inl v) hu
    · refine C'.pol.kf (.inr k) y fun u hu => ?_
      rcases u with _ | v
      · exact absurd hu (C'.k0 k).ne'
      · exact hy (.inr v) hu
  · rintro (v | v) (w | w) c hc
    · have := C.pol.iv _ _ c hc; rw [Option.some_injective _ this]
    · obtain ⟨k, hk⟩ := C.exk v
      have hc' : x' (some w) = c • x (some v) := hc
      have := h1 k w; rw [hc', dotProduct_smul, hk, smul_zero] at this; exact absurd this (lt_irrefl _)
    · obtain ⟨k, hk⟩ := C'.exk v
      have hc' : x (some w) = c • x' (some v) := hc
      have := h2 k w; rw [hc', dotProduct_smul, hk, smul_zero] at this; exact absurd this (lt_irrefl _)
    · have := C'.pol.iv _ _ c hc; rw [Option.some_injective _ this]
  · have J : ∀ i j, ∀ c : ℝ, eh D j = c • eh D i → j = i := fun i j c h => by
      have := C.pol.jf (.inl i) (.inl j) c (by rw [C.lh, C.lh]; exact h); exact Sum.inl_injective this
    rintro (i | k | k) (j | m | m) c hc
    · rw [J i j c hc]
    · exact absurd (C.pol.jf (.inl i) (.inr m) c (by rw [C.lh]; exact hc)) (by simp)
    · exact absurd (C'.pol.jf (.inl i) (.inr m) c (by rw [C'.lh]; exact hc)) (by simp)
    · exact absurd (C.pol.jf (.inr k) (.inl j) c (by rw [C.lh]; exact hc)) (by simp)
    · have := C.pol.jf (.inr k) (.inr m) c hc; rw [Sum.inr_injective this]
    · obtain ⟨v, hv⟩ := C.exkv k
      have hc' : l' (.inr m) = c • l (.inr k) := hc
      have := h2 m v; rw [hc', smul_dotProduct, hv, smul_zero] at this; exact absurd this (lt_irrefl _)
    · exact absurd (C'.pol.jf (.inr k) (.inl j) c (by rw [C'.lh]; exact hc)) (by simp)
    · obtain ⟨v, hv⟩ := C'.exkv k
      have hc' : l (.inr m) = c • l' (.inr k) := hc
      have := h1 m v; rw [hc', smul_dotProduct, hv, smul_zero] at this; exact absurd this (lt_irrefl _)
    · have := C'.pol.jf (.inr k) (.inr m) c hc; rw [Sum.inr_injective this]

end PT4.Dd
