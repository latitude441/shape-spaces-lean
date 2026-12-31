/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.FacesAnyDim.VertexSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
WORDS AND TOOLS for the sum of families at simple vertices.
Let h_0, .., h_D be the forms at the vertex u and w_m the vector with h_i(w_m) = 1 for i = m and 0 else. If m is not m0 then u + t w_m, t > 0 small, is in the cone and on the facet h_m0, so it is a sum of vertices on that facet. So a form y that is 0 on them is 0 on u and on w_m. So y - y(w_m0) h_m0 is 0 on u and on all w_m, a basis. No cited theorem.

Notes on the statements. `Mark` is a condition on the family x at EACH state y with one map e of names.

=== STATEMENTS
* P4, Mark, fm, kf_simple, jf_simple : WORDS AND TOOLS for the sum of families at simple vertices.
* dual_vec : The vectors of the dual basis
-/

/-! # Faces any dim: marked facets

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dma

export PT4.Pa (iv)

end PT4.Dma

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dma

open PT4.Dm PT4.Fp PT4.Jc

open PT4Fin (Eh hom)

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

/-! ## 1. The words -/
/-- each facet that contains a vertex of G contains two of them -/
def P4 {A G Φ : Type} (Z : Φ → A ⊕ G → Prop) : Prop := ∀ f g, Z f (.inr g) → ∃ g', g' ≠ g ∧ Z f (.inr g')

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ} {A G Φ : Type}

/-- the vertices e(o), o in O, are the vertices of one facet; at each y they are the points of F_y, up to one linear injection and positive factors -/
structure Mark (x : Basic E H → A ⊕ G → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) {O : Type} (F : Basic E H → O → Fin D → ℝ) (e : O → A) : Prop where
  inj : Function.Injective e
  fac : ∃ f, ∀ v, Z f v ↔ ∃ o, v = .inl (e o)
  shp : ∀ y, ∃ (φ : Eh D →ₗ[ℝ] EV (D + 2)) (c : O → ℝ), Function.Injective φ ∧ ∀ o, 0 < c o ∧ φ (hom (F y) o) = c o • x y (.inl (e o))

end

section

variable {D : ℕ}

/-- the matrix with the rows h_0, .., h_D, s -/
def fm (h : Fin (D + 1) → EV (D + 2)) (s : EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := (Fin.snoc h s : Fin (D + 2) → EV (D + 2))

theorem fm_c (h : Fin (D + 1) → EV (D + 2)) (s y : EV (D + 2)) (m : Fin (D + 1)) : (fm h s *ᵥ y) m.castSucc = h m ⬝ᵥ y := by
  show (Fin.snoc h s : Fin (D + 2) → EV (D + 2)) m.castSucc ⬝ᵥ y = _
  rw [Fin.snoc_castSucc]

theorem fm_l (h : Fin (D + 1) → EV (D + 2)) (s y : EV (D + 2)) : (fm h s *ᵥ y) (Fin.last (D + 1)) = s ⬝ᵥ y := by
  show (Fin.snoc h s : Fin (D + 2) → EV (D + 2)) (Fin.last (D + 1)) ⬝ᵥ y = _
  rw [Fin.snoc_last]

theorem fm_det {h : Fin (D + 1) → EV (D + 2)} {s x : EV (D + 2)} (hs : s ⬝ᵥ x ≠ 0) (k : ∀ y, (∀ m, h m ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x) : (fm h s).det ≠ 0 := fun d => by
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  obtain ⟨c, rfl⟩ := k y fun m => by rw [← fm_c h s, hy]; rfl
  have := fm_l h s (c • x)
  rw [hy, dotProduct_smul, smul_eq_mul] at this
  rcases mul_eq_zero.1 this.symm with q | q
  · exact y0 (by rw [q, zero_smul])
  · exact hs q

theorem fm_reg {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {h : Basic E H → Fin (D + 1) → EV (D + 2)} {s : Basic E H → EV (D + 2)} (hr : ∀ m a, Reg E H fun y => h y m a) (sr : ∀ a, Reg E H fun y => s y a) (i j) :
    Reg E H fun y => fm (h y) (s y) i j := by
  refine Fin.lastCases ?_ (fun m => ?_) i
  · simp only [fm, Fin.snoc_last]; exact sr j
  · simp only [fm, Fin.snoc_castSucc]; exact hr m j

theorem vm_app {n : ℕ} (u : EV n) (M : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) : (u ᵥ* M) a = u ⬝ᵥ (M *ᵥ Pi.single a 1) := by rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

/-- the vectors of the dual basis -/
theorem dual_vec {h : Fin (D + 1) → EV (D + 2)} {s : EV (D + 2)} (d : (fm h s).det ≠ 0) (m m' : Fin (D + 1)) : h m' ⬝ᵥ (iv (fm h s) *ᵥ Pi.single m.castSucc 1) = if m' = m then 1 else 0 := by
  rw [← fm_c h s, Matrix.mulVec_mulVec, mul_iv d, Matrix.one_mulVec, Pi.single_apply]
  exact if_congr (Fin.castSucc_injective _).eq_iff rfl rfl

section

variable {ι φ : Type} [Fintype ι] [Finite φ] {x : ι → EV (D + 2)} {l : φ → EV (D + 2)} (nn : ∀ f i, 0 ≤ l f ⬝ᵥ x i) (comp : ∀ y, (∀ f, 0 ≤ l f ⬝ᵥ y) → ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i)
  {i : ι} {hv : Fin (D + 1) → φ} (hi : Function.Injective hv) (hz : ∀ f, l f ⬝ᵥ x i = 0 ↔ ∃ m, hv m = f) (kv : ∀ y, (∀ m, l (hv m) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x i) {s : EV (D + 2)} (hs : s ⬝ᵥ x i ≠ 0)

include hi hz kv hs

theorem jf_simple {m0 : Fin (D + 1)} {g : φ} {c : ℝ} (h : l g = c • l (hv m0)) : g = hv m0 := by
  have d := fm_det (h := fun m => l (hv m)) hs kv
  obtain ⟨m, rfl⟩ := (hz g).1 (by rw [h, smul_dotProduct, (hz _).2 ⟨m0, rfl⟩, smul_zero])
  by_contra q
  have q : m0 ≠ m := fun k => q (by rw [k])
  have a := dual_vec d m m
  have b := dual_vec d m m0
  simp only [ite_eq_left rfl, ite_eq_right q] at a b
  rw [h, smul_dotProduct, b, smul_zero] at a
  exact zero_ne_one a

include nn comp

theorem kf_simple (m0 : Fin (D + 1)) (y : EV (D + 2)) (hy : ∀ j, l (hv m0) ⬝ᵥ x j = 0 → y ⬝ᵥ x j = 0) : ∃ c : ℝ, y = c • l (hv m0) := by
  have d := fm_det (h := fun m => l (hv m)) hs kv
  let w : Fin (D + 1) → EV (D + 2) := fun m => iv (fm (fun m => l (hv m)) s) *ᵥ Pi.single m.castSucc 1
  have dw : ∀ m m', l (hv m') ⬝ᵥ w m = if m' = m then 1 else 0 := dual_vec d
  have zi : l (hv m0) ⬝ᵥ x i = 0 := (hz _).2 ⟨m0, rfl⟩
  have yw : ∀ m, m ≠ m0 → y ⬝ᵥ w m = 0 := fun m hm => by
    obtain ⟨ε, ε0, he⟩ := PT4.Sm2.small (fun f => l f ⬝ᵥ x i) (fun f => l f ⬝ᵥ w m) fun f => ⟨nn f i, fun k => by
      obtain ⟨m', rfl⟩ := (hz f).1 k
      rw [dw]; split_ifs; exacts [zero_le_one, le_rfl]⟩
    have hv' : ∀ t : EV (D + 2), t ⬝ᵥ (x i + ε • w m) = t ⬝ᵥ x i + ε * (t ⬝ᵥ w m) := fun t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    obtain ⟨c, c0, hc⟩ := comp (x i + ε • w m) fun f => by rw [hv']; exact he f
    have val : ∀ t : EV (D + 2), t ⬝ᵥ (x i + ε • w m) = ∑ j, c j * (t ⬝ᵥ x j) := fun t => by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
    have z := val (l (hv m0))
    rw [hv', zi, dw, ite_eq_right (Ne.symm hm), mul_zero, add_zero] at z
    have z' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (c0 j) (nn _ j)).1 z.symm
    have : y ⬝ᵥ (x i + ε • w m) = 0 := by
      rw [val]; refine Finset.sum_eq_zero fun j hj => ?_
      rcases mul_eq_zero.1 (z' j hj) with q | q
      · rw [q, zero_mul]
      · rw [hy j q, mul_zero]
    rw [hv', hy i zi, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left ε0.ne'
  refine ⟨y ⬝ᵥ w m0, ?_⟩
  have key : (y - (y ⬝ᵥ w m0) • l (hv m0)) ᵥ* iv (fm (fun m => l (hv m)) s) = 0 := by
    funext a
    rw [vm_app]
    refine Fin.lastCases ?_ (fun m => ?_) a
    · obtain ⟨c, hc⟩ := kv (iv (fm (fun m => l (hv m)) s) *ᵥ Pi.single (Fin.last (D + 1)) 1) fun m => by
        rw [← fm_c (fun m => l (hv m)) s, Matrix.mulVec_mulVec, mul_iv d, Matrix.one_mulVec, Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne]
      rw [hc, dotProduct_smul, sub_dotProduct, smul_dotProduct, zi, hy i zi, smul_zero, sub_zero, smul_zero]; rfl
    · show _ ⬝ᵥ w m = 0
      rw [sub_dotProduct, smul_dotProduct, dw]
      by_cases k : m = m0
      · rw [k, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
      · rw [yw m k, ite_eq_right (Ne.symm k), smul_zero, sub_self]
  have := congrArg (· ᵥ* fm (fun m => l (hv m)) s) key
  simp only [Matrix.vecMul_vecMul, iv_mul d, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  exact sub_eq_zero.1 this

end

end

section

variable {n : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV n} {l : φ → EV n}

theorem pol_tr (P : Pol x l) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) : Pol (fun i => M *ᵥ x i) fun f => l f ᵥ* iv M := by
  have back : ∀ (y : EV n) (c : ℝ) (z : EV n), iv M *ᵥ y = c • z → y = c • (M *ᵥ z) := fun y c z h => by rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  have bk2 : ∀ (t : EV n) (c : ℝ) (z : EV n), t ᵥ* M = c • z → t = c • (z ᵥ* iv M) := fun t c z h => by rw [← Matrix.smul_vecMul, ← h, Matrix.vecMul_vecMul, mul_iv hM, Matrix.vecMul_one]
  have e : ∀ f i, (l f ᵥ* iv M) ⬝ᵥ (M *ᵥ x i) = l f ⬝ᵥ x i := fun f i => iv_dot' hM _ _
  obtain ⟨t, ht⟩ := P.pos
  refine ⟨fun f i => by rw [e]; exact P.nn f i, ⟨t ᵥ* iv M, fun i => by rw [iv_dot' hM]; exact ht i⟩, fun f => ?_, fun i y hy => ?_, fun f y hy => ?_, fun i j c h => ?_, fun f g c h => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := P.nz f; exact ⟨i, by rw [e]; exact hi⟩
  · obtain ⟨c, hc⟩ := P.kv i (iv M *ᵥ y) fun f hf => by rw [← iv_dot]; exact hy f (by rw [e]; exact hf)
    exact ⟨c, back _ _ _ hc⟩
  · obtain ⟨c, hc⟩ := P.kf f (y ᵥ* M) fun i hi => by rw [← Matrix.dotProduct_mulVec]; exact hy i (by rw [e]; exact hi)
    exact ⟨c, bk2 _ _ _ hc⟩
  · refine P.iv i j c ?_
    have := congrArg (iv M *ᵥ ·) h
    simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, iv_mul hM, Matrix.one_mulVec] using this
  · refine P.jf f g c ?_
    have := congrArg (· ᵥ* M) h
    simpa only [Matrix.smul_vecMul, Matrix.vecMul_vecMul, iv_mul hM, Matrix.vecMul_one] using this
  · obtain ⟨c, c0, hc⟩ := P.comp (iv M *ᵥ y) fun f => by rw [← iv_dot]; exact hy f
    refine ⟨c, c0, ?_⟩
    have := congrArg (M *ᵥ ·) hc
    simp only [Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul] at this
    exact this

theorem pol_rn (P : Pol x l) {ι' φ' : Type} [Fintype ι'] [Fintype φ'] (a : ι' ≃ ι) (b : φ' ≃ φ) : Pol (fun i => x (a i)) fun f => l (b f) := by
  obtain ⟨t, ht⟩ := P.pos
  refine ⟨fun f i => P.nn _ _, ⟨t, fun i => ht _⟩, fun f => ?_, fun i y hy => P.kv (a i) y fun f hf => ?_, fun f y hy => P.kf (b f) y fun i hi => ?_, fun i j c h => a.injective (P.iv _ _ c h), fun f g c h => b.injective (P.jf _ _ c h), fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := P.nz (b f); exact ⟨a.symm i, by rw [a.apply_symm_apply]; exact hi⟩
  · have := hy (b.symm f); rw [b.apply_symm_apply] at this; exact this hf
  · have := hy (a.symm i); rw [a.apply_symm_apply] at this; exact this hi
  · obtain ⟨c, c0, hc⟩ := P.comp y fun f => by have := hy (b.symm f); rwa [b.apply_symm_apply] at this
    exact ⟨fun i => c (a i), fun i => c0 _, hc.trans (Equiv.sum_comp a fun i => c i • x i).symm⟩

end

end PT4.Dma
