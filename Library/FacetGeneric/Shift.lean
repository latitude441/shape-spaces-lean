/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
AFFINE CHANGES OF A WINDOW. The columns x are changed to a*x + c (a > 0) and the rows z to z + d. A window (`Win`) stays a window with the same tables, a marked point (`Mark`) stays a marked point.

The linear map `th` of R^5 satisfies T(p',q')(th v) = T(p,q)(v), where p', q' are the changed points of the planes of the two moment curves; it takes caps to caps, row sides to row sides and column sides to column sides times 1/a^2. Each field of `Win` is a statement on values T(p,q)(v), so it is carried over.

Notes on the statements. All a > 0, c, d in R; no hypothesis on the window. No cited theorem.

=== STATEMENTS
* mv, th, T_th, tr, tr : If the columns x of a window are changed to a x + c with a > 0 and the rows z to z + d, then the window stays a window with the same tables (`Win.tr`) and a marked point stays a marked point (`Mark.tr`).
-/

/-! # Facet generic: shift

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 T_A T_B T_C PG sv)

namespace PT4.Fb

open PT4.Fv (E5)

section shift

variable (a c d : ℝ)

/-- the change of a point of the plane of the moment curve -/
def mv (a c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a * p.1 + c, a ^ 2 * p.2 + 2 * a * c * p.1 + c ^ 2)

theorem mv_pt (x : ℝ) : mv a c (pt x) = pt (a * x + c) := by
  simp only [mv, pt, Prod.mk.injEq, true_and]; ring

/-- the map of R^5 -/
noncomputable def thf (v : E5) : E5 :=
  ![v 0 - (v 1 / a - 2 * c * v 2 / a ^ 2) * c - v 2 / a ^ 2 * c ^ 2 - (v 3 - 2 * d * v 4) * d - v 4 * d ^ 2, v 1 / a - 2 * c * v 2 / a ^ 2, v 2 / a ^ 2, v 3 - 2 * d * v 4, v 4]

noncomputable def thl : E5 →ₗ[ℝ] E5 where
  toFun := thf a c d
  map_add' v w := by ext i; fin_cases i <;> simp [thf] <;> ring
  map_smul' k v := by ext i; fin_cases i <;> simp [thf] <;> ring

theorem T_th {a : ℝ} (ha : 0 < a) (p q : ℝ × ℝ) (v : E5) : T (mv a c p) (mv 1 d q) (thl a c d v) = T p q v := by
  have : a ≠ 0 := ha.ne'
  show T _ _ (thf a c d v) = _
  simp only [T, thf, mv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem thl_inj {a : ℝ} (ha : 0 < a) : Function.Injective (thl a c d) := by
  have h0 : a ≠ 0 := ha.ne'
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h : ∀ i, thf a c d v i = 0 := fun i => congrFun hv i
  have h2 : v 2 = 0 := by have : v 2 / a ^ 2 = 0 := h 2; simpa [h0] using this
  have h4 : v 4 = 0 := h 4
  have h1 : v 1 = 0 := by have : v 1 / a - 2 * c * v 2 / a ^ 2 = 0 := h 1; simpa [h0, h2] using this
  have h3 : v 3 = 0 := by have : v 3 - 2 * d * v 4 = 0 := h 3; simpa [h4] using this
  have h5 : v 0 = 0 := by have : v 0 - (v 1 / a - 2 * c * v 2 / a ^ 2) * c - v 2 / a ^ 2 * c ^ 2 - (v 3 - 2 * d * v 4) * d - v 4 * d ^ 2 = 0 := h 0; simpa [h1, h2, h3, h4] using this
  ext i; fin_cases i <;> assumption

noncomputable def th {a : ℝ} (ha : 0 < a) : E5 ≃ₗ[ℝ] E5 := LinearEquiv.ofInjectiveEndo (thl a c d) (thl_inj c d ha)

theorem th_app {a : ℝ} (ha : 0 < a) (v : E5) : th c d ha v = thl a c d v := rfl

theorem T_th' {a : ℝ} (ha : 0 < a) (p q : ℝ × ℝ) (v : E5) : T (mv a c p) (mv 1 d q) (th c d ha v) = T p q v := T_th c d ha p q v

theorem T_sy {a : ℝ} (ha : 0 < a) (p q : ℝ × ℝ) (v : E5) : T (mv a c p) (mv 1 d q) v = T p q ((th c d ha).symm v) := by
  rw [← T_th' c d ha p q, LinearEquiv.apply_symm_apply]

/-- the change of a cap -/
noncomputable def Etr (w : Ell) : Ell := { la := w.la / a ^ 2, mu := w.mu, c := a * w.c + c, d := w.d + d, rho := w.rho }

theorem Etr_F {a : ℝ} (ha : 0 < a) (w : Ell) (x z : ℝ) : (Etr a c d w).F (a * x + c) (z + d) = w.F x z := by
  have : a ≠ 0 := ha.ne'
  simp only [Ell.F, Etr]; field_simp; ring

theorem Etr_vec {a : ℝ} (ha : 0 < a) (w : Ell) : (Etr a c d w).vec = th c d ha w.vec := by
  have h0 : a ≠ 0 := ha.ne'
  show _ = thf a c d w.vec
  ext i
  fin_cases i <;> simp [thf, Ell.vec, Etr] <;> field_simp <;> ring

theorem side_A {a : ℝ} (ha : 0 < a) (n : ℕ) (f : ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) : sv n (fun i => a * f i + c) t (mv a c p) = a ^ 2 * sv n f t p := by
  simp only [sv, side, mv]
  split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem side_B (n : ℕ) (f : ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) : sv n (fun i => f i + d) t (mv 1 d p) = sv n f t p := by
  simp only [sv, side, mv]
  split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem T_ext {u v : E5} (h : ∀ x z : ℝ, T (pt x) (pt z) u = T (pt x) (pt z) v) : u = v := by
  simp only [T, pt] at h
  have a := h 0 0; have b := h 1 0; have c := h (-1) 0; have d := h 0 1; have e := h 0 (-1)
  ext i; fin_cases i <;> simp <;> linarith

theorem gv_A {a : ℝ} (ha : 0 < a) {n m : ℕ} {κ : Type} (f g : ℕ → ℝ) (E : κ → Ell) (v : ZMod n ⊕ ZMod m ⊕ κ) :
    ∃ k : ℝ, 0 < k ∧ gvec n m (fun i => a * f i + c) (fun i => g i + d) (fun i => Etr a c d (E i)) v = k • th c d ha (gvec n m f g E v) := by
  rcases v with t | r | i
  · refine ⟨a ^ 2, by positivity, ?_⟩
    apply (th c d ha).symm.injective
    refine T_ext fun x z => ?_
    rw [map_smul, LinearEquiv.symm_apply_apply, T_smul, T_A, ← T_sy, T_A, side_A c ha]
  · refine ⟨1, one_pos, ?_⟩
    apply (th c d ha).symm.injective
    refine T_ext fun x z => ?_
    rw [map_smul, LinearEquiv.symm_apply_apply, T_smul, T_B, ← T_sy, T_B, side_B, one_mul]
  · exact ⟨1, one_pos, by rw [one_smul]; exact Etr_vec c d ha _⟩

theorem sdv_A {a : ℝ} (ha : 0 < a) (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : sdv n (fun i => a * f i + c) t = a ^ 2 • th c d ha (sdv n f t) := by
  apply (th c d ha).symm.injective
  refine T_ext fun x z => ?_
  have e : ∀ (f : ℕ → ℝ) p q, T p q (sdv n f t) = sv n f t p := fun f p q => by simp [T, sdv, sv]
  rw [map_smul, LinearEquiv.symm_apply_apply, T_smul, e, ← T_sy, e, side_A c ha]

end shift

variable {S β O J : Type} {nb mb : ℕ} {fb : S → ℕ → ℝ} {gb : ℕ → ℝ} {D : S → β → Ell} {W : S → O → Ell} {P Q : S → J → ℝ × ℝ} {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}

/-- the window after the change -/
theorem Win.tr (H : Win nb mb fb gb D W P Q zD zO zA) {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    Win nb mb (fun s i => a * fb s i + c) (fun i => gb i + d) (fun s b => Etr a c d (D s b)) (fun s o => Etr a c d (W s o)) (fun s j => mv a c (P s j)) (fun s j => mv 1 d (Q s j)) zD zO zA := by
  have h0 : a ≠ 0 := ha.ne'
  have a2 : 0 < a ^ 2 := by positivity
  have el : ∀ s, (Sum.elim (fun b => Etr a c d (D s b)) (fun o => Etr a c d (W s o)) : β ⊕ O → Ell) = fun k => Etr a c d (Sum.elim (D s) (W s) k) := fun s => by ext k; rcases k with b | o <;> rfl
  have eF := fun w x z => Etr_F c d ha w x z
  have eT : ∀ x z e, T (pt (a * x + c)) (pt (z + d)) e = T (pt x) (pt z) ((th c d ha).symm e) := fun x z e => by
    rw [← T_sy, mv_pt, mv_pt, one_mul]
  have back : ∀ (e v : E5) (k : ℝ), (th c d ha).symm e = k • v → e = k • th c d ha v := fun e v k h => by rw [← map_smul, ← h, LinearEquiv.apply_symm_apply]
  have cv : ∀ (w w' : Ell) (k : ℝ), (Etr a c d w').vec = k • (Etr a c d w).vec → w'.vec = k • w.vec := fun w w' k h => by
    rw [Etr_vec c d ha, Etr_vec c d ha, ← map_smul] at h; exact (th c d ha).injective h
  refine
    { hn := H.hn
      hm := H.hm
      hf := fun s i j ij hj => by have := H.hf s i j ij hj; show a * _ + c < a * _ + c; nlinarith [mul_lt_mul_of_pos_left this ha]
      hg := fun i j ij hj => by have := H.hg i j ij hj; show _ + d < _ + d; linarith
      posD := fun s b => ⟨div_pos (H.posD s b).1 a2, (H.posD s b).2⟩
      posW := fun s b => ⟨div_pos (H.posW s b).1 a2, (H.posW s b).2⟩
      bA := fun s k r hr => by rw [el]; simp only [eF]; exact H.bA s k r hr
      bB := fun s k r hr => by rw [el]; simp only [eF]; exact H.bB s k r hr
      hole := fun s k => by rw [el]; simp only [eF]; exact H.hole s k
      far := fun s b x z h => ?_
      same := fun s s' b t r => by simp only [eF]; exact H.same s s' b t r
      wnn := fun s o t r => by simp only [eF]; exact H.wnn s o t r
      wz := fun s s' o t r => by simp only [eF]; exact H.wz s s' o t r
      prop := fun s b b' k h => H.prop s b b' k (cv _ _ _ h)
      lockD := fun s b e h => ?_
      pA := fun s j => ⟨fun t ht => by rw [side_A c ha]; exact mul_nonneg a2.le ((H.pA s j).1 t ht), by rw [side_A c ha]; exact mul_pos a2 (H.pA s j).2⟩
      pB := fun s j r hr => by rw [side_B]; exact H.pB s j r hr
      pz := fun s j t ht => by rw [side_A c ha, mul_eq_zero, or_iff_right a2.ne']; exact H.pz s j t ht
      dj := fun s j b => by simp only [Etr_vec c d ha, T_th']; exact H.dj s j b
      wj := fun s j b => by simp only [Etr_vec c d ha, T_th']; exact H.wj s j b
      ky := fun s j L h1 h2 => ?_
      kw := fun s o e h1 h2 => ?_
      inj := fun s o o' l h => H.inj s o o' l (cv _ _ _ h)
      new := fun s o b l h => H.new s o b l (cv _ _ _ h)
      lat := fun s s' φ h => ?_ }
  · have := H.far s b ((x - c) / a) (z - d) (h.imp (fun k => by rw [le_div_iff₀ ha]; linarith) fun k => by linarith)
    rw [← eF, mul_div_cancel₀ _ h0, sub_add_cancel, sub_add_cancel] at this
    exact this
  · simp only [eF, eT] at h
    obtain ⟨k, hk⟩ := H.lockD s b _ h
    exact ⟨k, by rw [Etr_vec c d ha]; exact back _ _ _ hk⟩
  · obtain ⟨l, hl⟩ := H.ky s j (L ∘ₗ (th c d ha).toLinearMap) (fun t ht hz => by
      have := h1 t ht hz
      rw [sdv_A c d ha, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right a2.ne'] at this
      exact this) fun b hb => by have := h2 b hb; rw [Etr_vec c d ha] at this; exact this
    refine ⟨l, LinearMap.ext fun v => ?_⟩
    have := LinearMap.congr_fun hl ((th c d ha).symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [this]
    show l * T _ _ _ = l * T _ _ _
    rw [← T_sy]
  · simp only [eF, eT] at h1
    simp only [T_sy c d ha] at h2
    obtain ⟨k, hk⟩ := H.kw s o _ h1 h2
    exact ⟨k, by rw [Etr_vec c d ha]; exact back _ _ _ hk⟩
  · rw [el] at h
    obtain ⟨φ', h1, h2⟩ := H.lat s s' (φ ∘ₗ (th c d ha).toLinearMap) fun v => by
      obtain ⟨k, k0, e⟩ := gv_A c d ha (fb s) gb (Sum.elim (D s) (W s)) v
      have := h v
      rw [e, map_smul, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right this k0
    have val : ∀ v, ∃ k : ℝ, 0 < k ∧ (φ' ∘ₗ (th c d ha).symm.toLinearMap) (gvec nb mb (fun i => a * fb s' i + c) (fun i => gb i + d) (fun k => Etr a c d (Sum.elim (D s') (W s') k)) v) = k * φ' (gvec nb mb (fb s') gb (Sum.elim (D s') (W s')) v) := fun v => by
      obtain ⟨k, k0, e⟩ := gv_A c d ha (fb s') gb (Sum.elim (D s') (W s')) v
      refine ⟨k, k0, ?_⟩
      rw [e, map_smul, smul_eq_mul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [el s', el s]
    refine ⟨φ' ∘ₗ (th c d ha).symm.toLinearMap, fun v => ?_, fun v => ?_⟩
    · obtain ⟨k, k0, e⟩ := val v
      rw [e]; exact mul_nonneg k0.le (h1 v)
    · obtain ⟨k, k0, e⟩ := val v
      obtain ⟨k', k0', e'⟩ := gv_A c d ha (fb s) gb (Sum.elim (D s) (W s)) v
      rw [e, e', map_smul, smul_eq_mul, mul_eq_zero, mul_eq_zero, or_iff_right k0.ne', or_iff_right k0'.ne']
      exact h2 v

end PT4.Fb
