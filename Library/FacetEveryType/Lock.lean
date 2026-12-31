/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Conf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The lock from hidden facets (H3) for a moving configuration.
`Conf.lock`: let A be a configuration `PT4.Fb.Conf` (cones x^s, cells, moving forms Y^s, moving vectors W^s) in which each cell and each form Y is 0 at some vector of the core. Let y be a list of vectors of R^5 with the same names such that each form that is >= 0 on the member s AND IS 0 AT A VECTOR OF THE CORE has a partner on y with the same zeros. Then y is, up to positive factors, a linear image of one member.
The cells give a linear isomorphism to one member s' (`rig`), then the vectors x^s' are known from the cells, the forms Y^s' from the x^s', the vectors W^s' from the cells and the Y^s'. All forms that are used are 0 at a vector of the core, so the facets that contain only vectors W are never used.

Notes on the statements. No facet that lies in W alone is assumed for y; y need not be a polytope. No cited theorem.

=== STATEMENTS
* conf_lock : Let a configuration (cones x^s, cells, moving forms and moving vectors) have the property that each cell and each moving form is 0 at some vector of the core. Let y be a list of vectors of R^5 with the same names such that each form that is non-negative on the member s and is 0 at a vector of the core has a partner on y with the same zeros. Then y is, up to positive factors, a linear image of one member (`conf_lock`).
-/

/-! # Facet every type: lock

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Pb

open PT4Fin PT4.Fv PT4.Sm2 PT4.Fk PT4.Fb

theorem frame5 : Nonempty (Eh 4 ≃ₗ[ℝ] E5) := ⟨LinearEquiv.ofFinrankEq _ _ (by simp)⟩

theorem conf_lock {S V P O J : Type} [Fintype V] [Fintype P] [Fintype O] [Fintype J] {x : S → V → E5} {Ce : S → P → Dual ℝ E5} {W : S → O → E5} {Y : S → J → Dual ℝ E5} {Z : P → V → Prop} {ZW : P → O → Prop} {ZY : J → V → Prop} {ZO : J → O → Prop}
    (A : Conf x Ce W Y Z ZW ZY ZO) (hp : ∀ p, ∃ v, Z p v) (hj : ∀ j, ∃ v, ZY j v) (s : S) (y : V ⊕ O → E5)
    (par : ∀ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (Sum.elim (x s) (W s) u)) → (∃ v, φ (x s v) = 0) → ∃ H : Dual ℝ E5, ∀ u, 0 ≤ H (y u) ∧ (H (y u) = 0 ↔ φ (Sum.elim (x s) (W s) u) = 0)) :
    ∃ (s' : S) (Ψ : E5 ≃ₗ[ℝ] E5) (c : V ⊕ O → ℝ), ∀ u, 0 < c u ∧ y u = c u • Ψ (Sum.elim (x s') (W s') u) := by
  classical
  obtain ⟨T⟩ := frame5
  choose F hF using fun p => par (Ce s p) (by rintro (v | o); exacts [(A.cv s p v).1, (A.cw s p o).1]) (by obtain ⟨v, hv⟩ := hp p; exact ⟨v, (A.cv s p v).2.2 hv⟩)
  choose G hG using fun j => par (Y s j) (by rintro (v | o); exacts [(A.yv s j v).1, (A.yw s j o).1]) (by obtain ⟨v, hv⟩ := hj j; exact ⟨v, (A.yv s j v).2.2 hv⟩)
  obtain ⟨s', Ψ0, hΨ0⟩ := A.rig (fun v => T.symm (y (.inl v))) (fun p => (F p).comp T.toLinearMap) fun p v => by
    show 0 ≤ F p (T (T.symm _)) ∧ (F p (T (T.symm _)) = 0 ↔ _)
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨(hF p _).1, (hF p _).2.trans (A.cv s p v).2⟩
  let Ψ : E5 ≃ₗ[ℝ] E5 := T.symm.trans Ψ0
  have hΨ : ∀ p, ∃ k : ℝ, 0 < k ∧ ∀ z, F p z = k * Ce s' p (Ψ z) := fun p => by
    obtain ⟨k, k0, hk⟩ := hΨ0 p
    refine ⟨k, k0, fun z => ?_⟩
    have := hk (T.symm z)
    rw [LinearMap.comp_apply] at this
    rw [show (T.toLinearMap (T.symm z)) = z from T.apply_symm_apply z] at this
    exact this
  -- the values of the cells of s' on Psi(y)
  have cz : ∀ p u, 0 ≤ Ce s' p (Ψ (y u)) ∧ (Ce s' p (Ψ (y u)) = 0 ↔ Ce s p (Sum.elim (x s) (W s) u) = 0) := by
    intro p u
    obtain ⟨k, k0, hk⟩ := hΨ p
    have h := hF p u
    rw [hk] at h
    exact ⟨nonneg_of_mul_nonneg_right h.1 k0, by rw [← h.2, mul_eq_zero, or_iff_right k0.ne']⟩
  have lv : ∀ v, ∃ l : ℝ, 0 < l ∧ Ψ (y (.inl v)) = l • x s' v := by
    intro v
    obtain ⟨l, hl⟩ := A.kv s' v (Ψ (y (.inl v))) fun p hp => (cz p _).2.2 ((A.cv s p v).2.2 hp)
    obtain ⟨p, hp⟩ := A.ov v
    have h1 : 0 < Ce s' p (Ψ (y (.inl v))) := lt_of_le_of_ne (cz p _).1 fun e => hp ((A.cv s p v).2.1 ((cz p _).2.1 e.symm))
    rw [hl, map_smul, smul_eq_mul] at h1
    exact ⟨l, pos_of_mul_pos_left h1 (A.cv s' p v).1, hl⟩
  choose l l0 hl using lv
  have yy : ∀ j, ∃ m : ℝ, 0 < m ∧ ∀ z, G j (Ψ.symm z) = m * Y s' j z := by
    intro j
    have val : ∀ v, l v * G j (Ψ.symm (x s' v)) = G j (y (.inl v)) := fun v => by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← hl, LinearEquiv.symm_apply_apply]
    obtain ⟨m, hm⟩ := A.ky s' j ((G j).comp Ψ.symm.toLinearMap) fun v hv => by
      have := (hG j (.inl v)).2.2 ((A.yv s j v).2.2 hv)
      rw [← val v] at this
      exact (mul_eq_zero.1 this).resolve_left (l0 v).ne'
    have hm' : ∀ z, G j (Ψ.symm z) = m * Y s' j z := fun z => LinearMap.congr_fun hm z
    obtain ⟨v, hv⟩ := A.oy j
    have h1 : 0 < G j (y (.inl v)) := lt_of_le_of_ne (hG j _).1 fun e => hv ((A.yv s j v).2.1 ((hG j (.inl v)).2.1 e.symm))
    rw [← val v, hm'] at h1
    exact ⟨m, pos_of_mul_pos_left (pos_of_mul_pos_right h1 (l0 v).le) (A.yv s' j v).1, hm'⟩
  have lw : ∀ o, ∃ l : ℝ, 0 < l ∧ Ψ (y (.inr o)) = l • W s' o := by
    intro o
    obtain ⟨l, hl⟩ := A.kw s' o (Ψ (y (.inr o))) (fun p hp => (cz p _).2.2 ((A.cw s p o).2.2 hp)) fun j hj => by
      obtain ⟨m, m0, hm⟩ := yy j
      have h := hm (Ψ (y (.inr o)))
      rw [LinearEquiv.symm_apply_apply, (hG j (.inr o)).2.2 ((A.yw s j o).2.2 hj)] at h
      exact (mul_eq_zero.1 h.symm).resolve_left m0.ne'
    obtain ⟨p, hp⟩ := A.ow o
    have h1 : 0 < Ce s' p (Ψ (y (.inr o))) := lt_of_le_of_ne (cz p _).1 fun e => hp ((A.cw s p o).2.1 ((cz p _).2.1 e.symm))
    rw [hl, map_smul, smul_eq_mul] at h1
    exact ⟨l, pos_of_mul_pos_left h1 (A.cw s' p o).1, hl⟩
  choose l' l0' hl' using lw
  refine ⟨s', Ψ.symm, Sum.elim l l', ?_⟩
  rintro (v | o)
  · exact ⟨l0 v, by show _ = l v • Ψ.symm (x s' v); rw [← map_smul, ← hl, LinearEquiv.symm_apply_apply]⟩
  · exact ⟨l0' o, by show _ = l' o • Ψ.symm (W s' o); rw [← map_smul, ← hl', LinearEquiv.symm_apply_apply]⟩

end PT4.Pb
