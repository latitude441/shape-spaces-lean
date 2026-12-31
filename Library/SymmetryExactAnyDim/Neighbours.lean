/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.RigidClause

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A LINEAR MAP OF CONFIGURATIONS KEEPS NEIGHBOURS OF AN INNER VERTEX IN ONE COPY. First step to the host statement FamHostG True.
Let psi be the hidden form, carried by Phi. It is >= 0 on all vectors of the second configuration, and 0 at X = (b, w) and at E = the image of (a, u'). Suppose E is not in the copy b. By (hid) all hidden forms of the copy b are > 0 at E, and all other facet forms of the copy b are > 0 at X. So all facet forms of the copy b are > 0 at R = X + d E for a small d > 0. For each vertex v of the copy b and small t > 0 the point R - t v is in the cone of the copy b, so psi(R - t v) >= 0; psi(R) = 0, so psi(v) = 0. So psi = 0 on the copy b, so psi = 0; but a facet form is not 0.

Notes on the statements. The names are not used. No cited theorem.

=== STATEMENTS
* nb_copy : A LINEAR MAP OF CONFIGURATIONS KEEPS NEIGHBOURS OF AN INNER VERTEX IN ONE COPY. First step to the host statement FamHostG True.
-/

/-! # Symmetry exact any dim: neighbours

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Syd

open PT4.Dm

variable {m : ℕ} {K U S A W I : Type} [Fintype U] [Fintype S] [Fintype I]

theorem nb_copy {x : K → U → EV m} {f : K → S → EV m} {h : K → EV m} {p : K → I → EV m} (P : ∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y)))
    {y y' : A → K} {M M' : A → EV m ≃ₗ[ℝ] EV m} {z z' : W → EV m} (C : Cf x f y M z) (C' : Cf x f y' M' z') (Φ : EV m ≃ₗ[ℝ] EV m) (σ : (A × U) ⊕ W ≃ (A × U) ⊕ W) (l : (A × U) ⊕ W → ℝ)
    (H : ∀ v, 0 < l v ∧ Φ (cv x y M z v) = l v • cv x y' M' z' (σ v)) {a b : A} {u u' w : U} {s : S} (hu : f (y a) s ⬝ᵥ x (y a) u = 0) (hu' : f (y a) s ⬝ᵥ x (y a) u' = 0)
    (e : σ (.inl (a, u)) = .inl (b, w)) (inn : ∀ i : Option I, 0 < Dm.fct (h (y' b)) (p (y' b)) (f (y' b)) (.inl i) ⬝ᵥ x (y' b) w) : ∃ w', σ (.inl (a, u')) = .inl (b, w') := by
  by_contra k
  push Not at k
  -- the form psi
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EV m, ∀ v, ψ ⬝ᵥ v = f (y a) s ⬝ᵥ (M a).symm (Φ.symm v) := ⟨dv ((vd (f (y a) s)).comp ((Φ.symm.trans (M a).symm).toLinearMap)), fun v => by rw [dv_dot]; rfl⟩
  have hv : ∀ v, ψ ⬝ᵥ cv x y' M' z' (σ v) = (l v)⁻¹ * (f (y a) s ⬝ᵥ (M a).symm (cv x y M z v)) := fun v => by
    have : cv x y' M' z' (σ v) = (l v)⁻¹ • Φ (cv x y M z v) := by rw [(H v).2, smul_smul, inv_mul_cancel₀ (H v).1.ne', one_smul]
    rw [hψ, this, map_smul, map_smul, LinearEquiv.symm_apply_apply, dotProduct_smul, smul_eq_mul]
  have own : ∀ u, (M a).symm (cv x y M z (.inl (a, u))) = x (y a) u := fun u => (M a).symm_apply_apply _
  have nn : ∀ v, 0 ≤ ψ ⬝ᵥ cv x y' M' z' v := fun v => by
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [hv]
    refine mul_nonneg (inv_pos.2 (H v).1).le ?_
    by_cases q : ∃ u, v = .inl (a, u)
    · obtain ⟨u, rfl⟩ := q
      rw [own]; exact (P (y a)).nn (.inr s) u
    · push Not at q
      exact (C.hid a s v q).le
  have z0 : ψ ⬝ᵥ cv x y' M' z' (.inl (b, w)) = 0 := by rw [← e, hv, own, hu, mul_zero]
  have z1 : ψ ⬝ᵥ cv x y' M' z' (σ (.inl (a, u'))) = 0 := by rw [hv, own, hu', mul_zero]
  -- in the frame of the copy b
  let X := x (y' b)
  let F := Dm.fct (h (y' b)) (p (y' b)) (f (y' b))
  let E := (M' b).symm (cv x y' M' z' (σ (.inl (a, u'))))
  have Eh : ∀ τ, 0 < F (.inr τ) ⬝ᵥ E := fun τ => C'.hid b τ _ k
  obtain ⟨χ, hχ⟩ : ∃ χ : EV m, ∀ v, χ ⬝ᵥ v = ψ ⬝ᵥ M' b v := ⟨dv ((vd ψ).comp (M' b).toLinearMap), fun v => by rw [dv_dot]; rfl⟩
  have c0 : χ ⬝ᵥ X w = 0 := (hχ _).trans z0
  have c1 : χ ⬝ᵥ E = 0 := by rw [hχ]; show ψ ⬝ᵥ M' b ((M' b).symm _) = 0; rw [LinearEquiv.apply_symm_apply]; exact z1
  have cn : ∀ i, 0 ≤ χ ⬝ᵥ X i := fun i => by rw [hχ]; exact nn (.inl (b, i))
  have cone : ∀ v, (∀ g, 0 ≤ F g ⬝ᵥ v) → 0 ≤ χ ⬝ᵥ v := fun v hv => by
    obtain ⟨c, c0, rfl⟩ := (P (y' b)).comp v hv
    rw [dotProduct_sum]
    exact Finset.sum_nonneg fun i _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 i) (cn i)
  have small : ∀ q r : ℝ, 0 < q → ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < q + d * r := fun q r hq => by
    have : ContinuousAt (fun d : ℝ => q + d * r) 0 := by fun_prop
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (by simpa using hq)))
  -- an inner point R of the copy b with psi(R) = 0
  obtain ⟨d, dF, d0⟩ : ∃ d : ℝ, (∀ g, 0 < F g ⬝ᵥ X w + d * (F g ⬝ᵥ E)) ∧ 0 < d := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ g, 0 < F g ⬝ᵥ X w + d * (F g ⬝ᵥ E)) ∧ 0 < d := by
      refine (eventually_all.2 fun g => ?_).and self_mem_nhdsWithin
      rcases g with i | τ
      · exact small _ _ (inn i)
      · filter_upwards [self_mem_nhdsWithin] with d hd
        exact add_pos_of_nonneg_of_pos ((P (y' b)).nn (.inr τ) w) (mul_pos hd (Eh τ))
    exact this.exists
  have all0 : ∀ i, χ ⬝ᵥ X i = 0 := fun i => by
    obtain ⟨t, tF, t0⟩ : ∃ t : ℝ, (∀ g, 0 < (F g ⬝ᵥ X w + d * (F g ⬝ᵥ E)) + t * -(F g ⬝ᵥ X i)) ∧ 0 < t :=
      ((eventually_all.2 fun g => small _ _ (dF g)).and self_mem_nhdsWithin).exists
    have := cone (X w + d • E - t • X i) fun g => by
      have := tF g
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linarith
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, c0, c1] at this
    have a := cn i
    by_contra q
    have : 0 < t * (χ ⬝ᵥ X i) := mul_pos t0 (lt_of_le_of_ne a (Ne.symm q))
    linarith
  -- so the form is 0
  have χ0 : χ = 0 := by
    refine dotProduct_eq_zero _ fun v => ?_
    obtain ⟨t, tF, t0⟩ : ∃ t : ℝ, (∀ g, 0 < (F g ⬝ᵥ X w + d * (F g ⬝ᵥ E)) + t * (F g ⬝ᵥ v)) ∧ 0 < t :=
      ((eventually_all.2 fun g => small _ _ (dF g)).and self_mem_nhdsWithin).exists
    obtain ⟨c, -, hc⟩ := (P (y' b)).comp (X w + d • E + t • v) fun g => by
      have := tF g
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; exact this.le
    have := congrArg (fun v => χ ⬝ᵥ v) hc
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, c0, c1, dotProduct_sum] at this
    rw [Finset.sum_eq_zero fun i _ => by rw [show χ ⬝ᵥ x (y' b) i = 0 from all0 i, mul_zero]] at this
    have : t * (χ ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  obtain ⟨i, hi⟩ := (P (y a)).nz (.inr s)
  have := hχ ((M' b).symm (Φ (M a (x (y a) i))))
  rw [χ0, zero_dotProduct, LinearEquiv.apply_symm_apply, hψ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
  exact absurd this hi.ne

end PT4.Syd
