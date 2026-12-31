/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Host
public import Library.FacetEveryDimension.Open

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A RATIONAL FRAME: `rat_frame`: near each real frame there is a frame with rational coefficients, both ways, with the same strict conditions.
Fix a rational frame c0. Each frame is c0 followed by a matrix A with det A /= 0; A and the inverse of A are continuous in A. All strict conditions are strict inequalities between continuous functions of the vectors theta w and theta^-1 v, so they hold for A' near A. Rational matrices are dense, and the inverse of a rational matrix is rational.

Notes on the statements. For each r and each real star. No cited theorem.

=== STATEMENTS
* rat_frame : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Near each real frame there is a frame with rational coefficients in both directions that satisfies the same strict conditions (`rat_frame`).
* oc_openT : The strict conditions are open in the frame
* iv_rat : The inverse of a rational matrix is rational
-/

/-! # Facet family dim: open star

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm.W

export PT4.Pa (iv)

end PT4.Fdm.W

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W PT4.Fdm

open PT4.Dim (F5 FF Ix one)

open PT4.Fm (IsRat)

open PT4.Pa (iv iv_mul mul_iv iv_cont eqm)

section

variable {r : ℕ} {X : Type} [TopologicalSpace X] {x0 : X} {I V J : Type} [Finite I] [Finite V] [Finite J] {θ : X → FF r ≃ₗ[ℝ] EV (r + 5)} {h0 : EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I}

/-- THE STRICT CONDITIONS ARE OPEN IN THE FRAME -/
theorem oc_openT {W Δ : ℝ} {y : V → EV (r + 5)} {P G : I → EV (r + 5)} (tf : ∀ w, ContinuousAt (fun x => θ x w) x0) (tb : ∀ v : X → EV (r + 5), ContinuousAt v x0 → ContinuousAt (fun x => (θ x).symm (v x)) x0) (h00 : h0 ⬝ᵥ θ x0 (one, 0) ≠ 0)
    (h : OC (θ x0) h0 d q W Δ y P G) : ∀ᶠ x in 𝓝 x0, OC (θ x) h0 d q W Δ y P G := by
  have p0 : ∀ e, P e ⬝ᵥ θ x0 (one, 0) ≠ 0 := fun e => (h.inn e).1.ne'
  have c1 := tf (one, 0)
  have cg : ∀ c, ContinuousAt (fun x => cfg (θ x) y P G c) x0 := by
    rintro (f | e)
    · exact continuousAt_const
    · exact continuousAt_const.sub ((continuousAt_const.div (dot_at continuousAt_const c1) (p0 e)).smul c1)
  have cw : ∀ c, ContinuousAt (fun x => cf (θ x) y P G c) x0 := fun c => tb _ (cg c)
  have ch : ∀ j, ContinuousAt (fun x => d.hgt j (cf (θ x) y P G (q j))) x0 := fun j => hgt_at d j (cw (q j)) (h.bd (q j)).2.1.ne'
  have cl : ∀ e, ContinuousAt (fun x => lift (θ x) h0 (geo (θ x) (P e) (G e))) x0 := fun e => (dot_at continuousAt_const (cg (.inr e))).div (dot_at continuousAt_const c1) h00
  have ca : ∀ e e', ContinuousAt (fun x => ab (θ x) h0 (P e) (geo (θ x) (P e') (G e'))) x0 := fun e e' => (dot_at continuousAt_const (cg (.inr e'))).sub ((cl e').mul (dot_at continuousAt_const c1))
  have imp : ∀ {p : Prop} {R : X → Prop}, (p → ∀ᶠ x in 𝓝 x0, R x) → ∀ᶠ x in 𝓝 x0, p → R x := fun {p R} H => by
    by_cases k : p
    · exact (H k).mono fun x a _ => a
    · exact Eventually.of_forall fun x a => absurd a k
  have e1 : ∀ᶠ x in 𝓝 x0, ∀ c, Bd W (cf (θ x) y P G c) := eventually_all.2 fun c => bd_open (cw c) (h.bd c)
  have e2 : ∀ᶠ x in 𝓝 x0, ∀ j, 0 < dg d q (cf (θ x) y P G) j ∧ dg d q (cf (θ x) y P G) j < Δ := eventually_all.2 fun j =>
    (((ch j).sub continuousAt_const).eventually (lt_mem_nhds (h.ht j).1)).and (((ch j).sub continuousAt_const).eventually (gt_mem_nhds (h.ht j).2))
  have e3 : ∀ᶠ x in 𝓝 x0, ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (cf (θ x) y P G (q j))) (cf (θ x) y P G c) := eventually_all.2 fun j => eventually_all.2 fun c => imp fun k =>
    ((pin_c d j).continuousAt.comp ((ch j).prodMk (cw c))).eventually (lt_mem_nhds (h.pin j c k))
  have e4 : ∀ᶠ x in 𝓝 x0, ∀ e, InnP W (pf (θ x) (P e)) := eventually_all.2 fun e => inn_open (φ := fun x => pf (θ x) (P e)) (fun w => dot_at continuousAt_const (tf w)) (h.inn e)
  have e5 : ∀ᶠ x in 𝓝 x0, ∀ e, 0 < lift (θ x) h0 (geo (θ x) (P e) (G e)) := eventually_all.2 fun e => (cl e).eventually (lt_mem_nhds (h.up e))
  have e6 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → 0 < ab (θ x) h0 (P e) (geo (θ x) (P e') (G e')) := eventually_all.2 fun e => eventually_all.2 fun e' => imp fun k => (ca e e').eventually (lt_mem_nhds (h.s2 e e' k))
  have e7 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → ab (θ x) h0 (P e) (geo (θ x) (P e) (G e)) * ab (θ x) h0 (P e') (geo (θ x) (P e') (G e')) < ab (θ x) h0 (P e) (geo (θ x) (P e') (G e')) * ab (θ x) h0 (P e') (geo (θ x) (P e) (G e)) :=
    eventually_all.2 fun e => eventually_all.2 fun e' => imp fun k => ((ca e e).mul (ca e' e')).eventually_lt ((ca e e').mul (ca e' e)) (h.s3 e e' k)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7] with x a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

end

/-- the inverse of a rational matrix is rational -/
theorem iv_rat {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) (i j : n) : IsRat (iv (B.map fun x : ℚ => (x : ℝ)) i j) := by
  have e : (B.map fun x : ℚ => (x : ℝ)) = (Rat.castHom ℝ).mapMatrix B := rfl
  refine ⟨B.det⁻¹ * B.adjugate i j, ?_⟩
  rw [iv, e, ← RingHom.map_det, ← RingHom.map_adjugate]
  show ((B.det : ℚ) : ℝ)⁻¹ * ((B.adjugate i j : ℚ) : ℝ) = _
  push_cast; rfl

section

variable {r : ℕ}

/-- the coordinates of the frame space in one list -/
noncomputable def co5 (r : ℕ) : FF r ≃ₗ[ℝ] (Fin (r + 5) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 5) (Fin r) ℝ ℝ).symm.trans (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.symm.trans (Equiv.refl _) : Fin (5 + r) ≃ Fin 5 ⊕ Fin r) |>.trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_comm r 5))))

/-- the place of a coordinate -/
def pl5 (r : ℕ) (k : Fin 5 ⊕ Fin r) : Fin (r + 5) := (finCongr (Nat.add_comm r 5)).symm (finSumFinEquiv k)

theorem co5_app (w : FF r) (k : Fin 5 ⊕ Fin r) : co5 r w (pl5 r k) = Sum.elim w.1 w.2 k := by
  show Sum.elim w.1 w.2 (finSumFinEquiv.symm ((finCongr (Nat.add_comm r 5)) ((finCongr (Nat.add_comm r 5)).symm (finSumFinEquiv k)))) = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem pl5_sur (i : Fin (r + 5)) : ∃ k, pl5 r k = i := ⟨finSumFinEquiv.symm ((finCongr (Nat.add_comm r 5)) i), by unfold pl5; rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

theorem pl5_inj {k k' : Fin 5 ⊕ Fin r} (h : pl5 r k = pl5 r k') : k = k' := finSumFinEquiv.injective ((finCongr (Nat.add_comm r 5)).symm.injective h)

theorem co5_symm (v : Fin (r + 5) → ℝ) : (∀ m, ((co5 r).symm v).1 m = v (pl5 r (.inl m))) ∧ ∀ j, ((co5 r).symm v).2 j = v (pl5 r (.inr j)) := by
  constructor
  · intro m; have := co5_app ((co5 r).symm v) (.inl m); rw [LinearEquiv.apply_symm_apply] at this; exact this.symm
  · intro m; have := co5_app ((co5 r).symm v) (.inr m); rw [LinearEquiv.apply_symm_apply] at this; exact this.symm

theorem co5_single (k : Fin 5 ⊕ Fin r) (w : FF r) (h : Sum.elim w.1 w.2 = Pi.single k 1) : co5 r w = Pi.single (pl5 r k) 1 := by
  funext i
  obtain ⟨k', rfl⟩ := pl5_sur i
  rw [co5_app, h]
  by_cases e : k' = k
  · subst e; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun q => e (pl5_inj q)]

/-- the frame of a matrix -/
noncomputable def frM {A : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ} (h : A.det ≠ 0) : FF r ≃ₗ[ℝ] EV (r + 5) := (co5 r).trans (eqm h)

theorem frM_rat {B : Matrix (Fin (r + 5)) (Fin (r + 5)) ℚ} (h : (B.map fun x : ℚ => (x : ℝ)).det ≠ 0) : RatIso (frM h) where
  e i a := by
    have e : frM h (cE r i) a = (B.map fun x : ℚ => (x : ℝ)) a (pl5 r (.inl i)) := by
      show ((B.map fun x : ℚ => (x : ℝ)) *ᵥ co5 r (cE r i)) a = _
      rw [co5_single (.inl i) _ (by funext k; rcases k with k | k <;> simp [cE, Pi.single_apply]), Matrix.mulVec_single_one]; rfl
    rw [e]; exact ⟨_, rfl⟩
  s i a := by
    have e : frM h (PT4.Dim.pp i) a = (B.map fun x : ℚ => (x : ℝ)) a (pl5 r (.inr i)) := by
      show ((B.map fun x : ℚ => (x : ℝ)) *ᵥ co5 r (PT4.Dim.pp i)) a = _
      rw [co5_single (.inr i) _ (by funext k; rcases k with k | k <;> simp [PT4.Dim.pp, Pi.single_apply]), Matrix.mulVec_single_one]; rfl
    rw [e]; exact ⟨_, rfl⟩
  e' i m := by
    show IsRat (((co5 r).symm (iv _ *ᵥ Pi.single i 1)).1 m)
    rw [(co5_symm _).1, Matrix.mulVec_single_one]; exact iv_rat B _ _
  s' i m := by
    show IsRat (((co5 r).symm (iv _ *ᵥ Pi.single i 1)).2 m)
    rw [(co5_symm _).2, Matrix.mulVec_single_one]; exact iv_rat B _ _

/-- A RATIONAL FRAME WITH THE SAME STRICT CONDITIONS -/
theorem rat_frame {I V J : Type} [Finite I] [Finite V] [Finite J] {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {h0 : EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I} {W Δ : ℝ} {y : V → EV (r + 5)} {P G : I → EV (r + 5)} (hin : InnP W (-pf θ h0)) (h : OC θ h0 d q W Δ y P G) :
    ∃ θ' : FF r ≃ₗ[ℝ] EV (r + 5), RatIso θ' ∧ InnP W (-pf θ' h0) ∧ OC θ' h0 d q W Δ y P G := by
  let A0 : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ := LinearMap.toMatrix' ((co5 r).symm.trans θ).toLinearMap
  have A0v : ∀ v, A0 *ᵥ v = θ ((co5 r).symm v) := fun v => LinearMap.toMatrix'_mulVec _ v
  have d0 : A0.det ≠ 0 := by
    have : IsUnit A0.det := by rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' _
    exact this.ne_zero
  let X := {A : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ // A.det ≠ 0}
  let x0 : X := ⟨A0, d0⟩
  let Θ : X → FF r ≃ₗ[ℝ] EV (r + 5) := fun x => frM x.2
  have e0 : Θ x0 = θ := LinearEquiv.ext fun w => by show A0 *ᵥ co5 r w = _; rw [A0v, LinearEquiv.symm_apply_apply]
  have tf : ∀ w, ContinuousAt (fun x => Θ x w) x0 := fun w => by
    have : Continuous fun x : X => x.1 *ᵥ co5 r w := continuous_subtype_val.matrix_mulVec continuous_const
    exact this.continuousAt
  have tb : ∀ v : X → EV (r + 5), ContinuousAt v x0 → ContinuousAt (fun x => (Θ x).symm (v x)) x0 := fun v hv => by
    have c1 : ContinuousAt (fun x : X => iv x.1) x0 := iv_cont continuous_subtype_val d0
    have c2 : Continuous fun p : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ × EV (r + 5) => p.1 *ᵥ p.2 := continuous_fst.matrix_mulVec continuous_snd
    have c3 : Continuous (co5 r).symm := LinearMap.continuous_of_finiteDimensional (co5 r).symm.toLinearMap
    exact c3.continuousAt.comp (c2.continuousAt.comp (f := fun x : X => (iv x.1, v x)) (c1.prodMk hv))
  have h00 : h0 ⬝ᵥ Θ x0 (one, 0) ≠ 0 := by
    rw [e0]; have := hin.1; rw [LinearMap.neg_apply] at this; exact (neg_pos.1 this).ne
  have H1 : ∀ᶠ x in 𝓝 x0, OC (Θ x) h0 d q W Δ y P G := oc_openT tf tb h00 (by rw [e0]; exact h)
  have H2 : ∀ᶠ x in 𝓝 x0, InnP W (-pf (Θ x) h0) := inn_open (φ := fun x => -pf (Θ x) h0) (fun w => (dot_at continuousAt_const (tf w)).neg) (by show InnP W (-pf (Θ x0) h0); rw [e0]; exact hin)
  have H := H2.and H1
  rw [nhds_subtype_eq_comap, eventually_comap] at H
  have od : ∀ᶠ A : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ in 𝓝 A0, A.det ≠ 0 := (continuous_id.matrix_det.continuousAt (x := A0)).eventually_ne d0
  obtain ⟨O, hO, oO, xO⟩ := eventually_nhds_iff.1 (H.and od)
  have dn : DenseRange fun M : Fin (r + 5) → Fin (r + 5) → ℚ => (fun i j => (M i j : ℝ) : Fin (r + 5) → Fin (r + 5) → ℝ) := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨M, hM⟩ := dn.exists_mem_open oO ⟨_, xO⟩
  obtain ⟨a1, a2⟩ := hO _ hM
  have dM : ((Matrix.of M).map fun x : ℚ => (x : ℝ)).det ≠ 0 := a2
  exact ⟨frM dM, frM_rat dM, a1 ⟨_, dM⟩ rfl⟩

end

end PT4.Fdm.W
