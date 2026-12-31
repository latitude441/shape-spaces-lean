/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.RigidAssembly
public import Library.SymmetryExactAnyDim.Subgroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem a with the exact group, in the dimension d = D + 1, from the host lemma with the rigid clause.
That with `asmG` in the place of `asmS`: s is injective, its values are automorphisms, and each automorphism is a value.

Notes on the statements. No cited theorem.

=== STATEMENTS
* sym_of_host, symAll_of_host : Theorem a with the exact group, in the dimension d = D + 1, from the host lemma with the rigid clause.
-/

/-! # Symmetry exact any dim: from host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.G

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.GConv PT4.Mk PT4.Dm.Prm

open PT4.Pa (RA raI ra_rat iv iv_mul eqm eqm_apply)

open PT4Fin (Eh hom)

open PT4.Fp PT4.Fdm

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)

open PT4.Dm (EV)

open PU6 (IsPolytope IsCombIso IsProjIso)

set_option maxHeartbeats 1000000 in
theorem sym_of_host {D : ℕ} (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) : SymDim (D + 1) := by
  classical
  intro G _ _ ρ ρi ν _ S _ hS Sne hG nfix N0
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨A, B, Aa, hB⟩ := rho_lin ρ
  obtain ⟨V0, fV0, v0, pm0, hv0, va0, hA0, big, neg⟩ := inv_poly A Aa (by omega) (Fintype.card G)
  -- the polytope for the isometries
  let Q : V0 → Fin (D + 1) → ℝ := fun a => B.symm (v0 a)
  have hQ : IsPolytope Q := lin_poly B.symm hv0
  have Q0 : In0 Q := in0_neg hQ fun a => by obtain ⟨b, hb⟩ := neg a; exact ⟨b, by show B.symm (v0 b) = -B.symm (v0 a); rw [hb, map_neg]⟩
  have sy : ∀ g, Sy Q (ρ g) (pm0 g) := fun g a => by rw [hB, hA0]
  have fQ : ∀ Z, PU6.IsFace v0 Z → PU6.IsFace Q Z := fun Z h => by
    have := (proj_comb (lin_proj B.symm v0) Z).1 h; rwa [Equiv.coe_refl, Set.image_id] at this
  obtain ⟨act, Q', _, _, φ, X, H, u, R, cc, hH, Ha, a2, a4⟩ := base_ex (by omega) hv0 va0 A Aa pm0 hA0
    (fun g f h => ρi ((free_flag Q0 (flg_flag hv0 fQ f) (sy g) fun i => h _).trans (map_one ρ).symm)) (big.trans_le (flag_many hv0))
  have : Fintype (Fcs (hom v0) (D + 1)) := Fintype.ofFinite _
  -- the states
  have Al : ∀ g (z : Fin (D + 1) → ℝ), (∀ k, z k ∈ RA) → ∀ a, A g z a ∈ RA := fun g z hz a => by
    rw [show z = ∑ i, z i • (Pi.single i 1 : Fin (D + 1) → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
    refine sum_mem fun i _ => ?_
    rw [map_smul]; exact mul_mem (hz i) (raI.2 (Aa g i a))
  have sgA : ∀ i j : Fin (D + 2), (Pi.single i 1 : EV (D + 2)) j ∈ RA := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨st, _, E0, H0, actS, Ψ, Ψg, ar, cr⟩ := state_ex hS hG (κ := (Fcs (hom v0) (D + 1) × Fin (D + 2)) ⊕ (G × Fin (D + 2) × Fin (D + 2)))
    (Sum.elim (fun p => H p.1 p.2) fun p => TA A p.1 (Pi.single p.2.1 1) p.2.2) (by
      rintro (⟨n, a⟩ | ⟨g, i, a⟩)
      · exact Ha n a
      · refine raI.1 ?_
        show (Fin.cons ((Pi.single i 1 : EV (D + 2)) 0) (A g (Fin.tail (Pi.single i 1 : EV (D + 2)))) : EV (D + 2)) a ∈ RA
        refine Fin.cases ?_ (fun k => ?_) a
        · rw [Fin.cons_zero]; exact sgA _ _
        · rw [Fin.cons_succ]; exact Al g _ (fun k => sgA _ _) k)
  have Hr : ∀ n a, Reg E0 H0 fun _ => H n a := fun n a => cr (.inl (n, a))
  have Tr : ∀ g i a, Reg E0 H0 fun _ => TA A g (Pi.single i 1) a := fun g i a => cr (.inr (g, i, a))
  have ur : ∀ v a, Reg E0 H0 fun _ => u v a := fun v a => by
    have h1 : u v = iv (fm X H (Pi.single 0 1) 1 v) *ᵥ (fm X H (Pi.single 0 1) 1 v *ᵥ u v) := by
      rw [Matrix.mulVec_mulVec, iv_mul (fm_det R one_pos v), Matrix.one_mulVec]
    have h2 : fm X H (Pi.single 0 1) 1 v *ᵥ u v = Pi.single (Fin.last (D + 1)) 1 := by
      ext i
      refine Fin.lastCases ?_ (fun m => ?_) i
      · rw [fm_l, R.us, Pi.single_eq_same, one_mul]
      · rw [fm_c, (R.un _ v).2.2 ⟨m, rfl⟩, Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne]
    have h3 : u v a = iv (fm X H (Pi.single 0 1) 1 v) a (Fin.last (D + 1)) := by
      rw [h1, h2]; simp
    rw [h3]
    exact Reg.iv (A := fun _ => fm X H (Pi.single 0 1) 1 v) (fm_reg Hr (reg_single 0) Reg.one v) (fun _ => fm_det R one_pos v) a _
  -- an edge that g turns is a mirror edge
  have nf : ∀ g v i, sh g v = X.fl v i → ∀ y : PT4.Ari.Basic E0 H0, g • y ≠ y := fun g v i h y e => by
    have keep : ∀ j : Fin (D + 1), j ≠ i → pm0 g '' (φ v).1 (j.1 + 1) = (φ v).1 (j.1 + 1) := fun j hj => by
      rw [← a4, ← a2, h, X.f1 v i j hj, a2]
    have g1 : ρ g ≠ 1 := fun e1 => by
      have : g = 1 := ρi (e1.trans (map_one ρ).symm)
      rw [this] at h; exact X.fne v i (h.symm.trans (Prod.ext (one_mul _) rfl))
    obtain ⟨n, n0, hn, -⟩ := mirror_flag Q0 (flg_flag hv0 fQ (φ v)) (sy g) i (fun j hj => keep j hj) g1
    refine nfix g ⟨n, n0, hn⟩ (Ψ.symm y) (Ψ.injective ?_)
    rw [Ψg, Ψ.apply_symm_apply]; exact e
  have Kne : (PT4.Ari.Basic E0 H0).Nonempty := by obtain ⟨y, hy⟩ := Sne; exact ⟨_, (Ψ ⟨y, hy⟩).2⟩
  obtain ⟨V, fV, w, pm, b1, b2, b3, b4, b5, b6, b7, b8, b9, -⟩ := asmG cc R hH (TA_0 A) (TA_mul A) Kne ar zeB_reg zeB_abs zeB_inj zeB_c nf Hr ur Tr hD DH N0
  -- back to the isometries
  let W : S → V → Fin (D + 1) → ℝ := fun y a => B.symm (w (Ψ y) a)
  have BW : ∀ y, (fun a => B (W y a)) = w (Ψ y) := fun y => funext fun a => B.apply_symm_apply _
  have P0 : ∀ y, IsProjIso (W y) (w (Ψ y)) (Equiv.refl V) := fun y => by have := lin_proj B (W y); rwa [BW] at this
  have P1 : ∀ y (U : V → Fin (D + 1) → ℝ), IsProjIso (W y) U (Equiv.refl V) ↔ IsProjIso (w (Ψ y)) (fun a => B (U a)) (Equiv.refl V) := fun y U =>
    ⟨fun h => proj_trans (proj_trans (proj_symm (P0 y)) h) (lin_proj B U), fun h => proj_trans (proj_trans (P0 y) h) (proj_symm (lin_proj B U))⟩
  have P2 : ∀ y (U : V → Fin (D + 1) → ℝ), IsCombIso (W y) U (Equiv.refl V) → IsCombIso (w (Ψ y)) (fun a => B (U a)) (Equiv.refl V) := fun y U h =>
    comb_trans (comb_trans (comb_symm (proj_comb (P0 y))) h) (proj_comb (lin_proj B U))
  have Qp : ∀ y, IsPolytope (W y) := fun y => lin_poly B.symm (b3 _)
  have Qk : ∀ y y', IsCombIso (W y) (W y') (Equiv.refl V) := fun y y' => comb_trans (comb_trans (proj_comb (P0 y)) (b4 _ _)) (comb_symm (proj_comb (P0 y')))
  have Qu : ∀ y y', IsProjIso (W y) (W y') (Equiv.refl V) → y = y' := fun y y' h => by
    have := (P1 y (W y')).1 h; rw [BW] at this
    exact Ψ.injective ((b5 (Ψ y') (w (Ψ y')) (b4 _ _)).unique this (proj_refl _))
  have Qc : ∀ a k, Continuous fun y => W y a k := fun a k => by
    have h1 : Continuous fun y : S => w (Ψ y) a := continuous_pi fun k => (PT4.Fp.Reg.cont (b6 a k)).comp Ψ.continuous
    have h2 : Continuous B.symm := B.symm.toLinearMap.continuous_of_finiteDimensional
    exact (continuous_apply k).comp (h2.comp h1)
  have hom0 : ∀ y0 : S, ∃ Θ : Cls (W y0) ≃ₜ S, ∀ (r : Real (W y0)) (y : S), Θ (cl r) = y ↔ IsProjIso (W y) r.1 (Equiv.refl V) := fun y0 => by
    refine homeo_end Qp Qk (fun y y' => ⟨Qu y y', by rintro rfl; exact proj_refl _⟩) (fun y κ _ U σ hU => ?_) Qc (fun Z' _ U f Uc hU => ?_) y0
    · obtain ⟨k, hk, uk⟩ := b5 (Ψ y) _ (P2 y _ ((comb_re _ _ _).1 hU))
      refine ⟨Ψ.symm k, (P1 _ (fun a => U (σ a))).2 (by rw [Ψ.apply_symm_apply]; exact hk), fun y' hy' => ?_⟩
      rw [← uk _ ((P1 y' (fun a => U (σ a))).1 hy'), Ψ.symm_apply_apply]
    · have h1 := b8 Z' (fun z a => B (U z a)) (fun z => Ψ (f z)) (fun a k => ?_) fun z => (P1 _ _).1 (hU z)
      · have := Ψ.symm.continuous.comp h1
        have e : (Ψ.symm ∘ fun z => Ψ (f z)) = f := funext fun z => Ψ.symm_apply_apply _
        rwa [e] at this
      · have h2 : Continuous B := B.toLinearMap.continuous_of_finiteDimensional
        exact (continuous_apply k).comp (h2.comp (continuous_pi fun k => Uc a k))
  have mv : ∀ g y a, ρ g (pE (W y a)) = pE (W (g • y) (pm g a)) := fun g y a => by
    have h1 := b7 g (Ψ y) a
    rw [TA_cons, ← Ψg] at h1
    have h2 : A g (w (Ψ y) a) = w (Ψ (g • y)) (pm g a) := (Fin.cons_injective2 h1).2
    show ρ g (pE (B.symm _)) = pE (B.symm _)
    rw [hB, h2]
  obtain ⟨y0, hy0⟩ := Sne
  obtain ⟨Θ, hΘ⟩ := hom0 ⟨y0, hy0⟩
  -- g as a linear map
  let gl : G → (Fin (D + 1) → ℝ) ≃ₗ[ℝ] (Fin (D + 1) → ℝ) := fun g => B.trans ((A g).trans B.symm)
  have gW : ∀ g y a, gl g (W y a) = W (g • y) (pm g a) := fun g y a => by
    have h1 := mv g y a
    have h2 : ρ g (pE (W y a)) = pE (gl g (W y a)) := by
      have := hB g (B (W y a)); rw [B.symm_apply_apply] at this; exact this
    exact (WithLp.toLp_injective 2) (h2.symm.trans h1)
  have au : ∀ g, IsCombIso (W ⟨y0, hy0⟩) (W ⟨y0, hy0⟩) (pm g) := fun g => by
    have h1 : IsProjIso (W ⟨y0, hy0⟩) (W (g • ⟨y0, hy0⟩)) (pm g) :=
      ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (gl g), fun _ => 1, fun a => ⟨one_pos, by rw [one_smul, ← gW]; rfl⟩⟩
    exact comb_trans (proj_comb' h1) (Qk _ _)
  have ex : ∀ β : Equiv.Perm V, IsCombIso (W ⟨y0, hy0⟩) (W ⟨y0, hy0⟩) β → ∃ g, β = pm g := fun β hβ =>
    b9 trivial (Ψ ⟨y0, hy0⟩) β (comb_trans (comb_trans (comb_symm (proj_comb (P0 _))) hβ) (proj_comb (P0 _)))
  let s : G ≃* PT4.Grp.combAut (W ⟨y0, hy0⟩) := MulEquiv.ofBijective (pm.codRestrict (PT4.Grp.combAut (W ⟨y0, hy0⟩)) au)
    ⟨fun g g' h => b2 (congrArg Subtype.val h), fun β => by obtain ⟨g, hg⟩ := ex β.1 β.2; exact ⟨g, Subtype.ext hg.symm⟩⟩
  have sv : ∀ g, ((s g : PT4.Grp.combAut (W ⟨y0, hy0⟩)) : Equiv.Perm V) = pm g := fun g => rfl
  refine ⟨V, fV, W ⟨y0, hy0⟩, s, Θ, b1, Qp _, fun g r r' h => ?_, fun y => ⟨W y, Qp y, Qk _ y⟩, ?_, fun y => (hΘ _ _).2 (proj_refl _), mv⟩
  · replace h : ∀ a, r'.1 (pm g a) = r.1 a := h
    refine (hΘ _ _).2 ?_
    obtain ⟨h1, k, hk⟩ := (hΘ r _).1 rfl
    refine ⟨((LinearEquiv.refl ℝ ℝ).prodCongr (gl g)).symm.trans h1, fun b => k ((pm g).symm b), fun b => ⟨(hk _).1, ?_⟩⟩
    obtain ⟨a, rfl⟩ := (pm g).surjective b
    have e : ((LinearEquiv.refl ℝ ℝ).prodCongr (gl g)).symm (1, W (g • Θ (cl r)) (pm g a)) = (1, W (Θ (cl r)) a) := by
      rw [LinearEquiv.symm_apply_eq, ← gW]; rfl
    show h1 (((LinearEquiv.refl ℝ ℝ).prodCongr (gl g)).symm (1, W (g • Θ (cl r)) (pm g a))) = k ((pm g).symm (pm g a)) • ((1, r'.1 (pm g a)) : ℝ × (Fin (D + 1) → ℝ))
    rw [e, Equiv.symm_apply_apply, h a]; exact (hk a).2
  · exact Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun k => Qc a k) _

theorem symAll_of_host (H : ∀ D, 3 ≤ D → FamHostG True (D + 2)) : SymAll := fun d hd => by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  exact sym_of_host (by omega) (H D (by omega))

end PT4.Syd
