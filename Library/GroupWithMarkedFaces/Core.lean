/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.BaseFamily
public import Library.GroupWithMarkedFaces.States
public import Library.SymmetryExactAnyDim.FromHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem D for marked facets, and Lemma 3.2. Written from the Lean proof.

core. (1) There is a polytope that the isometries of G keep, with a coloured simple polytope over it whose coordinates are algebraic, such that an element that turns one of its edges is a reflection. Replace S by its regular model, in which these numbers are regular constants. The families F_j stay regular. (2) The theorem on lists of shapes gives an open family of polytopes with the marked facets F_j(y), and good_corner gives it a good corner. (3) The frames, the shear and base_top give the family with the group, and the assembly theorem gives the polytopes. (4) mark_face: the marked facet of the block at (g, q0) has no special corner, so it is a face of the new polytope with the same vertices up to positive factors. The block for the image of y under the inverse of g has there the shape F_j at this point, and the frame W_g is linear. A realization in the class of y is projectively equivalent to the polytope of y, so its face has the same shape. (5) The family gives the homeomorphism from the space of the classes to S, the isomorphism from G to the group of the automorphisms and the realizations that the isometries permute.

=== STATEMENTS
* core : Let D >= 2, let a finite group G of linear isometries of R^(D+1) act by basic maps on a non-empty basic set S such that no reflection in G fixes a point of S, and let F_j be finitely many regular families over S of realizations of D-polytopes. If the host theorem holds for the vectors of dimension D + 2, then for each N there is a (D+1)-polytope with more than N vertices whose group of automorphisms is isomorphic to G by some s and whose space of classes is homeomorphic to S with the action, with realizations that the isometries permute and with pairwise disjoint lists e(g,j) of names such that e(hg,j) = s(h) e(g,j) and such that in each realization in the class of y the list e(g,j) is a marked face with the shape F_j at the image of y under the inverse of g.
* mark_face : The marked facet of the block at the corner (g, q0) is a marked face of the assembled polytope with the shape that belongs to this block.
-/

/-! # Group with marked faces: core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.G

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

export PT4.G (Real)

open PT4.Syd

open PT4.GConv PT4.Mk PT4.Dm.Prm

open PT4.Pa (RA raI ra_rat iv_mul)

open PT4Fin (Eh hom)

open PT4.Fp PT4.Fdm

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)

open PT4.Dm (EV)

open PT4.Dma (CF MarkC Mark list_top shE)

open PU6 (IsPolytope IsCombIso IsProjIso)

/-- a marked facet of the block at the corner g is a face of the polytope over y with the shape of the state g^-1 y -/
theorem mark_face {D : ℕ} {N G Q K A G0 st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype K] [Fintype A] [Fintype G0]
    {X : SCmb D N (G × Q)} {H : N → EV (D + 2)} {u : G × Q → EV (D + 2)} {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {q0 : Q} {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (PT4.Ari.Basic E0 H0)]
    {Fm : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ} (R : Frm X H u T q0 Fm) {xc : PT4.Ari.Basic E0 H0 → Option (A ⊕ G0) → EV (D + 2)} {W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop} {O : Type}
    {F : PT4.Ari.Basic E0 H0 → O → Fin D → ℝ} {e : O → A} (m : MarkC xc W F e) {V : Type} (w : PT4.Ari.Basic E0 H0 → V → Fin (D + 1) → ℝ) {eV : Orb G A → V} (ei : Function.Injective eV)
    (p0 : ∀ y b, 0 < tX u q0 Fm xc y (.inl b) 0) (ew : ∀ y b, (Fin.cons 1 (w y (eV b)) : EV (D + 2)) = (tX u q0 Fm xc y (.inl b) 0)⁻¹ • tX u q0 Fm xc y (.inl b))
    (fc : ∀ k, (∀ v, ¬ tZ X q0 W k (.inr v)) → ∀ y, PU6.IsFace (w y) (eV '' {a | tZ X q0 W k (.inl a)})) (g : G) (y : PT4.Ari.Basic E0 H0) :
    FaceAs (F (g⁻¹ • y)) (w y) fun o => eV (g, e o) := by
  refine ⟨fun o o' h => m.inj (congrArg Prod.snd (ei h)), ?_, ?_⟩
  · obtain ⟨k, hk⟩ := m.fac
    have h := fc (.inr (g, k)) (by
      rintro ⟨g', q | a⟩ h
      · exact h
      · obtain ⟨o, ho⟩ := (hk _).1 h.2; exact Sum.inr_ne_inl ho) y
    have es : eV '' {a | tZ X q0 W (.inr (g, k)) (.inl a)} = Set.range fun o => eV (g, e o) := by
      ext v; constructor
      · rintro ⟨⟨g', a⟩, ⟨h1, h2⟩, rfl⟩
        obtain ⟨o, ho⟩ := (hk _).1 h2
        have h1 : g' = g := h1
        have ho : a = e o := Sum.inl.inj ho
        exact ⟨o, by rw [h1, ho]⟩
      · rintro ⟨o, rfl⟩
        exact ⟨(g, e o), ⟨rfl, (hk _).2 ⟨o, rfl⟩⟩, rfl⟩
    rwa [es] at h
  · obtain ⟨φ, c, h1, h2⟩ := m.shp (g⁻¹ • y)
    refine ⟨(chE (D + 1)).symm.toLinearMap ∘ₗ (Fm g).mulVecLin ∘ₗ φ, fun o => c o * tX u q0 Fm xc y (.inl (g, e o)) 0, ?_, fun o => ⟨mul_pos (h2 o).1 (p0 _ _), ?_⟩⟩
    · have h3 : Function.Injective (Fm g).mulVecLin := fun a b h => by
        have h : Fm g *ᵥ a = Fm g *ᵥ b := h
        rw [← app_iv R g a, h, app_iv R]
      exact (chE (D + 1)).symm.injective.comp (h3.comp h1)
    · show (chE (D + 1)).symm (Fm g *ᵥ φ (hom (F (g⁻¹ • y)) o)) = _
      rw [(h2 o).2, LinearEquiv.symm_apply_eq, map_smul]
      have e2 : chE (D + 1) (1, w y (eV (g, e o))) = (tX u q0 Fm xc y (.inl (g, e o)) 0)⁻¹ • tX u q0 Fm xc y (.inl (g, e o)) := ew y (g, e o)
      rw [e2, smul_smul, mul_assoc, mul_inv_cancel₀ (p0 y (g, e o)).ne', mul_one, Matrix.mulVec_smul]; rfl

set_option maxHeartbeats 2000000 in
/-- all facets of one dimension, the list given by representatives of the orbits -/
theorem core {D : ℕ} (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) {G : Type} [Group G] [Finite G] (ρ : G →* (PT4.Abs.Ed (D + 1) ≃ₗᵢ[ℝ] PT4.Abs.Ed (D + 1))) (ρi : Function.Injective ρ)
    {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : PT4.G.Basic S) (Sne : S.Nonempty) (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (nfix : NoFix ρ S)
    {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {gg : ∀ j, I j → Fin D → ℝ} (F : ∀ j, S → Real (gg j)) (hF : ∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) (N0 : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (D + 1) → ℝ) (s : G ≃* PT4.Grp.combAut v) (Θ : Cls v ≃ₜ S) (e : G → ∀ j, I j → V), N0 < Fintype.card V ∧ IsPolytope v ∧
      (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧ Geo ρ S v (fun g => (s g : Equiv.Perm V)) Θ ∧
      (∀ h g j i, e (h * g) j i = (s h : Equiv.Perm V) (e g j i)) ∧ (∀ g g' j j' i i', e g j i = e g' j' i' → g = g' ∧ j = j') ∧ ∀ (w : Real v) g j, FaceAs (F j (g⁻¹ • Θ (cl w))).1 w.1 (e g j) := by
  classical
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
  obtain ⟨st, _, E0, H0, actS, Ψ, Ψg, ar, cr, ι, hι⟩ := state_ex' hS hG (κ := (Fcs (hom v0) (D + 1) × Fin (D + 2)) ⊕ (G × Fin (D + 2) × Fin (D + 2)))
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
    have h1 : u v = iv (Syd.fm X H (Pi.single 0 1) 1 v) *ᵥ (Syd.fm X H (Pi.single 0 1) 1 v *ᵥ u v) := by
      rw [Matrix.mulVec_mulVec, iv_mul (Syd.fm_det R one_pos v), Matrix.one_mulVec]
    have h2 : Syd.fm X H (Pi.single 0 1) 1 v *ᵥ u v = Pi.single (Fin.last (D + 1)) 1 := by
      ext i
      refine Fin.lastCases ?_ (fun m => ?_) i
      · rw [Syd.fm_l, R.us, Pi.single_eq_same, one_mul]
      · rw [Syd.fm_c, (R.un _ v).2.2 ⟨m, rfl⟩, Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne]
    have h3 : u v a = iv (Syd.fm X H (Pi.single 0 1) 1 v) a (Fin.last (D + 1)) := by
      rw [h1, h2]; simp
    rw [h3]
    exact Reg.iv (A := fun _ => Syd.fm X H (Pi.single 0 1) 1 v) (Syd.fm_reg Hr (reg_single 0) Reg.one v) (fun _ => Syd.fm_det R one_pos v) a _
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
  have uT : ∀ g v, u (sh g v) = TA A g (u v) := fun g v => by
    obtain ⟨t, ht⟩ := R.uk (sh g v) (TA A g (u v)) fun i => by rw [cc, hH]; exact (R.un _ _).2.2 ⟨i, rfl⟩
    have h1 := congrArg (Pi.single 0 1 ⬝ᵥ ·) ht
    simp only [dotProduct_smul, R.us, smul_eq_mul, mul_one] at h1
    rw [s0_dot, TA_0, ← s0_dot (u v), R.us] at h1
    rw [ht, ← h1, one_smul]
  -- the list of the families as one block
  have sf := fun j => PT4.Hd.same (F j)
  obtain ⟨Am, Gm, Φm, _, _, _, x0, l0, Z0, em, T0, Q4, mk, ap⟩ := list_top (D := D) hD Kne J I (fun j y => (F j (Ψ.symm y)).1) (fun j y => (F j _).2.1) (fun j y y' => (sf j).2 _ _) fun j i a => reg_back hι (hF j i a)
  obtain ⟨G0, K, _, _, xc, lc, W, C, br, mC⟩ := good_corner hD Kne T0 Q4
  obtain ⟨q1, q0, hq⟩ := exists_pair_ne Q'
  -- the base family and the polytopes
  obtain ⟨Fm, FR, Fr⟩ := frm_ex cc R hH (TA_0 A) (TA_mul A) Hr Tr q0
  obtain ⟨n, nr, ng, k1, k2, l1, b0⟩ := shear_ex R FR ar Hr ur Fr C
  have TF := base_top (by omega) R FR (C.shear nr) br cc hH uT ar Hr ur Fr nf k1 k2 l1 b0
  have : Nontrivial (Qn Q' q0 G0) := by obtain ⟨γ, -⟩ := br 0; exact ⟨.inl ⟨q1, hq⟩, .inr γ, Sum.inl_ne_inr⟩
  obtain ⟨V, fV, w, pm, eV, b1, b2, b3, b4, b5, b6, b7, b8, b9, e1, e2, e3, e4⟩ := asmT TF Kne ar Tr (TA_mul A) (TA_0 A) zeB_reg zeB_inj zeB_c hD (PT4.Jc.Ns.goodTablesN hD DH) N0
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
    b9 (Ψ ⟨y0, hy0⟩) β (comb_trans (comb_trans (comb_symm (proj_comb (P0 _))) hβ) (proj_comb (P0 _)))
  let s : G ≃* PT4.Grp.combAut (W ⟨y0, hy0⟩) := MulEquiv.ofBijective (pm.codRestrict (PT4.Grp.combAut (W ⟨y0, hy0⟩)) au)
    ⟨fun g g' h => b2 (congrArg Subtype.val h), fun β => by obtain ⟨g, hg⟩ := ex β.1 β.2; exact ⟨g, Subtype.ext hg.symm⟩⟩
  have sv : ∀ g, ((s g : PT4.Grp.combAut (W ⟨y0, hy0⟩)) : Equiv.Perm V) = pm g := fun g => rfl
  refine ⟨V, fV, W ⟨y0, hy0⟩, s, Θ, fun g j i => eV (g, .inr (em j i)), b1, Qp _, fun g r r' h => ?_, ⟨fun y => ⟨W y, Qp y, Qk _ y⟩, ?_, fun y => (hΘ _ _).2 (proj_refl _), mv⟩,
    fun h g j i => e2 h (g, .inr (em j i)), fun g g' j j' i i' h => ?_, fun r g j => ?_⟩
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
  · have h1 := e1 h
    refine ⟨congrArg Prod.fst h1, ?_⟩
    by_contra ne
    exact Set.disjoint_left.1 (ap j j' ne) ⟨i, rfl⟩ ⟨i', (Sum.inr.inj (congrArg Prod.snd h1)).symm⟩
  · have h1 := mark_face FR ((mC _ _ _ (mk j)).shear n) w e1 (fun y b => TF.p0 y (.inl b)) e3 e4 g (Ψ (Θ (cl r)))
    have h2 : Ψ.symm (g⁻¹ • Ψ (Θ (cl r))) = g⁻¹ • Θ (cl r) := by rw [← Ψg, Ψ.symm_apply_apply]
    rw [h2] at h1
    exact PT4.G.FaceAs.move h1 (proj_trans (proj_symm (P0 _)) ((hΘ r _).1 rfl))

end PT4.Gf
