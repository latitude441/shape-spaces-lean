/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Core
public import Library.GroupWithMarkedFaces.AssemblyFormEveryClass
public import Library.NamelessSpaces.GroupBase
public import NamelessShapes.Fields.States
public import NamelessShapes.Fields.InvariantPolytope
public import NamelessShapes.Fields.HyperplaneElements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
core_fields. The proof is that of `core` (Library/GroupWithMarkedFaces/Core.lean) with four changes. The group acts by the given matrices, so no change of the basis occurs.
(1) `inv_polyK` gives a polytope around 0 with vertices in Q(kappa)^d that the matrices of G permute. `base_exK` gives a coloured simple polytope over it whose coordinates are in Q(kappa). An element that keeps a complete flag is 1 (`free_lin`), and an element that turns an edge fixes a hyperplane (`hyper_lin`), so by hypothesis it fixes no point of S.
(2) The action is by regular maps and kappa is regular on S. So S itself is the state set (`state_exR`), and the numbers of (1) are regular constants. The families F_j stay regular.
(3) `list_top`, `good_corner`, `frm_ex`, `shear_ex` and `base_top` give the open family with the group, and `asmT_class` gives the polytopes w(y). The vertices of w(y) are regular in y. `homeo_end` gives the homeomorphism from the space of the classes to S.
(4) Theta is regular: `state_regular` says that the point of S is a regular function of the coordinates of the realization.
The clauses on the automorphisms and on the marked faces are proved as in `core`.

=== STATEMENTS
* core_fields : Let D >= 2 and let the host theorem hold for the vectors of dimension D + 2. Let a finite group G act on R^(D+1) by linear maps, faithfully, with the entries of the matrices in Q(kappa), and by regular maps on a non-empty basic set S on which the constant kappa is regular, such that no element of G that fixes a hyperplane fixes a point of S. Let F_j be finitely many regular families over S of realizations of D-polytopes. Then for each N there are a (D+1)-polytope v with more than N vertices, an isomorphism s from G to its group of automorphisms, a homeomorphism Theta from the space of the classes with names to S, realizations W(y) of v and lists e(g,j) of names such that: Theta(s(g)c) = g Theta(c); W(y) is in the class of y; the linear map g takes the vertex a of W(y) to the vertex s(g)a of W(gy); the coordinates of W(y) are regular on S; the coordinates of Theta(class of w) are regular in the coordinates of w; the lists satisfy e(hg,j) = s(h)e(g,j) and have no common names for different (g,j); and in each realization w the list e(g,j) is a marked face with the shape F_j at the image of Theta(class of w) under the inverse of g.
-/

/-! # Fields of realization with a group: the core -/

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

open NamelessShapes.Fields (FixesHyperplane)

set_option maxHeartbeats 2000000 in
/-- THE CORE WITH FIELDS. G acts on R^(D+1) by matrices with entries in Q(κ) and on the basic set S by regular maps, κ is regular on S, and no element of G that fixes a hyperplane fixes a point of S. Then all clauses of `core` hold for these matrices, and Θ is regular in both directions: the vertices of W(y) are regular functions of y, and the point Θ(class of w) is a regular function of the coordinates of w. Hand proof: that of `core` with `inv_polyK`, `base_exK`, `state_exR`, `asmT_class` and `state_regular`; the details are at the top of the file. -/
theorem core_fields {D : ℕ} (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) {G : Type} [Group G] [Finite G] (A : G →* ((Fin (D + 1) → ℝ) ≃ₗ[ℝ] (Fin (D + 1) → ℝ))) (Ai : Function.Injective A)
    {κ : ℝ} (Aa : ∀ g k a, A g (Pi.single k 1) a ∈ IntermediateField.adjoin ℚ {κ})
    {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : PT4.G.Basic S) (Sne : S.Nonempty) (hG : ∀ (g : G) k, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 k)
    (hκ : PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => κ) (nfix : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y)
    {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {gg : ∀ j, I j → Fin D → ℝ} (F : ∀ j, S → Real (gg j)) (hF : ∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) (N0 : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (D + 1) → ℝ) (s : G ≃* PT4.Grp.combAut v) (Θ : Cls v ≃ₜ S) (W : S → Real v) (e : G → ∀ j, I j → V), N0 < Fintype.card V ∧ IsPolytope v ∧
      (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧
      ((∀ y, Θ (cl (W y)) = y) ∧ (∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧ (∀ a k, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (W y).1 a k) ∧ ∀ n, PT4.G.Reg (PT4.G.coord (v := v)) fun r => (Θ (cl r)).1 n) ∧
      (∀ h g j i, e (h * g) j i = (s h : Equiv.Perm V) (e g j i)) ∧ (∀ g g' j j' i i', e g j i = e g' j' i' → g = g' ∧ j = j') ∧ ∀ (w : Real v) g j, FaceAs (F j (g⁻¹ • Θ (cl w))).1 w.1 (e g j) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨V0, fV0, v0, pm0, hv0, va0, hA0, big, neg⟩ := NamelessShapes.Fields.inv_polyK A (IntermediateField.adjoin ℚ {κ}) Aa (by omega) (Fintype.card G)
  have Q0 : In0 v0 := in0_neg hv0 neg
  obtain ⟨act, Q', _, _, φ, X, H, u, R, cc, hH, Ha, a2, a4⟩ := PL.N1.base_exK (IntermediateField.adjoin ℚ {κ}) (by omega) hv0 va0
    A Aa pm0 hA0 (fun g f h => Ai ((NamelessShapes.Fields.free_lin Q0 (flg_flag hv0 (fun _ h => h) f) (hA0 g) fun i => h _).trans (map_one A).symm)) (big.trans_le (flag_many hv0))
  have : Fintype (Fcs (hom v0) (D + 1)) := Fintype.ofFinite _
  obtain ⟨st, _, E0, H0, actS, Ψ, Ψg, ar, cr, ⟨ι, hι⟩, Ψr⟩ := NamelessShapes.Fields.state_exR hS hG hκ
  have TK : ∀ g i a, TA A g (Pi.single i 1) a ∈ IntermediateField.adjoin ℚ {κ} := fun g i a => by
    have sg : ∀ i j : Fin (D + 2), (Pi.single i 1 : EV (D + 2)) j ∈ IntermediateField.adjoin ℚ {κ} := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    show (Fin.cons ((Pi.single i 1 : EV (D + 2)) 0) (A g (Fin.tail (Pi.single i 1 : EV (D + 2)))) : EV (D + 2)) a ∈ _
    refine Fin.cases ?_ (fun k => ?_) a
    · rw [Fin.cons_zero]; exact sg _ _
    · rw [Fin.cons_succ, show Fin.tail (Pi.single i 1 : EV (D + 2)) = ∑ j, Fin.tail (Pi.single i 1 : EV (D + 2)) j • (Pi.single j 1 : Fin (D + 1) → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
      exact sum_mem fun j _ => by rw [map_smul]; exact mul_mem (sg _ _) (Aa g j k)
  have Hr : ∀ n a, Reg E0 H0 fun _ => H n a := fun n a => cr _ (Ha n a)
  have Tr : ∀ g i a, Reg E0 H0 fun _ => TA A g (Pi.single i 1) a := fun g i a => cr _ (TK g i a)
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
    have g1 : A g ≠ 1 := fun e1 => by
      have : g = 1 := Ai (e1.trans (map_one A).symm)
      rw [this] at h; exact X.fne v i (h.symm.trans (Prod.ext (one_mul _) rfl))
    refine nfix g (NamelessShapes.Fields.hyper_lin Q0 (flg_flag hv0 (fun _ h => h) (φ v)) (hA0 g) i (fun j hj => keep j hj) g1) (Ψ.symm y) (Ψ.injective ?_)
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
  obtain ⟨V, fV, w, pm, eV, b1, b2, b3, b4, b5, b6, b7, b8, b9, e1, e2, e3, e4⟩ := asmT_class TF Kne ar Tr (TA_mul A) (TA_0 A) zeB_reg zeB_inj zeB_alg hD (PT4.Jc.Ns.goodTablesN hD DH) N0
  -- the homeomorphism on the state set
  obtain ⟨y0, hy0⟩ := Sne
  let z0 : PT4.Ari.Basic E0 H0 := Ψ ⟨y0, hy0⟩
  obtain ⟨Θ0, hΘ0⟩ : ∃ Θ0 : Cls (w z0) ≃ₜ PT4.Ari.Basic E0 H0, ∀ (r : Real (w z0)) y, Θ0 (cl r) = y ↔ IsProjIso (w y) r.1 (Equiv.refl V) := by
    refine homeo_end b3 b4 (fun y y' => ⟨fun h => (b5 y' (w y') (b4 _ _)).unique h (proj_refl _), by rintro rfl; exact proj_refl _⟩) (fun y κ _ U σ hU => b5 y _ ((comb_re _ _ _).1 hU))
      (fun a k => PT4.Fp.Reg.cont (b6 a k)) (fun Z' _ U f Uc hU => ?_) z0
    exact Continuous.subtype_mk (continuous_pi fun i => b8 Z' _ (PT4.Topo.alg_cont Z') U f Uc hU i) fun z => (f z).2
  let Θ : Cls (w z0) ≃ₜ S := Θ0.trans Ψ.symm
  have ΨΘ : ∀ r : Real (w z0), Ψ (Θ (cl r)) = Θ0 (cl r) := fun r => Ψ.apply_symm_apply _
  have hΘ : ∀ (r : Real (w z0)) y, Θ (cl r) = y ↔ IsProjIso (w (Ψ y)) r.1 (Equiv.refl V) := fun r y => by
    rw [← hΘ0, ← ΨΘ]; exact Ψ.injective.eq_iff.symm
  -- g as a linear map
  have gW : ∀ g y a, A g (w (Ψ y) a) = w (Ψ (g • y)) (pm g a) := fun g y a => by
    have h1 := b7 g (Ψ y) a
    rw [TA_cons, ← Ψg] at h1
    exact (Fin.cons_injective2 h1).2
  have au : ∀ g, IsCombIso (w z0) (w z0) (pm g) := fun g => by
    have h1 : IsProjIso (w z0) (w (Ψ (g • ⟨y0, hy0⟩))) (pm g) :=
      ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (A g), fun _ => 1, fun a => ⟨one_pos, by rw [one_smul, ← gW]; rfl⟩⟩
    exact comb_trans (proj_comb' h1) (b4 _ _)
  let s : G ≃* PT4.Grp.combAut (w z0) := MulEquiv.ofBijective (pm.codRestrict (PT4.Grp.combAut (w z0)) au)
    ⟨fun g g' h => b2 (congrArg Subtype.val h), fun β => by obtain ⟨g, hg⟩ := b9 z0 β.1 β.2; exact ⟨g, Subtype.ext hg.symm⟩⟩
  refine ⟨V, fV, w z0, s, Θ, fun y => ⟨w (Ψ y), b3 _, b4 _ _⟩, fun g j i => eV (g, .inr (em j i)), b1, b3 _, fun g r r' h => ?_,
    ⟨fun y => (hΘ _ _).2 (proj_refl _), gW, fun a k => NamelessShapes.Fields.regular_back Ψr (b6 a k), fun n => ?_⟩, fun h g j i => e2 h (g, .inr (em j i)), fun g g' j j' i i' h => ?_, fun r g j => ?_⟩
  · replace h : ∀ a, r'.1 (pm g a) = r.1 a := h
    refine (hΘ _ _).2 ?_
    obtain ⟨h1, k, hk⟩ := (hΘ r _).1 rfl
    refine ⟨((LinearEquiv.refl ℝ ℝ).prodCongr (A g)).symm.trans h1, fun b => k ((pm g).symm b), fun b => ⟨(hk _).1, ?_⟩⟩
    obtain ⟨a, rfl⟩ := (pm g).surjective b
    have e : ((LinearEquiv.refl ℝ ℝ).prodCongr (A g)).symm (1, w (Ψ (g • Θ (cl r))) (pm g a)) = (1, w (Ψ (Θ (cl r))) a) := by
      rw [LinearEquiv.symm_apply_eq, ← gW]; rfl
    show h1 (((LinearEquiv.refl ℝ ℝ).prodCongr (A g)).symm (1, w (Ψ (g • Θ (cl r))) (pm g a))) = k ((pm g).symm (pm g a)) • ((1, r'.1 (pm g a)) : ℝ × (Fin (D + 1) → ℝ))
    rw [e, Equiv.symm_apply_apply, h a]; exact (hk a).2
  · have h1 := state_regular b8 z0 (fun r => Θ0 (cl r)) (fun r => (hΘ0 r _).1 rfl) (ι n)
    have h2 : (fun r : Real (w z0) => (Θ (cl r)).1 n) = fun r => (Θ0 (cl r)).1 (ι n) := funext fun r => hι _ _
    rw [h2]; exact h1
  · have h1 := e1 h
    refine ⟨congrArg Prod.fst h1, ?_⟩
    by_contra ne
    exact Set.disjoint_left.1 (ap j j' ne) ⟨i, rfl⟩ ⟨i', (Sum.inr.inj (congrArg Prod.snd h1)).symm⟩
  · have h1 := mark_face FR ((mC _ _ _ (mk j)).shear n) w e1 (fun y b => TF.p0 y (.inl b)) e3 e4 g (Ψ (Θ (cl r)))
    have h2 : Ψ.symm (g⁻¹ • Ψ (Θ (cl r))) = g⁻¹ • Θ (cl r) := by rw [← Ψg, Ψ.symm_apply_apply]
    rw [h2] at h1
    exact PT4.G.FaceAs.move h1 ((hΘ r _).1 rfl)

end PT4.Gf
