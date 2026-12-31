/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.CutDepth
public import Library.TwoPolygonsJoint.Glue
public import Library.TwoPolygonsJoint.GoodTables
public import Library.FacetFamilyDim.State
public import Library.FacetFamilyDim.Hosts
public import Library.FacetLists.Two
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
From a family of cones with simple corners to a family of polytopes.
As: good rational tables T_l for all corners, the regular depths e(y), c(y), the hosts at the corners from the good stars in the frame of the corner, then `glue_fullJ`; the state is read from the coordinates by `state_P`. A set rho of vertices in B is a face of Q_y when it is the set of all vertices in B on the forms n that contain rho and for each corner one of these forms does not contain the corner: take the sum of these forms; it is > 0 at each host vertex, because near a corner only its own forms are small.

Notes on the statements. The hypothesis is `GoodTables D`. S is any non-empty basic set. No cited theorem.

=== STATEMENTS
* fam_of_realJ, FamEndJ : From a family of cones with simple corners to a family of polytopes.
-/

/-! # Two polygons joint: host

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jc

export PT4.Pa (iv)

end PT4.Jc

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4.Fdm (TabR tab_open FServedR EcR EcR_dot state_P homeo_end FServedR.gl)

open PT4Fin PT4.Sm2

open PT4.Du (Eqv Cht)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot)

open PT4.Pa (iv iv_mul mul_iv)

open PT4.Fa (qr Reg.one Reg.zero Reg.dot Reg.inv Reg.iv RQ rq_rat reg_rq su_dot su_iv)

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {J : G → Type} [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {H : Basic E0 H0 → N → EV (D + 2)} {s : Basic E0 H0 → EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}

/-- the end form -/
def FamEndJ (C : CombJ D G N L B J) (H : Basic E0 H0 → N → EV (D + 2)) (f : Basic E0 H0 → B → EV (D + 2)) (M : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E0 H0 → V → Fin (D + 1) → ℝ) (e : B → V), Function.Injective e ∧ M < Fintype.card V ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsProjIso (Q y) w σ → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : B → ℝ), (∀ b, 0 < c b ∧ T (hom w (σ (e b))) = c b • f y b) ∧ ∀ n v, 0 ≤ H y n ⬝ᵥ T (hom w (σ v))) ∧
    (∀ ρ : Set B, (∀ b, (∀ n, (∀ a ∈ ρ, C.Zn n a) → C.Zn n b) → b ∈ ρ) → (∀ v, ∃ n, (∀ a ∈ ρ, C.Zn n a) ∧ ∀ m, C.Hv v m ≠ n) → ∀ y, PU6.IsFace (Q y) (e '' ρ)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, Reg E0 H0 fun y => Q y v k) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E0 H0, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E0 H0), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

theorem fam_of_realJ (hD : 2 ≤ D) (GT : GoodTables D) (hne : (Basic E0 H0).Nonempty) [Nonempty L] (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y))
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun y => s y a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)
    (M : ℕ) (sc : ∀ y y', s y = s y') : FamEndJ C H f M := by
  classical
  have : Nonempty (Basic E0 H0) := hne.to_subtype
  have l0 : L := Classical.arbitrary L
  have : Nonempty G := ⟨C.e0 l0⟩
  obtain ⟨δ, W, oW, ⟨α0, tW⟩, hW⟩ := tab_open σ hD
  have near : ∀ᶠ T : L → (Fin 3 ⊕ σ) → Fin D → ℝ in 𝓝 fun _ => α0, ∀ l, TabR δ (T l) := by
    rw [eventually_all]; intro l
    have h : ∀ᶠ T : L → (Fin 3 ⊕ σ) → Fin D → ℝ in 𝓝 fun _ => α0, T l ∈ W := (continuous_apply l).continuousAt (x := fun _ => α0) (oW.mem_nhds tW)
    exact h.mono fun _ h => hW _ h
  obtain ⟨T, hT, Ta, -, TG⟩ := GT σ G L J C.ax C.q C.ed C.qp C.ei δ (fun _ => α0) near _ near
  choose a ha using C.at0
  choose S0 ε ε0 HG using TG
  have qrg : ∀ m, Reg E0 H0 fun y => y.1 m := fun m => Reg.coord m
  obtain ⟨c, cr, hc⟩ := depth_c Hr sr ur fr ha (hT l0).d0 (hT l0).d1 R (q := fun y => y.1) qrg ε0
  obtain ⟨e, er, he⟩ := depth_e Hr sr ur fr R
  have GG := geoJ R (fun y => (hc y).2.1) (fun y => (he y).2.2) hT (fun y y' h => Subtype.ext h)
  have Tr := th_reg Hr ur ha R
  have Qr : ∀ r, Reg E0 H0 fun y => qr y.1 r := by
    rintro (i | m)
    · fin_cases i
      · exact Reg.zero
      · exact Reg.one
      · have := Reg.const (E := E0) (H := H0) 2; exact_mod_cast this
    · exact qrg m
  have sv : ∀ v, FServedR E0 H0 (M + 1) (fun y => capJ C (H y) (s y) (e y) v) fun y i => cutJ C T (H y) (s y) (thE C (H y) (u y) a) (e y) (c y) y.1 (rrJ C v i) := by
    intro v
    have e0 := fun y => (he y).1
    have dt := fun y => (R y).Md_det v (e0 y).ne'
    have Mr := fun i j => Md_reg (C := C) Hr sr er e0 v i j
    let ϑ : Basic E0 H0 → L → EV (D + 2) := fun y l => thE C (H y) (u y) a l ᵥ* iv (Md C (H y) (s y) v (e y))
    have hϑ : ∀ j l y, ϑ j l ⬝ᵥ (Md C (H j) (s j) v (e j) *ᵥ y) = thE C (H j) (u j) a l ⬝ᵥ y := fun j l y => by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j), Matrix.one_mulVec]
    have ϑr : ∀ l i, Reg E0 H0 fun y => ϑ y l i := fun l i => Reg.dot (Tr l) fun j => Reg.iv Mr dt j i
    let p' : Basic E0 H0 → Fin (D + 1) ⊕ J v × (Fin 3 ⊕ σ) → EV (D + 2) := fun j => fun
      | .inl m => LSJ (C.q v) (fun a => T (C.ed v a)) (.inl m)
      | .inr (a, r) => LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a, r)) - (c j * qr j.1 r) • ϑ j (C.ed v a)
    have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := HG v σ E0 H0 hne (M + 1) (fun _ => (hz D)) p' (fun a => reg_rq (by
        refine Fin.lastCases ?_ (fun m => ?_) a
        · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
        · rw [hz_c]; exact one_mem _)) (by
      rintro (m | ⟨a, r⟩) i
      · exact reg_rq (sg _ _)
      · refine Reg.sub (reg_rq ?_) ((cr.mul (Qr r)).mul (ϑr _ _))
        simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact ε0 v) (by
      rintro j (m | ⟨a', r⟩) i
      · show |_ - _| < _; rw [sub_self, abs_zero]; exact ε0 v
      · show |(LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i - (c j * qr j.1 r) * ϑ j (C.ed v a') i) - LSJ (C.q v) (fun a => T (C.ed v a)) (.inr (a', r)) i| < _
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos (hc j).1]
        have b1 := (bddE (R j) v (thE C (H j) (u j) a (C.ed v a')) (e0 j) (he j).2.1 i).le
        have b2 := (hc j).2.2 v (C.ed v a') r
        have aq : |qr j.1 r| ≤ 1 + qr j.1 r * qr j.1 r := by rcases abs_cases (qr j.1 r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (qr j.1 r - 1), sq_nonneg (qr j.1 r + 1)]
        calc _ ≤ c j * (1 + qr j.1 r * qr j.1 r) * Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) :=
              mul_le_mul (mul_le_mul_of_nonneg_left aq (hc j).1.le) b1 (abs_nonneg _) (mul_nonneg (hc j).1.le ((abs_nonneg _).trans aq))
          _ = c j * (Kb C (H j) (s j) v (thE C (H j) (u j) a (C.ed v a')) * (1 + qr j.1 r * qr j.1 r)) := by ring
          _ < ε v := b2)
    refine this.gl (M := fun y => Md C (H y) (s y) v (e y)) dt Mr e (fun y _ => e y) e0 (fun y _ => e0 y) (fun j y => ?_) ?_
    · rw [hz_dot, capJ_dot, Md_4]
      simp only [Md_c]
      rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
    · rintro j (m | ⟨a', r⟩) y
      · show H j (C.Hv v m) ⬝ᵥ y = e j * (LSJ _ _ (.inl m) ⬝ᵥ _)
        rw [LSJ_inl, Md_c, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]
      · show EcR (T (C.ed v a')) (e j) (c j) j.1 (fun i => H j (C.tri (C.ed v a') i)) (s j) (thE C (H j) (u j) a (C.ed v a')) r ⬝ᵥ y = e j * ((LSJ _ _ (.inr (a', r)) - (c j * qr j.1 r) • ϑ j (C.ed v a')) ⬝ᵥ _)
        rw [sub_dotProduct, smul_dotProduct, hϑ, LSJ_inr, Md_4, EcR_dot, smul_eq_mul]
        simp only [Md_c, C.qt]
        have : ∑ i, T (C.ed v a') r i * (H j (C.tri (C.ed v a') i) ⬝ᵥ y) = e j * ∑ i, T (C.ed v a') r i * ((e j)⁻¹ * (H j (C.tri (C.ed v a') i) ⬝ᵥ y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have := (e0 j).ne'
          field_simp
        rw [this]; ring
  choose U Sf iU iS x sf Z hN h1 h2 h3 h4 h5 h6 using sv
  have HH : HstJ (fun j => cutJ C T (H j) (s j) (thE C (H j) (u j) a) (e j) (c j) j.1) (fun j => capJ C (H j) (s j) (e j)) (rrJ C) x sf Z :=
    ⟨h1, h2, h3, h4⟩
  let y0 : Basic E0 H0 := Classical.arbitrary _
  obtain ⟨Q, i0, T1', hc0, hc1, hc2, hc3, hc4, hc5, hc6, hQ, br⟩ := glue_fullJ HH GG (ov := fun y L => ∀ i, y.1 i ∈ L) h6 (l := s y0) (fun j y yn hy => by rw [sc y0 j]; exact (R j).s_pos (fun n => hy (.inl n)) yn)
    (fun j L h a => by rw [sc y0 j]; exact (sr a).mem L j h) (fun j L h b a => (fr b a).mem L j h) (fun j L h v u => by obtain ⟨κ, k0, hk⟩ := h5 v u; exact ⟨κ j, k0 j, fun a => (hk a).mem L j h⟩) (N := M)
    ⟨Classical.arbitrary G, by have := hN (Classical.arbitrary G); omega⟩
  -- the vertices are regular
  have s0r : ∀ a, Reg E0 H0 fun _ => s y0 a := fun a => by have := sr a; simp only [fun y => sc y y0] at this; exact this
  have lp : ∀ j V, 0 < s y0 ⬝ᵥ XV f x j V := fun j V => by
    have p := glue_polJ HH GG
    obtain ⟨m, hm⟩ := (p j).pos
    rw [sc y0 j]
    refine (R j).s_pos (fun n => (p j).nn (.inl (.inl n)) V) ?_
    intro e; have := hm V; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have Qrg : ∀ V k, Reg E0 H0 fun y => Q y V k := fun V k => by
    obtain ⟨κ, k0, hk⟩ : ∃ κ : Basic E0 H0 → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E0 H0 fun y => κ y * XV f x y V a := by
      rcases V with b | ⟨v, u⟩
      · exact ⟨fun _ => 1, fun _ => one_pos, fun a => by simp only [one_mul]; exact fr b a⟩
      · exact h5 v u
    have e : ∀ y, Q y V k = (s y0 ⬝ᵥ fun a => κ y * XV f x y V a)⁻¹ * (κ y * XV f x y V (i0.succAbove k)) := fun y => by
      have h1 : (fun a => κ y * XV f x y V a) = κ y • XV f x y V := rfl
      have := (k0 y).ne'
      have := (lp y V).ne'
      rw [hQ, h1, dotProduct_smul, smul_eq_mul]; field_simp
    simp only [e]
    refine (Reg.inv (Reg.dot s0r hk) fun y => ?_).mul (hk _)
    have h1 : (fun a => κ y * XV f x y V a) = κ y • XV f x y V := rfl
    rw [h1, dotProduct_smul, smul_eq_mul]; exact (mul_pos (k0 y) (lp y V)).ne'
  let T2 : (ℝ × (Fin (D + 1) → ℝ)) ≃ₗ[ℝ] EV (D + 2) := Fin.consLinearEquiv ℝ (fun _ : Fin (D + 2) => ℝ)
  have T2v : ∀ (w : Fin (D + 1) → ℝ) a, T2 (1, w) a = (Fin.cons 1 w : Fin (D + 2) → ℝ) a := fun w a => rfl
  -- the state is in each class of functions with the coordinates of the realization
  have core : ∀ (X : Type) (Pr : (X → ℝ) → Prop), PT4.Topo.Alg Pr → ∀ (W : X → B ⊕ (Σ v, U v) → Fin (D + 1) → ℝ) (st : X → Basic E0 H0), (∀ i a, Pr fun z => W z i a) → (∀ z, PU6.IsProjIso (Q (st z)) (W z) (Equiv.refl _)) → ∀ m, Pr fun z => (st z).1 m := by
    intro X Pr hP W st Wc hW
    have hW' : ∀ z, Eqv (XV f x (st z)) fun V => T1' (hom (W z) V) := fun z => (br (st z) _ (W z) (Equiv.refl _)).1 (hW z)
    choose g k hk using hW'
    refine state_P (K := Basic E0 H0) hP (P := glue_polJ HH GG) (tab := fun j j' F i => (HF_tab HH GG j F i).trans (HF_tab HH GG j' F i).symm) (W := fun z V => T2 (hom (W z) V)) (fun V a => ?_)
      (g := fun z => (g z).trans (T1'.symm.trans T2)) (k := k) (fun z V => ⟨(hk z V).1, ?_⟩)
      (fun i => .inl (.inl (C.tri l0 i))) (fun r => .inl (.inr (l0, r))) (α := T l0) (e := e) (c := c) (S := s) (t := fun y => thE C (H y) (u y) a l0) (fun y => (he y).1) (fun y => (hc y).1) (fun y r => rfl) (fun y => (hc y).2.1.tk l0)
    · show Pr fun z => (Fin.cons 1 (W z V) : Fin (D + 2) → ℝ) a
      refine Fin.cases ?_ (fun b => ?_) a
      · exact hP.one
      · exact Wc V b
    · show T2 (hom (W z) V) = k z V • T2 (T1'.symm (g z (XV f x (st z) V)))
      rw [← map_smul, ← map_smul, ← (hk z V).2, LinearEquiv.symm_apply_apply]
  refine ⟨B ⊕ (Σ v, U v), inferInstance, Q, .inl, Sum.inl_injective, hc0, hc1, hc2, hc3, hc4, fun y κ w σ' hw => ?_, fun ρ hρ hρ' y => ?_, hc6, Qrg, fun y0 => ?_⟩
  · obtain ⟨g, k, hk⟩ := (br y κ w σ').1 hw
    have e1 : ∀ V, (T1'.trans g.symm) (hom w (σ' V)) = k V • XV f x y V := fun V => by
      have : T1' (hom w (σ' V)) = k V • g (XV f x y V) := (hk V).2
      rw [LinearEquiv.trans_apply, this, map_smul, LinearEquiv.symm_apply_apply]
    refine ⟨T1'.trans g.symm, fun b => k (.inl b), fun b => ⟨(hk _).1, e1 _⟩, fun n v => ?_⟩
    rw [e1 v, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (hk v).1.le ((glue_polJ HH GG y).nn (.inl (.inl n)) v)
  · let g : EV (D + 2) := ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n else 0
    have gv : ∀ z, g ⬝ᵥ z = ∑ n, if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ z else 0 := fun z => by
      simp only [g, sum_dotProduct]
      exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    have nn : ∀ V n, 0 ≤ H y n ⬝ᵥ XV f x y V := fun V n => (glue_polJ HH GG y).nn (.inl (.inl n)) V
    have nn' : ∀ V, ∀ n ∈ Finset.univ, 0 ≤ (if ∀ a ∈ ρ, C.Zn n a then H y n ⬝ᵥ XV f x y V else 0) := fun V n _ => by split_ifs; exacts [nn V n, le_rfl]
    have := hc5 y g fun V => by rw [gv]; exact Finset.sum_nonneg (nn' V)
    suffices e : (Sum.inl '' ρ : Set (B ⊕ (Σ v, U v))) = {V | g ⬝ᵥ XV f x y V = 0} by rw [e]; exact this
    ext V
    show V ∈ Sum.inl '' ρ ↔ g ⬝ᵥ XV f x y V = 0
    rw [gv, Finset.sum_eq_zero_iff_of_nonneg (nn' V)]
    rcases V with b | ⟨v, u'⟩
    · constructor
      · rintro ⟨b', hb', e⟩ n -
        obtain rfl := Sum.inl.inj e
        split_ifs with q
        · exact ((R y).fn n b').2.2 (q b' hb')
        · rfl
      · intro h
        refine ⟨b, hρ b fun n hn => ?_, rfl⟩
        have := h n (Finset.mem_univ n)
        rw [ite_eq_left hn] at this
        exact ((R y).fn n b).2.1 this
    · refine iff_of_false (by rintro ⟨b', -, e⟩; exact Sum.inl_ne_inr e) fun h => ?_
      obtain ⟨n, hn, hv⟩ := hρ' v
      have := h n (Finset.mem_univ n)
      rw [ite_eq_left hn] at this
      exact ((x_far HH GG v y u').1 (.inl n) (by rintro (m | ⟨a', r⟩) q; exacts [hv m (Sum.inl.inj q), Sum.inr_ne_inl q])).ne' this
  obtain ⟨Θ, hΘ⟩ := homeo_end hc1 hc2 hc3 hc4 (fun V a => PT4.Fp.Reg.cont (Qrg V a)) (fun X _ W st Wc hW => continuous_induced_rng.2 (continuous_pi fun m => core X (fun f => Continuous f) (PT4.Topo.alg_cont X) W st Wc hW m)) y0
  refine ⟨Θ, ⟨fun n => ?_, fun y => ⟨Q y, hc1 y, hc2 y0 y⟩, fun y => ?_, fun V a => Qrg V a⟩, hΘ⟩
  · exact core (PT4.G.Real (Q y0)) _ (PT4.Topo.alg_reg (PT4.G.coord (v := Q y0))) (fun w => w.1) (fun w => Θ (PT4.G.cl w)) (fun V a => ⟨MvPolynomial.X (V, a), 1, fun w => by simp [PT4.G.coord]⟩) (fun w => (hΘ w _).1 rfl) n
  · exact (Θ.toEquiv.eq_symm_apply).2 ((hΘ ⟨Q y, hc1 y, hc2 y0 y⟩ y).2 ((hc3 y y).2 rfl))

end PT4.Jc
