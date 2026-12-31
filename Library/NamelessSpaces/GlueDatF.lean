/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatE

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: glue dat f

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol fct)

open PT4.Jc (HstJ GeoJ Tb)

open PT4.Fp (Reg)

open PT4.Syd (sh)

open PL.N2.St (xK)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- `h_{gu}[gy](gz) = h_u[y](z)` -/
theorem hv_smul (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) (ω : ℕ) (g : G) (u : V) (y : Basic E0 H0) (z : Eh (m + 1)) :
    hv D ω (g • u) (g • y) (ac (ρ g).1 z) = hv D ω u y z := by
  unfold hv
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, ep_smul hn]
  have z1 : (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)) (ac (ρ g).1 z) = (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)) z := rfl
  rw [z1]; congr 1
  have inv : ∀ (a b : G), a * b = 1 → ∀ Z : Set V, (a • ·) '' ((b • ·) '' Z) = Z := fun a b h Z => by rw [Set.image_image]; simp only [← mul_smul, h, one_smul, Set.image_id']
  have fc : ∀ Z : Set V, Fc X ((g • ·) '' Z) ↔ Fc X Z := fun Z => ⟨fun h => by have := fc_smul C g⁻¹ h; rwa [inv _ _ (inv_mul_cancel g)] at this, fc_smul C g⟩
  refine (Finset.sum_bij' (fun Z _ => (g • ·) '' Z) (fun Z _ => (g⁻¹ • ·) '' Z) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun Z _ => inv _ _ (inv_mul_cancel g) Z) (fun Z _ => inv _ _ (mul_inv_cancel g) Z) fun Z _ => ?_).symm
  by_cases q : Fc X Z ∧ u ∈ Z
  · rw [ite_eq_left q, ite_eq_left ⟨(fc Z).2 q.1, u, q.2, rfl⟩]; exact (HF_smul C g y Z z).symm
  · rw [ite_eq_right q, ite_eq_right fun k => q ⟨(fc Z).1 k.1, (MulAction.injective g).mem_set_image.1 k.2⟩]; rfl

theorem glue_pol (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (T : Dat ρ X V0) {N : ℕ} (H : HostSys ρ T.D 40 N) (y : Basic E0 H0) :
    (∀ i, 0 < (vec H y i).1) ∧ ∃ h : T.P ⊕ (Σ v : G × H.O, (H.host v.2).K) → EV (m + 2), ∀ _ : Fintype (Nm H), Pol (fun i => chM (m + 1) (vec H y i)) h ∧
      (∀ p i, h (.inl p) ⬝ᵥ chM (m + 1) (vec H y i) = 0 ↔ i ∈ FM H (T.ν p) y) ∧ ∀ v k i, h (.inr ⟨v, k⟩) ⬝ᵥ chM (m + 1) (vec H y i) = 0 ↔ i ∈ FQ H v.1 v.2 k := by
  let GO := G × H.O
  let pt : GO → V := fun v => v.1 • H.base v.2
  have pV : ∀ v, pt v ∈ V0 := fun v => C.inv0 _ _ (H.base_mem _)
  have pti : Function.Injective pt := by
    rintro ⟨g, o⟩ ⟨g', o'⟩ h
    have h : g • H.base o = g' • H.base o' := h
    have e : (g'⁻¹ * g) • H.base o = H.base o' := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl := H.orb_uniq _ _ _ e
    have := C.G1 _ (H.base_mem o) _ e
    exact Prod.ext (inv_mul_eq_one.1 this).symm rfl
  have pts : ∀ u ∈ V0, ∃ v, pt v = u := fun u hu => by obtain ⟨g, o, h⟩ := H.orb u hu; exact ⟨(g, o), h⟩
  choose wv hw using fun v => (T.φr _).1 (pV v)
  have wi : Function.Injective wv := fun v v' h => pti (by rw [← hw, ← hw, h])
  have ws : Function.Surjective wv := fun p => by
    obtain ⟨v, hv⟩ := pts (T.φ p) ((T.φr _).2 ⟨p, rfl⟩)
    exact ⟨v, T.φi ((hw v).trans hv)⟩
  have INw : ∀ v p', p' ∈ IN T.D (pt v) ↔ ∃ i, T.ν (T.r (wv v) i) = p' := fun v p' => by rw [← hw]; exact T.hI _ _
  have cc : ∀ g (z : Eh (m + 1)), ac (ρ g⁻¹).1 (ac (ρ g).1 z) = z := fun g z => by rw [ac_mul, inv_mul_cancel, ac_one]
  have cc' : ∀ g (z : Eh (m + 1)), ac (ρ g).1 (ac (ρ g⁻¹).1 z) = z := fun g z => by rw [ac_mul, mul_inv_cancel, ac_one]
  have fmi : ∀ y p q, (∀ z, fm ρ T.D (T.ν p) y z = fm ρ T.D (T.ν q) y z) → p = q := fun y p q h => by
    have e : T.A y p = T.A y q := dot_inj fun z => by rw [← T.hA, ← T.hA, h]
    exact Sum.inl.inj ((T.polK y).jf (.inl q) (.inl p) 1 (by rw [one_smul]; exact e))
  -- the forms at a corner are forms of the host
  have jex : ∀ v : GO, ∃ j : T.I (wv v) ≃ IN T.D (H.base v.2), ∀ i z, T.A y (T.r (wv v) i) ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = fm ρ T.D (j i).1 (v.1⁻¹ • y) z := by
    rintro ⟨g, o⟩
    choose j hj using fun i => fm_base C hn H g o (T.ν (T.r (wv (g, o)) i)) ((INw (g, o) _).2 ⟨i, rfl⟩)
    refine ⟨Equiv.ofBijective j ⟨fun i i' h => ?_, fun p => ?_⟩, fun i z => by rw [← T.hA]; exact hj i y z⟩
    · refine T.ri _ (fmi y _ _ fun z => ?_)
      have a1 := hj i y (ac (ρ g⁻¹).1 z); have a2 := hj i' y (ac (ρ g⁻¹).1 z)
      rw [cc'] at a1 a2; rw [a1, a2, h]
    · obtain ⟨p', h1, h2⟩ := fm_smul C hn g⁻¹ (g • H.base o) p.1 (by rw [inv_smul_smul]; exact p.2)
      obtain ⟨i, rfl⟩ := (INw (g, o) p').1 h1
      refine ⟨i, Subtype.ext ?_⟩
      obtain ⟨⟨g1, q1⟩, hb⟩ := (T.φr _).1 (H.base_mem o)
      have nm : ∀ p0 : IN T.D (H.base o), ∃ i, T.ν (T.r (g1, q1) i) = p0.1 := fun p0 => (T.hI (g1, q1) p0.1).1 (by rw [hb]; exact p0.2)
      obtain ⟨i1, e1⟩ := nm (j i)
      obtain ⟨i2, e2⟩ := nm p
      show (j i).1 = p.1
      rw [← e1, ← e2]
      refine congrArg T.ν (fmi (g⁻¹ • y) _ _ fun z => ?_)
      have b1 := hj i y z
      have b2 := h2 y (ac (ρ g).1 z)
      rw [cc] at b2
      rw [e1, e2, b2, b1]
  choose j hj using jex
  have hBv : ∀ (v : GO) z, T.B y (wv v) ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = hv T.D 40 (H.base v.2) (v.1⁻¹ • y) z := fun v z => by
    rw [← T.hB, hw, ← hv_smul C hn T.D 40 v.1 (H.base v.2) (v.1⁻¹ • y) z, smul_inv_smul]
  -- the hosts at all corners
  let A' : Unit → T.P → EV (m + 2) := fun _ p => T.A y p
  let B' : Unit → GO → EV (m + 2) := fun _ v => T.B y (wv v)
  let f' : Unit → Au V0 → EV (m + 2) := fun _ b => hm (X y) b.1
  let r' : ∀ v : GO, T.I (wv v) → T.P := fun v i => T.r (wv v) i
  let x' : ∀ v : GO, Unit → (H.host v.2).U → EV (m + 2) := fun v _ u => chM (m + 1) (ac (ρ v.1).1 ((H.host v.2).R (v.1⁻¹ • y) u))
  let s' : ∀ v : GO, Unit → (H.host v.2).K → EV (m + 2) := fun v _ k => ve ((H.host v.2).q (v.1⁻¹ • y) k ∘ₗ ac (ρ v.1⁻¹).1)
  have hs : ∀ (v : GO) k z, s' v () k ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = (H.host v.2).q (v.1⁻¹ • y) k z := fun v k z => by
    show ve _ ⬝ᵥ _ = _
    rw [ve_dot, LinearMap.comp_apply, cc]
  let Z' : ∀ v : GO, Option (T.I (wv v)) ⊕ (H.host v.2).K → (H.host v.2).U → Prop := fun v g u => fct (B' () v) (fun i => A' () (r' v i)) (s' v ()) g ⬝ᵥ x' v () u = 0
  let e : ∀ v : GO, Option (T.I (wv v)) ⊕ (H.host v.2).K ≃ Option (IN T.D (H.base v.2)) ⊕ (H.host v.2).K := fun v => Equiv.sumCongr (Equiv.optionCongr (j v)) (Equiv.refl _)
  have hsur : ∀ (v : GO) (z : EV (m + 2)), ∃ z', chM (m + 1) (ac (ρ v.1).1 z') = z := fun v z => ⟨ac (ρ v.1⁻¹).1 ((chM (m + 1)).symm z), by rw [cc', LinearEquiv.apply_symm_apply]⟩
  have HH : HstJ A' B' r' x' s' Z' := by
    refine ⟨fun v _ => ?_, fun v _ g u => Iff.rfl, fun v _ z h1 h2 k => ?_, fun v u u' h1 h2 => ?_⟩
    · let _ : Fintype (IN T.D (H.base v.2)) := Fintype.ofEquiv _ (j v)
      refine pol_of ((H.host v.2).cone (v.1⁻¹ • y)) ((acE ρ v.1).trans (chM (m + 1))) (e v) fun φ z => ?_
      show _ ⬝ᵥ chM (m + 1) (ac (ρ v.1).1 z) = _
      rcases φ with (_ | i) | k
      · show (-(T.B y (wv v))) ⬝ᵥ _ = (-hv T.D 40 (H.base v.2) (v.1⁻¹ • y)) z
        rw [neg_dotProduct, hBv]; rfl
      · exact hj v i z
      · exact hs v k z
    · obtain ⟨z, rfl⟩ := hsur v z
      rw [hs]
      refine (H.host v.2).H2q _ k z (by rw [← hBv]; exact h1) fun p => ?_
      obtain ⟨i, rfl⟩ := (j v).surjective p
      have := h2 i
      rw [show A' () (r' v i) = T.A y (T.r (wv v) i) from rfl, hj] at this; exact this
    · refine (H.host v.2).H2v (v.1⁻¹ • y) u u' ?_ fun p hp => ?_
      · have h1 : (-(T.B y (wv v))) ⬝ᵥ _ = 0 := h1
        rw [neg_dotProduct, neg_eq_zero, hBv] at h1; exact h1
      · obtain ⟨i, rfl⟩ := (j v).surjective p
        have := h2 i (by show T.A y (T.r (wv v) i) ⬝ᵥ _ = 0; rw [hj]; exact hp)
        have this : T.A y (T.r (wv v) i) ⬝ᵥ _ = 0 := this
        rw [hj] at this; exact this
  -- the forms of the facets of X_y
  have aF : ∀ p (F : Fa X), T.ν p = .inl F.1 → T.A y p = ht X y F := fun p F h => dot_inj fun z => by
    rw [← T.hA, h]; exact (ve_dot (HF (X y) F.1) z).symm
  have PX := pol_HF (C.poly y)
  have hF : ∀ F : {Z : Set V // IsFacet (X y) Z}, ∃ p, T.ν p = .inl F.1 ∧ T.A y p = ve (HF (X y) F.1) := fun F => by
    obtain ⟨p, hp⟩ := T.νF ⟨F.1, fac_const C F.2⟩; exact ⟨p, hp, aF p ⟨F.1, fac_const C F.2⟩ hp⟩
  have tX : ∀ (F : Fa X) a, ht X y F ⬝ᵥ hm (X y) a = 0 ↔ a ∈ F.1 := ht_tab C y
  have ptF : ∀ (v : GO) (F : Fa X), pt v ∈ F.1 → ∃ i, T.ν (T.r (wv v) i) = .inl F.1 := fun v F h => (INw v (.inl F.1)).1 ⟨F.2, h⟩
  have xeq : ∀ a b : V, (∀ F : Fa X, a ∈ F.1 → b ∈ F.1) → b = a := fun a b h => by
    obtain ⟨c, hc⟩ := PX.kv a (hm (X y) b) fun F hF' => (tX ⟨F.1, fac_const C F.2⟩ b).2 (h _ ((tX ⟨F.1, fac_const C F.2⟩ a).1 hF'))
    exact PX.iv a b c hc
  let adj : GO → GO → Prop := fun v v' => Eg X V0 (pt v) (pt v')
  obtain ⟨v1, v2, e12, -⟩ := C.G4
  obtain ⟨w1, rfl⟩ := pts _ e12.1
  obtain ⟨w2, rfl⟩ := pts _ e12.2.1
  have GG : GeoJ A' B' f' r' (fun p b => T.A y p ⬝ᵥ hm (X y) b.1 = 0) adj := by
    refine ⟨fun _ => ⟨Pi.single 0 1, fun z z0 hz => ?_⟩, fun _ z h1 h2 => ?_, fun _ v z z0 h1 h2 => ?_, fun _ p b => ⟨(T.polK y).nn (.inl p) (.inl b), Iff.rfl⟩, fun _ v b => lt_of_le_of_ne ((T.polK y).nn (.inr (wv v)) (.inl b)) (T.tB1 y _ b).symm,
      fun b => ?_, fun _ b z hz => ?_, fun b b' h => ?_, fun _ p hp z hz => ?_, fun _ p p' c _ _ h => Sum.inl.inj ((T.polK y).jf (.inl p) (.inl p') c h), fun v v' a _ _ Θ hΘ => ⟨rfl, ?_⟩, fun v v' => ?_, ⟨w1, w2, e12⟩⟩
    · obtain ⟨c, c0, hc⟩ := PX.comp z fun F => by obtain ⟨p, -, hp⟩ := hF F; rw [← hp]; exact hz p
      have e1 : (Pi.single 0 1 : EV (m + 2)) ⬝ᵥ z = ∑ a, c a := by
        rw [hc, dotProduct_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [dotProduct_smul, single_dotProduct, one_mul, smul_eq_mul]; exact mul_one _
      rw [e1]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => c0 a) fun q => z0 ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => c0 a).1 q.symm
      rw [hc]; exact Finset.sum_eq_zero fun a ha => by rw [this a ha, zero_smul]
    · obtain ⟨c, c0, hc⟩ := (T.polK y).comp z fun φ => by
        rcases φ with p | p
        · exact h1 p
        · obtain ⟨v, rfl⟩ := ws p; exact h2 v
      refine ⟨fun b => c (.inl b), fun v => ∑ a, c (.inr ⟨wv v, a⟩) • T.xx y (wv v) a, fun b => c0 _, fun v => ⟨?_, fun i => ?_⟩, ?_⟩
      · show T.B y (wv v) ⬝ᵥ _ = 0
        rw [dotProduct_sum]; exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, T.tB2, smul_zero]
      · show 0 ≤ T.A y (T.r (wv v) i) ⬝ᵥ _
        rw [dotProduct_sum]; exact Finset.sum_nonneg fun a _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 _) ((T.polK y).nn (.inl _) (.inr ⟨_, a⟩))
      · rw [hc, Fintype.sum_sum_type, Fintype.sum_sigma]
        congr 1
        exact (Fintype.sum_bijective wv ⟨wi, ws⟩ _ _ fun v => rfl).symm
    · obtain ⟨-, a, b⟩ := T.hU y (wv v) z z0 h1 h2
      exact ⟨a, fun v' hv => b _ fun k => hv (wi k)⟩
    · by_contra k; push Not at k
      have := xeq (pt w1) b.1 fun F h => by
        obtain ⟨i, hi⟩ := ptF w1 F h
        have := k w1 i
        rw [show T.A y (r' w1 i) = _ from aF _ F hi, tX] at this; exact this
      exact b.2 (this ▸ pV w1)
    · refine (top_car C T.φi T.φr y).P3 y b z fun F h1 ⟨p, h2⟩ => ?_
      obtain ⟨v, rfl⟩ := ws p
      obtain ⟨i, hi⟩ := ptF v F (by rw [← hw]; exact h2)
      have := hz v i (by rw [show T.A y (r' v i) = _ from aF _ F hi, tX]; exact h1)
      rw [show A' () (r' v i) = _ from aF _ F hi] at this; exact this
    · refine Subtype.ext (xeq b.1 b'.1 fun F h1 => ?_)
      obtain ⟨p, hp⟩ := T.νF F
      have := h p (by rw [aF p F hp, tX]; exact h1)
      rwa [aF p F hp, tX] at this
    · obtain ⟨F, hF'⟩ := (T.νc p).resolve_left fun ⟨u, hu⟩ => by
        obtain ⟨v, rfl⟩ := ws u
        obtain ⟨i, hi⟩ := (T.hI _ _).1 hu
        exact hp v i (T.νi hi)
      show ∃ c : ℝ, z = c • T.A y p
      rw [aF p F hF']
      refine PX.kf ⟨F.1, F.2 y⟩ z fun a ha => ?_
      have ha := (tX F a).1 ha
      have aV : a ∉ V0 := fun k => by
        obtain ⟨v, rfl⟩ := pts a k
        obtain ⟨i, hi⟩ := ptF v F ha
        exact hp v i (T.νi (hi.trans hF'.symm))
      exact hz ⟨a, aV⟩ (by rw [aF p F hF', tX]; exact ha)
    · -- one frame at the two ends of an edge
      let Ψ : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1) := ((chM (m + 1)).trans Θ).trans (chM (m + 1)).symm
      have hΨ : ∀ z, chM (m + 1) (Ψ z) = Θ (chM (m + 1) z) := fun z => LinearEquiv.apply_symm_apply _ _
      have both : ∀ p', p' ∈ IN T.D (pt v) → p' ∈ IN T.D (pt v') → Ap (fm ρ T.D p' y ∘ₗ Ψ.toLinearMap) (fm ρ T.D p' y) := fun p' h1 h2 => by
        obtain ⟨i, rfl⟩ := (INw v _).1 h1
        obtain ⟨i', hi'⟩ := (INw v' _).1 h2
        obtain ⟨c, c0, hc⟩ := hΘ i i' (T.νi hi'.symm)
        refine ⟨c, c0, LinearMap.ext fun z => ?_⟩
        show fm ρ T.D _ y (Ψ z) = c * fm ρ T.D _ y z
        rw [T.hA, T.hA, hΨ]; exact hc _
      obtain ⟨k1, k2⟩ := edge_knows C nf hn T.D a y y Ψ (fun Z a b d => both (.inl Z) ⟨a, b⟩ ⟨a, d⟩)
        fun r => both (.inr ⟨_, r⟩) ⟨Sym2.mem_mk_left _ _, _, _, a, rfl⟩ ⟨Sym2.mem_mk_right _ _, _, _, a, rfl⟩
      have fin : (∃ c : ℝ, 0 < c ∧ ∀ z, Ψ z = c • z) → ∃ c : ℝ, 0 < c ∧ ∀ z, Θ z = c • z := fun ⟨c, c0, hc⟩ => ⟨c, c0, fun z => by
        obtain ⟨z, rfl⟩ := (chM (m + 1)).surjective z
        rw [← hΨ, hc, map_smul]⟩
      by_cases q : ∀ g : G, s(g • pt v, g • pt v') = s(pt v, pt v') → g = 1
      · exact fin (k1 q).2
      · push Not at q
        obtain ⟨g, g1, g2⟩ := q
        rcases k2 g g2 g1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact fin h
        · exact absurd h.symm (nf g (C.G3 g g2 _ _ a g1).1 y)
    · have key : ∀ u, Relation.ReflTransGen (Eg X V0) (pt v) u → ∃ v', pt v' = u ∧ Relation.ReflTransGen adj v v' := fun u h => by
        induction h with
        | refl => exact ⟨v, rfl, .refl⟩
        | tail _ h ih =>
          obtain ⟨q, rfl, hq⟩ := ih
          obtain ⟨q', rfl⟩ := pts _ h.2.1
          exact ⟨q', rfl, hq.tail h⟩
      obtain ⟨q, h1, h2⟩ := key _ (C.P2 _ (pV v) _ (pV v'))
      rwa [pti h1] at h2
  have PG := PT4.Jc.glue_polJ HH GG ()
  have tab := PT4.Jc.HF_tab HH GG ()
  let c : Nm H ≃ Au V0 ⊕ (Σ v : GO, (H.host v.2).U) := {
    toFun := fun i => match i with | .inl a => .inl a | .inr q => .inr ⟨(q.1, q.2.1), q.2.2⟩
    invFun := fun i => match i with | .inl a => .inl a | .inr q => .inr (q.1.1, ⟨q.1.2, q.2⟩)
    left_inv := fun i => by rcases i with a | ⟨g, o, a⟩ <;> rfl
    right_inv := fun i => by rcases i with a | ⟨⟨g, o⟩, a⟩ <;> rfl }
  have cx : ∀ i, PT4.Dm.XV f' x' () (c i) = chM (m + 1) (vec H y i) := fun i => by rcases i with a | ⟨g, o, a⟩ <;> rfl
  have xne : ∀ i, vec H y i ≠ 0 := fun i h => by
    obtain ⟨l, hl⟩ := PG.pos
    have := hl (c i)
    rw [cx, h, map_zero, dotProduct_zero] at this; exact lt_irrefl _ this
  refine ⟨fun i => ?_, PT4.Dm.HF A' s' (), fun iN => ⟨?_, fun p i => ?_, fun v k i => ?_⟩⟩
  · rcases i with a | ⟨g, o, a⟩
    · exact one_pos
    · have n0 := xne (.inr (g, ⟨o, a⟩))
      have P1 := HH.pol (g, o) ()
      refine (T.hU y (wv (g, o)) (chM (m + 1) (vec H y (.inr (g, ⟨o, a⟩)))) (fun h => n0 ((LinearEquiv.map_eq_zero_iff _).1 h)) ?_ fun i => P1.nn (.inl (some i)) a).1
      have h : 0 ≤ (-(T.B y (wv (g, o)))) ⬝ᵥ _ := P1.nn (.inl none) a
      rw [neg_dotProduct] at h; exact neg_nonneg.1 h
  · have := PT4.Dma.pol_rn PG c (Equiv.refl _)
    simp only [cx] at this; convert this; rfl
  · rw [← cx, tab]
    rcases i with a | ⟨g, o, a⟩
    · constructor
      · intro h
        obtain ⟨F, hF'⟩ := T.tA y p a h
        have h : T.A y p ⬝ᵥ hm (X y) a.1 = 0 := h
        rw [aF p F hF', tX] at h; exact ⟨F.1, hF', h⟩
      · rintro ⟨Z, h1, h2⟩
        show T.A y p ⬝ᵥ hm (X y) a.1 = 0
        have fZ : Fc X Z := by
          rcases T.νc p with ⟨u, hu⟩ | ⟨F, hF'⟩
          · rw [h1] at hu; exact hu.1
          · rw [h1] at hF'; rw [Sum.inl.inj hF']; exact F.2
        rw [aF p ⟨Z, fZ⟩ h1, tX]; exact h2
    · constructor
      · rintro ⟨i, rfl, h⟩
        exact ⟨(INw (g, o) _).2 ⟨i, rfl⟩, by rw [T.hA]; exact h⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := (INw (g, o) _).1 h1
        obtain rfl := T.νi hi
        rw [T.hA] at h2; exact ⟨i, rfl, h2⟩
  · rw [← cx, tab]
    obtain ⟨g0, o0⟩ := v
    have qk : ∀ a, Z' (g0, o0) (.inr k) a ↔ (H.host o0).inc (.inr k) a := fun a => by
      show s' (g0, o0) () k ⬝ᵥ chM (m + 1) (ac (ρ g0).1 _) = 0 ↔ _
      rw [hs]; exact (H.host o0).table (g0⁻¹ • y) (.inr k) a
    rcases i with a | ⟨g, o, a⟩
    · refine iff_of_false id ?_
      rintro ⟨a', h, -⟩; cases h
    · constructor
      · rintro ⟨u0, h1, h2⟩
        cases h1; exact ⟨_, rfl, (qk _).1 h2⟩
      · rintro ⟨a', h1, h2⟩
        cases h1; exact ⟨_, rfl, (qk _).2 h2⟩

/--
SOURCE. the paper cites it from the companion paper [MF, Step 4.h].
HAND PROOF. Fix `y`. The vectors of the vertices of `X_y` outside `V₀` and of the vertices of the `P_v` are the vertices of the cone over one polytope `K_y`, whose facet forms are the facet forms of `X_y`, the cuts
and the `h_v` (Lemma `lem:star` (a)). At each `v = gv₀` in `V₀` the host at `v₀` for the point `g⁻¹y`, moved by `g`, has the facet forms `-h_v[y]` and `p[y]`, `p ∈ I_v`, since the cuts and the `h_v` go to each other under `g`
(Lemma `lem:cuts`). The hosts lie in the regions `U_v = {h_v ≤ 0, I_v ≥ 0}`, on which all other forms are positive. So the glue theorem `PT4.Jc.glue_polJ` gives a polytope whose vertices are the vertices outside `V₀` and all
vertices of the hosts, and whose facet forms are the facet forms of `X_y`, the cuts and the further forms `q_k` of the hosts. Two hosts at the ends of an edge fit in one way only (Lemma `lem:edge`), which is the condition `frame` of that theorem.
A form `p` vanishes on the vertices of `X_y` outside `V₀` in its facet and on the vertices with `p = 0` of the hosts at the `v` with `p ∈ I_v`, and on no others: this is the table. The first coordinate of each vertex vector is positive,
as `1 > 0` on `U_v`. After division by it the coordinates are regular over ℚ, by (H1), as the action of `G` on `S` is regular and the entries of the matrices are regular.
FIDELITY. `C`, `nf`, `hn`: as in Lemma `lem:every`.
`ga`: each element of `G` acts on `S` by functions regular over ℚ; `ρr`: the entries of the matrices of `G` are regular over ℚ as functions on `S` (constant functions; in the paper they lie in `ℚ(κ₁)` and `κ₁` is a coordinate of the points of `S`, and
`G` permutes coordinates). -/
theorem glued_ex (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (T : Dat ρ X V0) {N : ℕ} (H : HostSys ρ T.D 40 N) : Nonempty (Glued H) := by
  have K := glue_pol C nf hn T H
  let P : Basic E0 H0 → Nm H → Fin (m + 1) → ℝ := fun y i k => (vec H y i).2 k / (vec H y i).1
  have PV : ∀ y i, vec H y i = (vec H y i).1 • hom (P y) i := fun y i => by
    have h := (K y).1 i
    refine Prod.ext (mul_one _).symm (funext fun k => ?_)
    show (vec H y i).2 k = (vec H y i).1 * ((vec H y i).2 k / (vec H y i).1)
    rw [mul_div_cancel₀ _ h.ne']
  have ch : ∀ y, PT4.Du.Cht (fun i => chM (m + 1) (vec H y i)) (P y) := fun y => ⟨chM (m + 1), fun i => ((vec H y i).1)⁻¹, fun i => ⟨inv_pos.2 ((K y).1 i), by
    show chM (m + 1) (hom (P y) i) = ((vec H y i).1)⁻¹ • chM (m + 1) (vec H y i)
    rw [congrArg (chM (m + 1)) (PV y i), map_smul, smul_smul, inv_mul_cancel₀ ((K y).1 i).ne', one_smul]⟩⟩
  refine ⟨{ P := P, P_vec := fun y i => ⟨_, (K y).1 i, PV y i⟩, poly := fun y => ?_, reg := fun i k => ?_, facets := fun y F => ?_ }⟩
  · obtain ⟨-, h, hh⟩ := K y
    exact (hh inferInstance).1.dc.poly (ch y)
  · rcases i with a | ⟨g, o, a⟩
    · show Reg E0 H0 fun y => X y a.1 k / 1
      simp only [div_one]; exact C.reg a.1 k
    · obtain ⟨c, c0, hc⟩ := (H.host o).reg
      have n0 : ∀ y, (c (g⁻¹ • y) a • (H.host o).R (g⁻¹ • y) a).1 ≠ 0 := fun y => by
        have h := (K y).1 (.inr (g, ⟨o, a⟩))
        have h : 0 < ((H.host o).R (g⁻¹ • y) a).1 := h
        exact (mul_pos (c0 _ _) h).ne'
      have R1 := reg_g ga g⁻¹ (hc a).1
      have R2 := fun j => reg_g ga g⁻¹ ((hc a).2 j)
      have := (Reg.sum Finset.univ fun j => (ρr g k j).mul (R2 j)).div R1 n0
      refine Eq.mp (congrArg (Reg E0 H0) (funext fun y => Eq.symm ?_)) this
      show (∑ j, (ρ g).1 k j * ((H.host o).R (g⁻¹ • y) a).2 j) / ((H.host o).R (g⁻¹ • y) a).1 = (∑ j, (ρ g).1 k j * (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).2 j)) / (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).1)
      have : ∀ j, (ρ g).1 k j * (c (g⁻¹ • y) a * ((H.host o).R (g⁻¹ • y) a).2 j) = c (g⁻¹ • y) a * ((ρ g).1 k j * ((H.host o).R (g⁻¹ • y) a).2 j) := fun j => by ring
      simp only [this]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (c0 _ _).ne']
  · obtain ⟨-, h, hh⟩ := K y
    obtain ⟨PG, t1, t2⟩ := hh inferInstance
    rw [PG.dc.facets (ch y)]
    have s1 : ∀ p, {i | h (.inl p) ⬝ᵥ chM (m + 1) (vec H y i) = 0} = FM H (T.ν p) y := fun p => Set.ext fun i => t1 p i
    have s2 : ∀ v k, {i | h (.inr ⟨v, k⟩) ⬝ᵥ chM (m + 1) (vec H y i) = 0} = FQ H v.1 v.2 k := fun v k => Set.ext fun i => t2 v k i
    have s3 : ∀ Z : Set V, Z ∩ V0 = ∅ → FM H (.inl Z) y = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z} := fun Z hZ => Set.ext fun i => by
      rcases i with a | q
      · exact ⟨fun ⟨Z', h1, h2⟩ => ⟨a, rfl, by rw [Sum.inl.inj h1]; exact h2⟩, fun ⟨a', h1, h2⟩ => ⟨Z, rfl, by rw [Sum.inl.inj h1]; exact h2⟩⟩
      · refine iff_of_false (fun h => ?_) fun ⟨a', h1, _⟩ => by cases h1
        have : q.1 • H.base q.2.1 ∈ Z ∩ V0 := ⟨h.1.2, C.inv0 _ _ (H.base_mem _)⟩
        rw [hZ] at this; exact this
    constructor
    · rintro ⟨p | ⟨v, k⟩, rfl⟩
      · rw [s1]
        by_cases q : ∃ v, T.ν p ∈ IN T.D (T.φ v)
        · obtain ⟨v, hv⟩ := q
          exact .inr (.inl ⟨T.φ v, (T.φr _).2 ⟨v, rfl⟩, _, hv, rfl⟩)
        · obtain ⟨F, hF⟩ := (T.νc p).resolve_left q
          have e0 : F.1 ∩ V0 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ⟨h1, h2⟩ => by
            obtain ⟨v, rfl⟩ := (T.φr a).1 h2
            exact q ⟨v, by rw [hF]; exact ⟨F.2, h1⟩⟩
          exact .inr (.inr ⟨F.1, F.2, e0, by rw [hF, s3 _ e0]⟩)
      · exact .inl ⟨v.1, v.2, k, s2 v k⟩
    · rintro (⟨g, o, k, rfl⟩ | ⟨u, hu, p, hp, rfl⟩ | ⟨Z, h1, h2, rfl⟩)
      · exact ⟨.inr ⟨(g, o), k⟩, s2 _ _⟩
      · obtain ⟨v, rfl⟩ := (T.φr u).1 hu
        obtain ⟨i, rfl⟩ := (T.hI v p).1 hp
        exact ⟨.inl _, s1 _⟩
      · obtain ⟨p, hp⟩ := T.νF ⟨Z, h1⟩
        exact ⟨.inl p, by rw [s1, hp, s3 Z h2]⟩

end

end PL.N2.Gl
