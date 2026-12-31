/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Core
public import Library.NamelessSpaces.GroupFine
public import Library.NamelessSpaces.GroupCarrier

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: group base

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.G

open PU6 (IsPolytope IsFace)

set_option linter.unusedSectionVars false

namespace PL.N1

open PT4.Dm PT4.Dm.Prm PT4.GConv PT4.Mk PT4.Syd

open PT4Fin (Eh hom IsFacet)

/-! ## 1. Coordinates in a field K -/
/-- a K-linear projection of the reals onto K -/
theorem retr (K : IntermediateField ℚ ℝ) : ∃ π : ℝ →ₗ[K] K, ∀ c : K, π (c : ℝ) = c := by
  obtain ⟨π, h⟩ := (Algebra.linearMap K ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K ℝ).injective)
  exact ⟨π, fun c => LinearMap.congr_fun h c⟩

/-- the projection of a zero of a form with coefficients in K is a zero -/
theorem retr_dot (K : IntermediateField ℚ ℝ) (π : ℝ →ₗ[K] K) {m : ℕ} {a x : EV m} (ha : ∀ i, a i ∈ K) : a ⬝ᵥ (fun i => ((π (x i) : K) : ℝ)) = ((π (a ⬝ᵥ x) : K) : ℝ) := by
  simp only [dotProduct]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : a i * x i = (⟨a i, ha i⟩ : K) • x i := rfl
  rw [this, map_smul]; rfl

/-- a form that has values in K at the vectors with coordinates in K -/
def KF (K : IntermediateField ℚ ℝ) {d : ℕ} (f : Dual ℝ (Eh d)) : Prop := ∀ z : Eh d, z.1 ∈ K → (∀ k, z.2 k ∈ K) → f z ∈ K

/-- each facet of a polytope with vertices in K^d has a form over K -/
theorem facet_K (K : IntermediateField ℚ ℝ) {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (va : ∀ b a, v b a ∈ K) {Z : Set V} (hZ : IsFacet v Z) :
    ∃ f : Dual ℝ (Eh d), KF K f ∧ ∀ i, 0 ≤ f (hom v i) ∧ (f (hom v i) = 0 ↔ i ∈ Z) := by
  classical
  obtain ⟨h1, h2⟩ := (PT4Fin.isFacet_iff v hv Z).1 hZ
  obtain ⟨f, f0, fZ⟩ := (PT4Fin.face_iff v Z).1 h1
  have hz : ∀ i, f (hom v i) = 0 ↔ i ∈ Z := fun i => by rw [fZ]; rfl
  have ne : f ≠ 0 := fun q => by
    have : Z = Set.univ := Set.eq_univ_of_forall fun i => (hz i).1 (by rw [q]; rfl)
    rw [this] at h2
    have h3 : finrank ℝ (Submodule.span ℝ (hom v '' Set.univ)) = d + 1 := rk_univ hv
    have h2 : finrank ℝ (Submodule.span ℝ (hom v '' Set.univ)) = d := h2
    omega
  -- the vector of the form
  let F : EV (d + 1) := vF (f ∘ₗ (chE d).symm.toLinearMap)
  have hF : ∀ z, F ⬝ᵥ chE d z = f z := fun z => by rw [vF_dot]; show f ((chE d).symm (chE d z)) = _; rw [LinearEquiv.symm_apply_apply]
  obtain ⟨i0, hi0⟩ : ∃ i, F i ≠ 0 := by
    by_contra q; push Not at q
    refine ne (LinearMap.ext fun z => ?_)
    rw [← hF, show F = 0 from funext q, zero_dotProduct]; rfl
  let s : ℝ := |F i0|⁻¹
  have s0 : 0 < s := inv_pos.2 (abs_pos.2 hi0)
  let F1 : EV (d + 1) := s • F
  have F10 : F1 i0 = 1 ∨ F1 i0 = -1 := by
    show |F i0|⁻¹ * F i0 = 1 ∨ |F i0|⁻¹ * F i0 = -1
    rcases lt_or_gt_of_ne hi0 with q | q
    · right; rw [abs_of_neg q]; field_simp
    · left; rw [abs_of_pos q]; field_simp
  obtain ⟨π, hπ⟩ := retr K
  let F2 : EV (d + 1) := fun i => ((π (F1 i) : K) : ℝ)
  have F20 : F2 i0 = F1 i0 := by
    show ((π (F1 i0) : K) : ℝ) = F1 i0
    rcases F10 with q | q
    · rw [q]; have := hπ 1; rw [show ((1 : K) : ℝ) = 1 from rfl] at this; rw [this]; rfl
    · rw [q]; have := hπ (-1); rw [show ((-1 : K) : ℝ) = -1 from rfl] at this; rw [this]; rfl
  have hK : ∀ i k, chE d (hom v i) k ∈ K := fun i k => by
    refine Fin.cases ?_ (fun j => ?_) k
    exacts [one_mem K, va i j]
  let f2 : Dual ℝ (Eh d) := PT4.Du.fr F2 ∘ₗ (chE d).toLinearMap
  have hf2 : ∀ z, f2 z = F2 ⬝ᵥ chE d z := fun z => rfl
  have z2 : ∀ i ∈ Z, f2 (hom v i) = 0 := fun i hi => by
    rw [hf2, dotProduct_comm, retr_dot K π (hK i), dotProduct_comm, smul_dotProduct, hF, (hz i).2 hi, smul_zero, map_zero]; rfl
  obtain ⟨c, hc⟩ := PT4Fin.form_unique _ h2 f f2 ne (PT4Fin.zero_on_span v Z f fun i hi => (hz i).2 hi) (PT4Fin.zero_on_span v Z f2 z2)
  have e2 : ∀ z, f2 z = c * f z := fun z => by rw [hc]; rfl
  have cs : c = s := by
    have h3 := e2 ((chE d).symm (Pi.single i0 1))
    rw [hf2, ← hF, LinearEquiv.apply_symm_apply, dotProduct_single, dotProduct_single, mul_one, mul_one, F20] at h3
    exact (mul_right_cancel₀ hi0 h3).symm
  refine ⟨f2, fun z h3 h4 => ?_, fun i => ⟨by rw [e2, cs]; exact mul_nonneg s0.le (f0 i), by rw [e2, cs, mul_eq_zero, or_iff_right s0.ne']; exact hz i⟩⟩
  rw [hf2]
  refine sum_mem fun k _ => mul_mem (π (F1 k)).2 ?_
  refine Fin.cases ?_ (fun j => ?_) k
  exacts [h3, h4 j]

/-! ## 2. The polytope X over K -/
/-- the theorem `PT4.Syd.base_ex` with a number field K in the place of the field of all real algebraic numbers; the proof is the same -/
theorem base_exK (K : IntermediateField ℚ ℝ) {D : ℕ} (hD : 1 ≤ D) {V : Type} [Fintype V] {v : V → Fin (D + 1) → ℝ} (hv : PU6.IsPolytope v) (va : ∀ b a, v b a ∈ K) {G : Type} [Group G] [Fintype G]
    (A : G →* ((Fin (D + 1) → ℝ) ≃ₗ[ℝ] (Fin (D + 1) → ℝ))) (Aa : ∀ g k a, A g (Pi.single k 1) a ∈ K) (pm : G →* Equiv.Perm V) (hA : ∀ g b, A g (v b) = v (pm g b))
    (free : ∀ g (f : Flg (hom v) (D + 1)), (∀ i, pm g '' f.1 i = f.1 i) → g = 1) (big : Fintype.card G < Nat.card (Flg (hom v) (D + 1))) :
    ∃ (_ : MulAction G (Fcs (hom v) (D + 1))) (Q : Type) (_ : Fintype Q) (_ : Nontrivial Q) (φ : G × Q ≃ Flg (hom v) (D + 1)) (X : SCmb D (Fcs (hom v) (D + 1)) (G × Q))
      (H : Fcs (hom v) (D + 1) → EV (D + 2)) (u : G × Q → EV (D + 2)),
      SRl X H (Pi.single 0 1) u ∧ (∀ g v i, X.c (sh g v) i = g • X.c v i) ∧ (∀ g n y, H (g • n) ⬝ᵥ TA A g y = H n ⬝ᵥ y) ∧ (∀ n a, H n a ∈ K) ∧
      (∀ v i, (X.c v i).1 = (φ v).1 (i.1 + 1)) ∧ ∀ g v i, (φ (sh g v)).1 i = pm g '' (φ v).1 i := by
  classical
  let x := hom v
  have h0 : Vf x ∅ := vf_empty _
  have h1 : ∀ i, Vf x {i} := fun i => (isFace_vf _ _).1 (PT4Fin.face_vertex _ hv.2 i)
  have r4 : rk x Set.univ = D + 1 + 1 := rk_univ hv
  have hL : ∀ g a, LA A g (x a) = x (pm g a) := fun g a => Prod.ext rfl (hA g a)
  obtain ⟨act, Q, fQ, nQ, φ, X, a1, a2, a3, a4⟩ := flags_G pm (LA A) hL r4 h0 h1 hD free big
  -- the facets and their forms
  let Fa : Type := {Z : Set V // Vf x Z ∧ rk x Z = D + 1}
  have : Fintype Fa := Fintype.ofFinite _
  have : Fintype (Fcs x (D + 1)) := Fintype.ofFinite _
  have : Fintype (Flg x (D + 1)) := Fintype.ofFinite _
  have ff : ∀ (g : Fa), ∃ f : Dual ℝ (Eh (D + 1)), KF K f ∧ ∀ i, 0 ≤ f (hom v i) ∧ (f (hom v i) = 0 ↔ i ∈ g.1) := fun g =>
    facet_K K hv va ((PT4Fin.isFacet_iff _ hv _).2 ⟨(isFace_vf _ _).2 g.2.1, g.2.2⟩)
  choose n na hn using ff
  have sp : ∀ (Z : Set V) (b : V), Vf x Z → b ∉ Z → ∃ g : Fa, Z ⊆ g.1 ∧ b ∉ g.1 := fun Z b hZ hb => by
    obtain ⟨g, g1, g2⟩ := fac_sep v Z hZ b hb
    exact ⟨⟨g.1, (isFace_vf _ _).1 g.2.1, rk_fac hv g⟩, g1, g2⟩
  let al0 : Fcs x (D + 1) → Dual ℝ (Eh (D + 1)) := fun τ => ∑ g : Fa, if τ.1 ⊆ g.1 then n g else 0
  have al0a : ∀ τ y, al0 τ y = ∑ g : Fa, if τ.1 ⊆ g.1 then n g y else 0 := fun τ y => by
    simp only [al0, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
  have alt : ∀ (τ : Fcs x (D + 1)) (b : V), ∀ g ∈ (Finset.univ : Finset Fa), 0 ≤ if τ.1 ⊆ g.1 then n g (hom v b) else 0 := fun τ b g _ => by split_ifs; exacts [(hn g b).1, le_rfl]
  have al0n : ∀ τ b, 0 ≤ al0 τ (x b) ∧ (al0 τ (x b) = 0 ↔ b ∈ τ.1) := fun τ b => by
    rw [al0a]
    refine ⟨Finset.sum_nonneg (alt τ b), ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg (alt τ b)]
    refine ⟨fun h => ?_, fun h g _ => ?_⟩
    · by_contra q
      obtain ⟨g, g1, g2⟩ := sp τ.1 b τ.2.1 q
      have := h g (Finset.mem_univ g)
      rw [ite_eq_left g1] at this
      exact g2 ((hn g b).2.1 this)
    · split_ifs with q
      exacts [(hn g b).2.2 (q h), rfl]
  -- the mean over the group
  let al : Fcs x (D + 1) → Dual ℝ (Eh (D + 1)) := fun τ => ∑ h : G, (al0 (h • τ)) ∘ₗ (LA A h).toLinearMap
  have ala : ∀ τ y, al τ y = ∑ h : G, al0 (h • τ) (LA A h y) := fun τ y => by simp only [al, LinearMap.sum_apply]; rfl
  have alG : ∀ g τ y, al (g • τ) (LA A g y) = al τ y := fun g τ y => by
    rw [ala, ala]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    show _ = al0 ((h * g) • τ) (LA A (h * g) y)
    rw [mul_smul, LA_mul]
  have aln : ∀ τ b, 0 ≤ al τ (x b) ∧ (al τ (x b) = 0 ↔ b ∈ τ.1) := fun τ b => by
    have m : ∀ h : G, 0 ≤ al0 (h • τ) (LA A h (x b)) ∧ (al0 (h • τ) (LA A h (x b)) = 0 ↔ b ∈ τ.1) := fun h => by
      rw [hL]; refine ⟨(al0n _ _).1, (al0n _ _).2.trans ?_⟩
      rw [a1, (pm h).injective.mem_set_image]
    rw [ala]
    refine ⟨Finset.sum_nonneg fun h _ => (m h).1, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun h _ => (m h).1]
    exact ⟨fun h => (m 1).2.1 (h 1 (Finset.mem_univ _)), fun hb h _ => (m h).2.2 hb⟩
  have cone : ∀ y : Eh (D + 1), (∀ τ : Fcs x (D + 1), rk x τ.1 = D + 1 → 0 ≤ al τ y) → ∃ c : V → ℝ, (∀ b, 0 ≤ c b) ∧ y = ∑ b, c b • hom v b := fun y hy =>
    fac_genB hv fun Z hZ hr => by
      have r1 : 1 ≤ rk x Z := (Nat.le_add_left 1 D).trans hr.ge
      exact ⟨al ⟨Z, hZ, r1, hr.le⟩, aln ⟨Z, hZ, r1, hr.le⟩, hy ⟨Z, hZ, r1, hr.le⟩ hr⟩
  have M : Gm (Subtype.val : Fcs x (D + 1) → Set V) (hom v) al := {
    one := fun b => rfl
    nn := aln
    gen := fun y hy => cone y fun τ _ => hy τ
    sp := fun Df h => hom_spB hv Df h }
  obtain ⟨L, Lf, Ln, C, c1, c2, c3⟩ := flag_comb r4 h0 h1 (by omega)
  have P := flag_pos r4 h0 h1 (by omega)
  obtain ⟨ε, e0, U, R⟩ := PT4.Fb.rat_ev (M.real P (by omega) C c1 c2 c3)
  -- the top facet
  let e : ℕ → ℝ := ee (D + 1) (ε : ℝ)
  let Λ : Fcs x (D + 1) → EV (D + 2) →ₗ[ℝ] ℝ := fun τ => al τ ∘ₗ (chE (D + 1)).symm.toLinearMap - e (rk x τ.1) • LinearMap.proj 0
  let H : Fcs x (D + 1) → EV (D + 2) := fun τ => vF (Λ τ)
  have Hd : ∀ τ y, H τ ⬝ᵥ y = al τ ((chE (D + 1)).symm y) - e (rk x τ.1) * y 0 := fun τ y => vF_dot _ _
  let J : EV (D + 2) → EV (D + 1 + 2) := fun y => em ((chE (D + 1)).symm y) (y 0)
  have Jp : ∀ y, pr (J y) = (chE (D + 1)).symm y := fun y => pr_em _ _
  have Jt : ∀ y, tt (J y) = y 0 := fun y => tt_em _ _
  have HJ : ∀ τ y, Hf (fun τ : Fcs x (D + 1) => rk x τ.1) al ε (.inl τ) ⬝ᵥ J y = H τ ⬝ᵥ y := fun τ y => by rw [Hf_t, Hd, Jp, Jt]
  have HT : ∀ z, Hf (fun τ : Fcs x (D + 1) => rk x τ.1) al ε (.inr ()) ⬝ᵥ z = (pr z).1 - tt z := fun z => by rw [Hf, nv_dot]; show (pr z).1 + -1 * tt z = _; ring
  let w : Flg x (D + 1) → EV (D + 2) := fun f => chE (D + 1) (pr (U f))
  have lastv : ∀ f, C.Hv f (Fin.last (D + 1)) = .inr () := fun f => by rw [c1]; exact ite_eq_right (by simp)
  have Ut : ∀ f, tt (U f) = (pr (U f)).1 := fun f => by
    have := (R.un (.inr ()) f).2.2 ⟨_, lastv f⟩; rw [HT] at this; linarith
  have Jw : ∀ f, J (w f) = U f := fun f => pr_ext (by rw [Jp]; exact LinearEquiv.symm_apply_apply _ _) (by rw [Jt, Ut]; rfl)
  have Cf : ∀ f τ, (∃ m, C.Hv f m = .inl τ) ↔ ∃ i : Fin (D + 1), f.1 (i.1 + 1) = τ.1 := fun f τ => by
    constructor
    · rintro ⟨m, hm⟩
      rw [c1] at hm
      split_ifs at hm with q
      have := congrArg Subtype.val (Sum.inl_injective hm)
      rw [fc_val _ f q] at this
      exact ⟨⟨m.1, q⟩, this⟩
    · rintro ⟨i, hi⟩
      refine ⟨i.castSucc, ?_⟩
      rw [c1, ite_eq_left (show i.castSucc.1 < D + 1 from i.2)]
      exact congrArg _ (Subtype.ext (by rw [fc_val _ f (show i.castSucc.1 < D + 1 from i.2)]; exact hi))
  refine ⟨act, Q, fQ, nQ, φ, X, H, fun v => w (φ v), ⟨fun τ v => ?_, fun v y hy => ?_, fun v => ?_, fun y hy => ?_⟩, a3, fun g τ y => ?_, fun τ a => ?_, a2, a4⟩
  · rw [← HJ, Jw]
    refine ⟨(R.un _ _).1, (R.un _ _).2.trans ((Cf _ _).trans (exists_congr fun i => ?_))⟩
    rw [← a2]; exact ⟨Subtype.ext, congrArg _⟩
  · obtain ⟨t, ht⟩ := R.uk (φ v) (J y) fun m => by
      rcases h : C.Hv (φ v) m with τ | o
      · obtain ⟨i, hi⟩ := (Cf _ _).1 ⟨m, h⟩
        rw [HJ, ← hy i]; congr 2
        exact Subtype.ext (by rw [a2]; exact hi.symm)
      · rw [HT, Jp, Jt]; exact sub_self _
    refine ⟨t, (chE (D + 1)).symm.injective ?_⟩
    rw [← Jp, ht, pr_smul, map_smul]; exact congrArg _ (LinearEquiv.symm_apply_apply _ _).symm
  · rw [s0_dot]; have := R.us (φ v); rw [sht_dot] at this; exact this
  · have ha : ∀ τ, 0 ≤ al τ ((chE (D + 1)).symm y) - e (rk x τ.1) * y 0 := fun τ => by rw [← Hd]; exact hy τ
    obtain ⟨c, c0, hc⟩ := cone ((chE (D + 1)).symm y) fun τ hτ => by
      have := ha τ; rwa [hτ, show e (D + 1) = 0 from ite_eq_right (lt_irrefl _), zero_mul, sub_zero] at this
    have y0 : 0 ≤ y 0 := by
      have : y 0 = ∑ b, c b := by
        have := congrArg Prod.fst hc
        rw [Prod.fst_sum] at this
        exact this.trans (Finset.sum_congr rfl fun b _ => mul_one _)
      rw [this]; exact Finset.sum_nonneg fun b _ => c0 b
    obtain ⟨t, d, t0, d0, h⟩ := R.comp (J y) (by
      rintro (τ | o)
      · rw [HJ]; exact hy τ
      · rw [HT, Jp, Jt]; exact (sub_self _).ge) (by rw [pht_dot, Jt]; exact y0)
    have dz : ∀ b, d b = 0 := by
      have q0 : Hf (fun τ : Fcs x (D + 1) => rk x τ.1) al ε (.inr ()) ⬝ᵥ J y = 0 := by rw [HT, Jp, Jt]; exact sub_self _
      have q1 : ∀ v, Hf (fun τ : Fcs x (D + 1) => rk x τ.1) al ε (.inr ()) ⬝ᵥ U v = 0 := fun v => by rw [HT, Ut, sub_self]
      have q2 : ∀ b, Hf (fun τ : Fcs x (D + 1) => rk x τ.1) al ε (.inr ()) ⬝ᵥ em (hom v b) 0 = 1 := fun b => by rw [HT, pr_em, tt_em]; exact sub_zero _
      rw [h, dotProduct_add, dotProduct_sum, dotProduct_sum] at q0
      simp only [dotProduct_smul, q1, q2, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] at q0
      have e2 : ∑ b, d b = 0 := q0
      exact fun b => (Finset.sum_eq_zero_iff_of_nonneg fun b _ => d0 b).1 e2 b (Finset.mem_univ b)
    refine ⟨fun v => t (φ v), fun v => t0 _, (chE (D + 1)).symm.injective ?_⟩
    rw [← Jp, h]
    simp only [dz, zero_smul, Finset.sum_const_zero, add_zero]
    rw [pr_sum, map_sum, ← Equiv.sum_comp φ]
    exact Finset.sum_congr rfl fun v _ => by rw [pr_smul, map_smul]; exact congrArg _ (LinearEquiv.symm_apply_apply _ _).symm
  · rw [Hd, Hd, TA_0, a1, rk_im pm (LA A) hL]
    have : (chE (D + 1)).symm (TA A g y) = LA A g ((chE (D + 1)).symm y) := LinearEquiv.symm_apply_apply _ _
    rw [this, alG]
  · have q : ∀ (t : ℝ) (p : Fin (D + 1) → ℝ), t ∈ K → (∀ k, p k ∈ K) → ∀ τ, al τ (t, p) ∈ K := fun t p ht hp τ => by
      rw [ala]
      refine sum_mem fun h _ => ?_
      rw [LA_ap, al0a]
      refine sum_mem fun g _ => ?_
      split_ifs
      · refine na g _ ht fun k => ?_
        show A h p k ∈ K
        rw [show p = ∑ i, p i • (Pi.single i 1 : Fin (D + 1) → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
        refine sum_mem fun i _ => ?_
        rw [map_smul]; exact mul_mem (hp i) (Aa h i k)
      · exact zero_mem _
    have sg : ∀ i j : Fin (D + 2), (Pi.single i 1 : EV (D + 2)) j ∈ K := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    show al τ ((chE (D + 1)).symm (Pi.single a 1)) - e (rk x τ.1) * (Pi.single a 1 : EV (D + 2)) 0 ∈ K
    refine sub_mem (q _ _ (sg _ _) (fun k => sg _ _) τ) (mul_mem ?_ (sg _ _))
    show ee (D + 1) (ε : ℝ) _ ∈ K
    unfold ee; split_ifs
    exacts [pow_mem (by exact_mod_cast K.algebraMap_mem ε) _, zero_mem _]

/-! ## 3. The base polytope with its group -/
/-- ρ g on the coordinate vectors -/
noncomputable def Al {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) where
  toFun g := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans ((ρ g).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)))
  map_one' := LinearEquiv.ext fun z => by show WithLp.ofLp (ρ 1 (pE z)) = z; rw [map_one]; rfl
  map_mul' g h := LinearEquiv.ext fun z => by show WithLp.ofLp (ρ (g * h) (pE z)) = WithLp.ofLp (ρ g (ρ h (pE z))); rw [map_mul]; rfl

theorem Al_ap {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (g : G) (z : Fin d → ℝ) : ρ g (pE z) = pE (Al ρ g z) := rfl

set_option maxHeartbeats 1000000 in
/--

HAND PROOF. Let Q be the polytope of `fine_poly` for M + 2 orbits. X is the polytope W_τ ≥ 0 with W_τ = α_τ - ε_(dim τ), one facet for each proper face τ of Q; its vertices are the complete flags of Q, and two flags are joined by an edge if and only if they differ in one face (`base_exK`, the theorem `PT4.Syd.base_ex` with K in the place of the real algebraic numbers). An element that keeps a flag fixes the means of its faces, and these are a basis; so it is 1, G acts freely on the flags, and the flags are G × Q'. An element that turns an edge fixes the d-1 common faces of the two flags, so it is the identity on a hyperplane and it is a reflection. The flag w_i starts with the vertex p_i. If a facet W_τ contains g w_i and h w_k, then τ contains g p_i and h p_k, so (g,i) = (h,k).
Coordinates: a facet form of Q, scaled so that one coefficient is ±1, is the only solution of a linear system over K, and so is a vertex of X with first coordinate 1. Apply a K-linear projection ℝ → K to the solution: it is again a solution. So the solution is in K. -/
theorem base_data {D : ℕ} (hD : 1 ≤ D) {G : Type} [Group G] [Fintype G] (ρ : G →* (Ed (D + 1) ≃ₗᵢ[ℝ] Ed (D + 1))) (ρi : Function.Injective ρ) (K : IntermediateField ℚ ℝ)
    (hK : ∀ g x, KC K x → KC K (ρ g x)) (M : ℕ) :
    ∃ (N Q : Type) (_ : Fintype N) (_ : MulAction G N) (_ : Fintype Q) (_ : Nontrivial Q) (X : SCmb D N (G × Q)) (H : N → EV (D + 2)) (u : G × Q → EV (D + 2)),
      SRl X H (Pi.single 0 1) u ∧ (∀ g v i, X.c (sh g v) i = g • X.c v i) ∧ (∀ g n y, H (g • n) ⬝ᵥ TA (Al ρ) g y = H n ⬝ᵥ y) ∧ (∀ n a, H n a ∈ K) ∧ (∀ v a, u v a ∈ K) ∧ (∀ g v, u (sh g v) = TA (Al ρ) g (u v)) ∧
      (∀ g v i, sh g v = X.fl v i → IsMirror (ρ g)) ∧ ∃ w : Fin M → G × Q, ∀ n (p q : G × Fin M), (∃ i, X.c (sh p.1 (w p.2)) i = n) → (∃ i, X.c (sh q.1 (w q.2)) i = n) → p = q := by
  classical
  obtain ⟨V, fV, v, pm, p, hv, va, ve, neg, fine⟩ := fine_poly ρ (by omega) ρi K hK (M + 2)
  have hA : ∀ g b, Al ρ g (v b) = v (pm g b) := fun g b => WithLp.toLp_injective 2 ((Al_ap ρ g (v b)).symm.trans (ve g b))
  have Aa : ∀ g k a, Al ρ g (Pi.single k 1) a ∈ K := fun g k a => hK g (pE (Pi.single k 1)) (fun j => by
    show (Pi.single k (1 : ℝ) : Fin (D + 1) → ℝ) j ∈ K
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) a
  have Q0 : In0 v := in0_neg hv neg
  have sy : ∀ g, Sy v (ρ g) (pm g) := fun g a => ve g a
  have h0 : Vf (hom v) ∅ := vf_empty _
  have r1 : ∀ i : V, rk (hom v) {i} = 1 := fun i => by
    unfold rk; rw [Set.image_singleton]
    exact finrank_span_singleton fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)
  have ru : rk (hom v) Set.univ = D + 1 + 1 := rk_univ hv
  have big : Fintype.card G < Nat.card (Flg (hom v) (D + 1)) := by
    have inj : Function.Injective fun q : G × Fin (M + 2) => pm q.1 (p q.2) := fun a b e => by
      have e : pm a.1 (p a.2) = pm b.1 (p b.2) := e
      have := fine {pm a.1 (p a.2)} (PT4Fin.face_vertex _ hv.2 _) (fun q => by have := r1 (pm a.1 (p a.2)); rw [q, ru] at this; omega) a.1 b.1 a.2 b.2 rfl e.symm
      exact Prod.ext this.1 this.2
    have c1 := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod, Fintype.card_fin] at c1
    have c2 : 0 < Fintype.card G := Fintype.card_pos
    have c3 := flag_many hv
    nlinarith
  obtain ⟨act, Q', _, _, φ, X, H, u, R, cc, hH, Ha, a2, a4⟩ := base_exK K hD hv va (Al ρ) Aa pm hA
    (fun g f h => ρi ((free_flag Q0 (flg_flag hv (fun _ h => h) f) (sy g) fun i => h _).trans (map_one ρ).symm)) big
  have : Fintype (Fcs (hom v) (D + 1)) := Fintype.ofFinite _
  have uT : ∀ g w, u (sh g w) = TA (Al ρ) g (u w) := fun g w => by
    obtain ⟨t, ht⟩ := R.uk (sh g w) (TA (Al ρ) g (u w)) fun i => by rw [cc, hH]; exact (R.un _ _).2.2 ⟨i, rfl⟩
    have h1 := congrArg (Pi.single 0 1 ⬝ᵥ ·) ht
    simp only [dotProduct_smul, R.us, smul_eq_mul, mul_one] at h1
    rw [s0_dot, TA_0, ← s0_dot (u w), R.us] at h1
    rw [ht, ← h1, one_smul]
  obtain ⟨π, hπ⟩ := retr K
  have uK : ∀ w a, u w a ∈ K := fun w a => by
    let u' : EV (D + 2) := fun i => ((π (u w i) : K) : ℝ)
    obtain ⟨t, ht⟩ := R.uk w u' fun i => by rw [retr_dot K π (Ha _), (R.un _ _).2.2 ⟨i, rfl⟩, map_zero]; rfl
    have u0 : u w 0 = 1 := by rw [← s0_dot (u w)]; exact R.us w
    have h1 : u' 0 = t * u w 0 := congrFun ht 0
    have h2 : u' 0 = 1 := by show ((π (u w 0) : K) : ℝ) = 1; rw [u0]; have := hπ 1; rw [show ((1 : K) : ℝ) = 1 from rfl] at this; rw [this]; rfl
    rw [h2, u0, mul_one] at h1
    rw [← h1, one_smul] at ht
    rw [← ht]; exact (π (u w a)).2
  -- the flags through the chosen vertices
  have key : ∀ i : V, ∃ g : Flg (hom v) (D + 1), g.1 1 = {i} := fun i => by
    obtain ⟨Z, c, e⟩ := ch_down h0 1 {i} ((isFace_vf _ _).1 (PT4Fin.face_vertex _ hv.2 i)) (r1 i)
    obtain ⟨g, hg⟩ := flag_through ru (by omega : 1 ≤ D + 1) c
    exact ⟨g, (hg 1 le_rfl).trans e⟩
  choose f hf using key
  let ι : Fin M → Fin (M + 2) := Fin.castLE (by omega)
  let w : Fin M → G × Q' := fun i => φ.symm (f (p (ι i)))
  have mem : ∀ (g : G) i j, pm g (p (ι i)) ∈ (X.c (sh g (w i)) j).1 := fun g i j => by
    rw [a2]
    refine (φ (sh g (w i))).2.1.2 1 (j.1 + 1) (by omega) (by omega) ?_
    rw [a4]; refine ⟨p (ι i), ?_, rfl⟩
    show _ ∈ (φ (φ.symm (f (p (ι i))))).1 1
    rw [φ.apply_symm_apply, hf]; rfl
  refine ⟨Fcs (hom v) (D + 1), Q', inferInstance, act, inferInstance, inferInstance, X, H, u, R, cc, hH, Ha, uK, uT, fun g a i h => ?_, w, ?_⟩
  · have keep : ∀ j : Fin (D + 1), j ≠ i → pm g '' (φ a).1 (j.1 + 1) = (φ a).1 (j.1 + 1) := fun j hj => by
      rw [← a4, ← a2, h, X.f1 a i j hj, a2]
    have g1 : ρ g ≠ 1 := fun e1 => by
      have : g = 1 := ρi (e1.trans (map_one ρ).symm)
      rw [this] at h; exact X.fne a i (h.symm.trans (Prod.ext (one_mul _) rfl))
    obtain ⟨n, n0, hn, -⟩ := mirror_flag Q0 (flg_flag hv (fun _ h => h) (φ a)) (sy g) i (fun j hj => keep j hj) g1
    exact ⟨n, n0, hn⟩
  · rintro n ⟨g, i⟩ ⟨h, k⟩ ⟨j, hj⟩ ⟨j', hj'⟩
    have m1 := mem g i j; have m2 := mem h k j'
    rw [show X.c (sh g (w i)) j = n from hj] at m1
    rw [show X.c (sh h (w k)) j' = n from hj'] at m2
    have := fine n.1 ((isFace_vf _ _).2 n.2.1) (fun q => by have := n.2.2.2; rw [q, ru] at this; omega) g h _ _ m1 m2
    exact Prod.ext this.1 (Fin.castLE_injective _ this.2)

/-! ## 4. Constants in K are regular if a generator of K is a coordinate -/
theorem reg_K {ν : Type} {S : Set (ν → ℝ)} {κ : ℝ} {j : ν} (hj : ∀ x ∈ S, x j = κ) {c : ℝ} (hc : c ∈ IntermediateField.adjoin ℚ {κ}) : Reg (Subtype.val : S → ν → ℝ) fun _ => c := by
  have add : ∀ {a b : ℝ}, Reg (Subtype.val : S → ν → ℝ) (fun _ => a) → Reg (Subtype.val : S → ν → ℝ) (fun _ => b) → Reg (Subtype.val : S → ν → ℝ) fun _ => a + b := by
    rintro a b ⟨p, q, h⟩ ⟨p', q', h'⟩
    refine ⟨p * q' + q * p', q * q', fun x => ⟨by rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1, ?_⟩⟩
    show a + b = _
    rw [map_mul, map_add, map_mul, map_mul, ← div_add_div _ _ (h x).1 (h' x).1, ← (h x).2, ← (h' x).2]
  have cst : ∀ q : ℚ, Reg (Subtype.val : S → ν → ℝ) fun _ => (q : ℝ) := fun q => ⟨MvPolynomial.C q, 1, fun x => by simp⟩
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = κ := hx
    refine ⟨MvPolynomial.X j, 1, fun x => ⟨by simp, ?_⟩⟩
    rw [MvPolynomial.aeval_X, map_one, div_one, hj _ x.2]
  | algebraMap q => exact cst q
  | add a b _ _ h1 h2 => exact add h1 h2
  | inv a _ h =>
    by_cases a0 : a = 0
    · rw [a0, _root_.inv_zero]; simpa using cst 0
    · exact PT4.GConv.reg_inv h fun _ => a0
  | mul a b _ _ h1 h2 => exact PT4.GConv.reg_mul h1 h2

/-! ## 5. The lemma -/
/-- an edge of X that an element turns -/
theorem turn_edge {D : ℕ} {N G Q : Type} [Group G] {X : SCmb D N (G × Q)} {Φ A : Type} {Z : Φ → A ⊕ (G × Q) → Prop} {ζ : N → Φ}
    (hZ : ∀ f v, Z f (.inr v) ↔ ∃ i, ζ (X.c v i) = f) (ζi : Function.Injective ζ) {g : G} {v : G × Q} (e : PT4.Jc.Edg Z v (sh g v)) : ∃ i, sh g v = X.fl v i := by
  obtain ⟨i, hi⟩ : ∃ i, X.c v i ≠ X.c (sh g v) i := by
    by_contra q; push Not at q; exact e.1 (X.inj _ _ q)
  refine ⟨i, ?_⟩
  have key : (.inr (X.fl v i) : A ⊕ (G × Q)) = .inr v ∨ (.inr (X.fl v i) : A ⊕ (G × Q)) = .inr (sh g v) := by
    refine e.2 _ fun f h1 h2 => ?_
    obtain ⟨j, rfl⟩ := (hZ _ _).1 h1
    obtain ⟨j', h3⟩ := (hZ _ _).1 h2
    have h3 := ζi h3
    obtain rfl := X.lj h3
    refine (hZ _ _).2 ⟨j', ?_⟩
    rw [X.f1 v i j' fun q => hi (by rw [← q]; exact h3.symm)]
  rcases key with h | h
  · exact absurd (Sum.inr.inj h) (X.fne v i)
  · exact (Sum.inr.inj h).symm

theorem turn_two {D : ℕ} {N G Q : Type} [Group G] [Fintype G] [Fintype Q] [MulAction G N] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i) {g : G} {v : G × Q} {i} (h : sh g v = X.fl v i) : g * g = 1 := by
  have h1 : sh g (X.fl v i) = v := by
    rcases X.f3 (sh g v) (sh g (X.fl v i)) i fun j hj => by rw [cc, cc, X.f1 v i j hj] with q | q
    · exact absurd (PT4.Gf.sh_inj g q) (X.fne v i)
    · rw [q, h, X.ff]
  rw [← h] at h1
  have h2 : sh (g * g) v = sh g (sh g v) := Prod.ext (mul_assoc _ _ _) rfl
  exact PT4.Gf.sh_free (h2.trans h1)

/-- a matrix with entries in K keeps the vectors with coordinates in K -/
theorem kc_of {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (K : IntermediateField ℚ ℝ) (hK : ∀ g (i k : Fin d), (ρ g (EuclideanSpace.single k 1)) i ∈ K) (g : G) (x : Ed d) (hx : KC K x) : KC K (ρ g x) := fun i => by
  have e : x = ∑ k, x k • (EuclideanSpace.single k 1 : Ed d) := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    show x i = ∑ k, x k * (Pi.single k (1 : ℝ) : Fin d → ℝ) i
    simp [Pi.single_apply]
  rw [e, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_mem fun k _ => ?_
  rw [map_smul]; exact mul_mem (hx k) (hK g i k)

/--
SOURCE. let M be a number. There is a G-carrier X that does not depend on y, with V_0 the set of all vertices and with vertices in K^d. It has vertices v_1, .., v_M such that no facet of X contains two different elements of the set {g v_i}, and these |G|M elements are different. (The setting is that of Section ss:red: d ≥ 4, G a finite group of isometries with matrices over K = Q(κ₁), acting on S, κ₁ a coordinate that is constant on S.)
HAND PROOF. X, its flags and the vertices v_i are those of `base_data`. X is simple, so each vertex lies on d facets (P1). The graph of flags is connected (P2). (P3) is empty. (G1), (G3) and the claim on the v_i are in `base_data`; (G2) and (G4) are in `carrier_of`. The elements g v_i are different: each vertex lies on a facet, and no facet contains two different ones. The coordinates of the vertices are in K = Q(κ₁), and constants in K are regular on S, since κ₁ is a coordinate (`reg_K`).
FIDELITY. polytopes with regular vertices and one face lattice, the equation (X_gy)_ga = g(X_y)_a, V0 invariant, (P1), (P2), (P3), (G1)-(G4). An edge of Γ_0 is a face with exactly two vertices, both in V0; the rank in (P3) is the rank of the set of all forms (nonnegative on the polytope, zero exactly on the facet) in the dual of R × R^d. "The set of the g v_i has |G|M elements" is the injectivity of (g,i) ↦ g v_i. K is `IntermediateField.adjoin ℚ {κ}`. For empty S the clauses of the carrier say nothing; the text has S non-empty. S needs no further property here (closed, basic), so the Lean statement is more general. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. -/
theorem lem_base {d : ℕ} (hd : 4 ≤ d) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (ρi : Function.Injective ρ) {ν : Type} (S : Set (ν → ℝ)) [MulAction G S]
    (κ : ℝ) (j : ν) (hj : ∀ x ∈ S, x j = κ) (hK : ∀ g (i k : Fin d), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ}) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : V → Fin d → ℝ) (v : Fin M → V), GCarrier ρ S pm (fun _ => X) Set.univ ∧ (∀ a k, X a k ∈ IntermediateField.adjoin ℚ {κ}) ∧
      Function.Injective (fun p : G × Fin M => pm p.1 (v p.2)) ∧ ∀ F, IsFacet X F → ∀ p q : G × Fin M, pm p.1 (v p.2) ∈ F → pm q.1 (v q.2) ∈ F → p = q := by
  classical
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have := Fintype.ofFinite G
  set K := IntermediateField.adjoin ℚ {κ}
  have hK' : ∀ g x, KC K x → KC K (ρ g x) := kc_of ρ K hK
  obtain ⟨N, Q, _, _, _, _, X, H, u, R, cc, hH, Ha, uK, uT, mir, w, hw⟩ := base_data (by omega) ρ ρi K hK' M
  let act0 : MulAction G Empty := { smul := fun _ a => a, one_smul := fun a => a.elim, mul_smul := fun _ _ a => a.elim }
  let x : Empty ⊕ (G × Q) → EV (D + 2) := Sum.elim (fun a => a.elim) u
  let Z : N → Empty ⊕ (G × Q) → Prop := fun n a => a.elim (fun a => a.elim) fun v => ∃ i, X.c v i = n
  have u0 : ∀ w, u w 0 = 1 := fun w => by rw [← s0_dot (u w)]; exact R.us w
  have P : Pol x H := by
    have := PT4.Dma.pol_rn (PT4.Gf.scmb_pol R) (Equiv.emptySum Empty (G × Q)) (Equiv.refl N)
    have e : (fun i => u (Equiv.emptySum Empty (G × Q) i)) = x := funext fun i => by rcases i with a | v; exacts [a.elim, rfl]
    rw [e] at this; exact this
  have tab : ∀ f v, H f ⬝ᵥ x v = 0 ↔ Z f v := fun f v => by rcases v with a | v; exacts [a.elim, (R.un f v).2]
  have p0 : ∀ v, 0 < x v 0 := fun v => by rcases v with a | v; exacts [a.elim, by show 0 < u v 0; rw [u0]; exact one_pos]
  have ptK : ∀ v k, pt x v k ∈ K := fun v k => by
    rcases v with a | v
    · exact a.elim
    · exact mul_mem (inv_mem (uK v 0)) (uK v k.succ)
  have C := carrier_of (A := Empty) ρ (Al ρ) (Al_ap ρ) (S := S) (x := fun _ => x) (l := fun _ => H) (Z := Z) (fun _ => P) (fun _ => tab) (fun v k => reg_K hj (ptK v k))
    (fun v => ?_) (fun v v' => ?_) (fun _ a => a.elim) ⟨fun g f a => ?_, fun g f v h1 h2 => ?_⟩ (fun g _ a => ?_) (fun _ => p0) fun g v e => ?_
  · have ur : (Set.range (Sum.inr : G × Q → Empty ⊕ (G × Q))) = Set.univ := Set.eq_univ_of_forall fun a => by rcases a with a | v; exacts [a.elim, ⟨v, rfl⟩]
    rw [ur] at C
    have key : ∀ F, IsFacet (pt x) F → ∀ p q : G × Fin M, (avH p.1 (.inr (w p.2)) : Empty ⊕ (G × Q)) ∈ F → (avH q.1 (.inr (w q.2)) : Empty ⊕ (G × Q)) ∈ F → p = q := fun F hF p q h1 h2 => by
      obtain ⟨n, rfl⟩ := (facet_iff P p0 tab F).1 hF
      exact hw n p q h1 h2
    refine ⟨Empty ⊕ (G × Q), inferInstance, avH, pt x, fun i => .inr (w i), C, ptK, fun p q h => ?_, key⟩
    have h : (avH p.1 (.inr (w p.2)) : Empty ⊕ (G × Q)) = avH q.1 (.inr (w q.2)) := h
    have m1 : (avH p.1 (.inr (w p.2)) : Empty ⊕ (G × Q)) ∈ {a | Z (X.c (sh p.1 (w p.2)) 0) a} := ⟨0, rfl⟩
    exact key _ ((facet_iff P p0 tab _).2 ⟨X.c (sh p.1 (w p.2)) 0, rfl⟩) p q m1 (h ▸ m1)
  · refine (Nat.card_congr (Equiv.ofBijective (fun i : Fin (D + 1) => (⟨X.c v i, i, rfl⟩ : {f // Z f (.inr v)})) ⟨fun i j h => PT4.Gf.c_in X v (congrArg Subtype.val h), ?_⟩)).symm.trans (by simp)
    rintro ⟨n, i, rfl⟩; exact ⟨i, rfl⟩
  · refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _ (X.con v v')
    obtain ⟨i, rfl⟩ := h
    refine ⟨(X.fne a i).symm, fun c hc => ?_⟩
    rcases c with c | c
    · exact c.elim
    · refine (X.f3 a c i fun j hj => ?_).imp (congrArg _) (congrArg _)
      obtain ⟨j', h⟩ := hc (X.c a j) ⟨j, rfl⟩ ⟨j, X.f1 a i j hj⟩
      obtain rfl := X.lj h; exact h
  · rcases a with a | v
    · exact a.elim
    · show (∃ i, X.c (sh g v) i = g • f) ↔ ∃ i, X.c v i = f
      exact exists_congr fun i => by rw [cc, smul_left_cancel_iff]
  · obtain ⟨i, rfl⟩ := h1
    obtain ⟨k, h⟩ := h2
    rw [← cc] at h ⊢
    obtain rfl := X.lj h; exact h.symm
  · rcases a with a | v
    · exact a.elim
    · exact uT g v
  · obtain ⟨i, hi⟩ := turn_edge (Z := Z) (ζ := id) (fun f v => Iff.rfl) Function.injective_id e
    refine ⟨mir g v i hi, turn_two cc hi, fun f h1 h2 => ?_⟩
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, h⟩ := h2
    obtain rfl := X.lj h
    rw [← cc]; exact h

end PL.N1
