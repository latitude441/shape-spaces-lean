/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.BaseFlags
public import Library.SymmetryExactAnyDim.Assembly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The base polytope X of an invariant polytope, with the group and algebraic numbers.
X is the top of the truncated prism over v in dimension d + 1: the vectors with H_top = 0. al_F = the sum over h in G of al0_(h F) after A h, al0_F = a sum of facet forms over the facets that contain F: it is >= 0 on v, 0 exactly on F, and al_(g F)(g y) = al_F(y). H_F = al_F - e(rk F) s with e(i) = eps^i, 0 for facets, eps a small rational. A vector on which all H are >= 0 is in the cone of v by the facets, so it lies over the bottom; by the double description of the truncated prism it is a sum of corners and of bottom vertices, and H_top = 0 removes the bottom vertices. No new truncation argument: the prism in one dimension more gives it.

Notes on the statements. Every invariant polytope with the two hypotheses; no cited theorem.

=== STATEMENTS
* base_ex : The base polytope X of an invariant polytope, with the group and algebraic numbers.
* af_ra : a form with algebraic coefficients at algebraic vectors
-/

/-! # Symmetry exact any dim: base

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Prm PT4.GConv PT4.Mk

open PT4Fin (Eh hom)

open PT4.Pa (RA raI ra_rat)

/-- the vector of a form -/
def vF {m : ℕ} (φ : EV m →ₗ[ℝ] ℝ) : EV m := fun a => φ (Pi.single a 1)

theorem vF_dot {m : ℕ} (φ : EV m →ₗ[ℝ] ℝ) (y : EV m) : vF φ ⬝ᵥ y = φ y := by
  conv_rhs => rw [show y = ∑ i, y i • (Pi.single i 1 : EV m) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

section

variable {G : Type} [Group G] {d : ℕ} (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))

/-- A g on R x R^d -/
def LA (g : G) : Eh d ≃ₗ[ℝ] Eh d := (LinearEquiv.refl ℝ ℝ).prodCongr (A g)

theorem LA_ap (g : G) (y : Eh d) : LA A g y = (y.1, A g y.2) := rfl

theorem LA_mul (g h : G) (y : Eh d) : LA A (g * h) y = LA A g (LA A h y) := by rw [LA_ap, LA_ap, LA_ap, map_mul]; rfl

/-- A g on R^(d+1) -/
def TA (g : G) : EV (d + 1) ≃ₗ[ℝ] EV (d + 1) := (chE d).symm.trans ((LA A g).trans (chE d))

theorem TA_ap (g : G) (y : EV (d + 1)) : TA A g y = Fin.cons (y 0) (A g (Fin.tail y)) := rfl

theorem TA_cons (g : G) (t : ℝ) (p : Fin d → ℝ) : TA A g (Fin.cons t p) = Fin.cons t (A g p) := rfl

theorem TA_0 (g : G) (y : EV (d + 1)) : TA A g y 0 = y 0 := rfl

theorem TA_mul (g h : G) (y : EV (d + 1)) : TA A (g * h) y = TA A g (TA A h y) := by rw [TA_ap, TA_ap, map_mul]; rfl

end

/-- a form with algebraic coefficients at algebraic vectors -/
theorem af_ra {d : ℕ} {f : Dual ℝ (Eh d)} (h : PT4.Dim.AlgForm f) {t : ℝ} {p : Fin d → ℝ} (ht : t ∈ RA) (hp : ∀ k, p k ∈ RA) : f (t, p) ∈ RA := by
  have e : f (t, p) = t * f (1, 0) + ∑ k, p k * f (0, Pi.single k 1) := by
    have : ((t, p) : Eh d) = t • ((1, 0) : Eh d) + ∑ k, p k • ((0, Pi.single k 1) : Eh d) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
        ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_add, map_smul, map_sum]; simp only [map_smul, smul_eq_mul]
  rw [e]
  exact add_mem (mul_mem ht (raI.2 h.1)) (sum_mem fun k _ => mul_mem (hp k) (raI.2 (h.2 k)))

theorem base_ex {D : ℕ} (hD : 1 ≤ D) {V : Type} [Fintype V] {v : V → Fin (D + 1) → ℝ} (hv : PU6.IsPolytope v) (va : ∀ b a, IsAlgebraic ℚ (v b a)) {G : Type} [Group G] [Fintype G]
    (A : G →* ((Fin (D + 1) → ℝ) ≃ₗ[ℝ] (Fin (D + 1) → ℝ))) (Aa : ∀ g k a, IsAlgebraic ℚ (A g (Pi.single k 1) a)) (pm : G →* Equiv.Perm V) (hA : ∀ g b, A g (v b) = v (pm g b))
    (free : ∀ g (f : Flg (hom v) (D + 1)), (∀ i, pm g '' f.1 i = f.1 i) → g = 1) (big : Fintype.card G < Nat.card (Flg (hom v) (D + 1))) :
    ∃ (_ : MulAction G (Fcs (hom v) (D + 1))) (Q : Type) (_ : Fintype Q) (_ : Nontrivial Q) (φ : G × Q ≃ Flg (hom v) (D + 1)) (X : SCmb D (Fcs (hom v) (D + 1)) (G × Q))
      (H : Fcs (hom v) (D + 1) → EV (D + 2)) (u : G × Q → EV (D + 2)),
      SRl X H (Pi.single 0 1) u ∧ (∀ g v i, X.c (sh g v) i = g • X.c v i) ∧ (∀ g n y, H (g • n) ⬝ᵥ TA A g y = H n ⬝ᵥ y) ∧ (∀ n a, IsAlgebraic ℚ (H n a)) ∧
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
  have ff : ∀ (g : Fa), ∃ f : Dual ℝ (Eh (D + 1)), PT4.Dim.AlgForm f ∧ ∀ i, 0 ≤ f (hom v i) ∧ (f (hom v i) = 0 ↔ i ∈ g.1) := fun g =>
    PT4.Dim.alg_facet_form v hv va ((PT4Fin.isFacet_iff _ hv _).2 ⟨(isFace_vf _ _).2 g.2.1, g.2.2⟩)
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
  · refine raI.1 ?_
    have q : ∀ (t : ℝ) (p : Fin (D + 1) → ℝ), t ∈ RA → (∀ k, p k ∈ RA) → ∀ τ, al τ (t, p) ∈ RA := fun t p ht hp τ => by
      rw [ala]
      refine sum_mem fun h _ => ?_
      rw [LA_ap, al0a]
      refine sum_mem fun g _ => ?_
      split_ifs
      · refine af_ra (na g) ht fun k => ?_
        show A h p k ∈ RA
        rw [show p = ∑ i, p i • (Pi.single i 1 : Fin (D + 1) → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
        refine sum_mem fun i _ => ?_
        rw [map_smul]; exact mul_mem (hp i) (raI.2 (Aa h i k))
      · exact zero_mem _
    have sg : ∀ i j : Fin (D + 2), (Pi.single i 1 : EV (D + 2)) j ∈ RA := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    show al τ ((chE (D + 1)).symm (Pi.single a 1)) - e (rk x τ.1) * (Pi.single a 1 : EV (D + 2)) 0 ∈ RA
    refine sub_mem (q _ _ (sg _ _) (fun k => sg _ _) τ) (mul_mem ?_ (sg _ _))
    show ee (D + 1) (ε : ℝ) _ ∈ RA
    unfold ee; split_ifs
    exacts [pow_mem (ra_rat ε) _, zero_mem _]

end PT4.Syd
