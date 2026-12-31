/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Truncation
public import Library.FacesAnyDim.MarkedFacets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A regular family with one table keeps its marked vertices, every dimension.
The number of facets at an unmarked vertex q: the forms at q are independent, and their common zeros are the line of q, so there are n - 1 = D + 1 of them.

Notes on the statements. No condition on the marked faces but (mp), (con), (un) and `Nb` or `G3` at each marked vertex. No cited theorem.

=== STATEMENTS
* fam_cut, ph1, ph2, ph3, fam_top : A regular family with one table keeps its marked vertices, every dimension.
* sumR : The sum of the forms of T, regular
* fac_big : a facet is not inside a pair of vertices
-/

/-! # Two faces meeting: tops

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq

open PT4.Fp (Reg)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv)

open PT4.Jc (TopFam Edg)

abbrev mkd {M W : Type} (e : M → W) : W → Prop := fun w => ∃ m, e m = w

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {M : Type}

structure FamT (E H : Finset (MvPolynomial s ℚ)) (ξ : Basic E H → M → EV n) (BB : Set (Set M)) {W Φ : Type} [Fintype W] [Fintype Φ] (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f w, l y f ⬝ᵥ x y w = 0 ↔ Z f w
  xr : ∀ w k, Reg E H fun y => x y w k
  lr : ∀ f k, Reg E H fun y => l y f k
  inj : Function.Injective e
  ex : ∀ y m, x y (e m) = ξ y m
  mp : Mp Z (mkd e)
  con : ∀ u u', ¬ mkd e u → ¬ mkd e u' → Relation.ReflTransGen (US Z (mkd e)) u u'
  un : ∃ q, ¬ mkd e q
  cl : ∀ B ∈ BB, Cl Z e B

variable {ξ : Basic E H → M → EV n} {BB : Set (Set M)}

section

variable {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV n} {l : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W}

/-- the marked vertices after the cut -/
def eN (Z : Φ → W → Prop) (e : M → W) (T : Set Φ) : M → EW Z (cN Z (mkd e) T) (cO Z (mkd e) T) := fun m => .inl ⟨e m, fun h => h.2 ⟨m, rfl⟩⟩

theorem mkd_new (T : Set Φ) : mkd (eN Z e T) = mk' Z (mkd e) T := by
  funext w; apply propext
  rcases w with a | r
  · exact ⟨fun ⟨m, h⟩ => ⟨m, congrArg (fun z : {w // ¬ cN Z (mkd e) T w} => z.1) (Sum.inl_injective h)⟩, fun ⟨m, h⟩ => ⟨m, congrArg _ (Subtype.ext h)⟩⟩
  · exact ⟨fun ⟨m, h⟩ => (by cases h), fun h => h.elim⟩

/-- the sum of the forms of T, regular -/
theorem sumR (F : FamT E H ξ BB x l Z e) (T : Set Φ) : ∃ a : Basic E H → EV n, (∀ k, Reg E H fun y => a y k) ∧ ∀ y w, 0 ≤ a y ⬝ᵥ x y w ∧ (a y ⬝ᵥ x y w = 0 ↔ On Z T w) := by
  classical
  refine ⟨fun y => ∑ f, if f ∈ T then l y f else 0, fun k => ?_, fun y w => ?_⟩
  · simp only [Finset.sum_apply]
    refine Reg.sum _ fun f => ?_
    by_cases q : f ∈ T
    · simp only [ite_eq_left q]; exact F.lr f k
    · simp only [ite_eq_right q]; exact Reg.zero
  have e : (∑ f, if f ∈ T then l y f else 0) ⬝ᵥ x y w = ∑ f, if f ∈ T then l y f ⬝ᵥ x y w else 0 := by
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
  have t : ∀ f ∈ Finset.univ, 0 ≤ if f ∈ T then l y f ⬝ᵥ x y w else 0 := fun f _ => by split_ifs; exacts [(F.pol y).nn _ _, le_rfl]
  rw [e]
  refine ⟨Finset.sum_nonneg t, (Finset.sum_eq_zero_iff_of_nonneg t).trans ⟨fun k f hf => ?_, fun k f _ => ?_⟩⟩
  · have := k f (Finset.mem_univ f); rw [ite_eq_left hf] at this; exact (F.tab _ _ _).1 this
  · split_ifs with q; exacts [(F.tab _ _ _).2 (k f q), rfl]

theorem fam_cut (y0 : Basic E H) (F : FamT E H ξ BB x l Z e) {T : Set Φ} (Tn : T.Nonempty) (hu : ∃ q, ¬ mkd e q ∧ On Z T q) (nf : ∀ f, ∃ w, Z f w ∧ ¬ On Z T w) [Fintype (EW Z (cN Z (mkd e) T) (cO Z (mkd e) T))] :
    ∃ h : Basic E H → EV n, (∀ y, CutAt (x y) Z T (h y) (cN Z (mkd e) T) (cO Z (mkd e) T)) ∧
      FamT E H ξ BB (fun y => PT4.Fac.ex (x y) Z (h y) (cN Z (mkd e) T) (cO Z (mkd e) T)) (fun y => cm (l y) (h y)) (eT Z (mkd e) T) (eN Z e T) := by
  classical
  obtain ⟨a, ar, ha⟩ := sumR F T
  obtain ⟨Ψ, hΨ⟩ := F.mp T Tn
  obtain ⟨β, βr, hβ⟩ := sumR F Ψ
  have hβ : ∀ y w, 0 ≤ β y ⬝ᵥ x y w ∧ (β y ⬝ᵥ x y w = 0 ↔ On Z T w ∧ mkd e w) := fun y w => ⟨(hβ y w).1, (hβ y w).2.trans ((hΨ w).trans and_comm)⟩
  have dr : ∀ {u : Basic E H → EV n}, (∀ k, Reg E H fun y => u y k) → ∀ w, Reg E H fun y => u y ⬝ᵥ x y w := fun h w => Reg.dot h (F.xr w)
  let q : Basic E H → W → ℝ := fun y w => if On Z T w then 0 else (β y ⬝ᵥ x y w) / (a y ⬝ᵥ x y w)
  have qr : ∀ w, Reg E H fun y => q y w := fun w => by
    by_cases k : On Z T w
    · simp only [q, ite_eq_left k]; exact Reg.zero
    · simp only [q, ite_eq_right k]; exact Reg.div (dr βr w) (dr ar w) fun y k' => k ((ha y w).2.1 k')
  have q0 : ∀ y w, 0 ≤ q y w := fun y w => by simp only [q]; split_ifs; exacts [le_rfl, div_nonneg (hβ y w).1 (ha y w).1]
  let c : Basic E H → ℝ := fun y => 1 + ∑ w, q y w
  have cr : Reg E H c := Reg.one.add (Reg.sum _ qr)
  have c0 : ∀ y, 0 < c y := fun y => by have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => q0 y w; simp only [c]; linarith
  let h : Basic E H → EV n := fun y => a y - (c y)⁻¹ • β y
  have hr : ∀ k, Reg E H fun y => h y k := fun k => (ar k).sub ((Reg.inv cr fun y => (c0 y).ne').mul (βr k))
  have hd : ∀ y w, h y ⬝ᵥ x y w = a y ⬝ᵥ x y w - (c y)⁻¹ * (β y ⬝ᵥ x y w) := fun y w => by simp only [h]; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have p1 : ∀ y w, ¬ On Z T w → 0 < h y ⬝ᵥ x y w := fun y w k => by
    have a0 : 0 < a y ⬝ᵥ x y w := lt_of_le_of_ne (ha y w).1 fun k' => k ((ha y w).2.1 k'.symm)
    have : q y w < c y := by have := Finset.single_le_sum (fun w _ => q0 y w) (Finset.mem_univ w); simp only [c]; linarith
    simp only [q, ite_eq_right k] at this
    rw [div_lt_iff₀ a0] at this
    rw [hd, sub_pos, inv_mul_lt_iff₀ (c0 y)]; exact this
  have p2 : ∀ y w, On Z T w → h y ⬝ᵥ x y w = -((c y)⁻¹ * (β y ⬝ᵥ x y w)) := fun y w k => by rw [hd, (ha y w).2.2 k, zero_sub]
  have C : ∀ y, CutAt (x y) Z T (h y) (cN Z (mkd e) T) (cO Z (mkd e) T) := fun y => by
    have ci := inv_pos.2 (c0 y)
    refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun w => ?_, ?_, nf⟩
    · by_cases k : On Z T w
      · rw [p2 y w k, neg_neg_iff_pos, mul_pos_iff_of_pos_left ci]
        exact ⟨fun h' => ⟨k, fun m => h'.ne' ((hβ y w).2.2 ⟨k, m⟩)⟩, fun h' => lt_of_le_of_ne (hβ y w).1 fun k' => h'.2 ((hβ y w).2.1 k'.symm).2⟩
      · exact iff_of_false (p1 y w k).not_gt fun h' => k h'.1
    · by_cases k : On Z T w
      · rw [p2 y w k, neg_eq_zero, mul_eq_zero, or_iff_right ci.ne']; exact (hβ y w).2
      · exact iff_of_false (p1 y w k).ne' fun h' => k h'.1
    · by_cases m : mkd e w
      · exact ⟨fun k => .inr ⟨k, m⟩, fun k => k.elim (fun k => k.1) fun k => k.1⟩
      · exact ⟨fun k => .inl ⟨k, m⟩, fun k => k.elim (fun k => k.1) fun k => k.1⟩
    · obtain ⟨q, q1, q2⟩ := hu; exact ⟨q, q2, q1⟩
  obtain ⟨q0', m0, t0⟩ := hu
  refine ⟨h, C, fun y => cut_pol' (F.pol y) (F.tab y) (C y), fun y f w => (e_tab (Z := Z) (F.pol y) (F.tab y) (C y).sg f w).2, ?_, ?_, ?_, fun y m => F.ex y m, ?_, ?_, ?_, fun B hB => cl_new (F.cl B hB) fun m => ⟨m, rfl⟩⟩
  · rintro (w | r) k
    · exact F.xr _ _
    · exact ((dr hr _).mul (F.xr _ k)).sub ((dr hr _).mul (F.xr _ k))
  · rintro (_ | f) k
    exacts [hr k, F.lr f k]
  · exact fun a b k => F.inj (congrArg (fun z : {w // ¬ cN Z (mkd e) T w} => z.1) (Sum.inl_injective k))
  · rw [mkd_new]; exact mp_new Tn F.mp
  · rw [mkd_new]; exact con_new (F.pol y0) (F.tab y0) (C y0) (hβ y0) F.con
  · rw [mkd_new]
    obtain ⟨f, -⟩ := (show ∃ f, l y0 f ⬝ᵥ x y0 q0' ≠ 0 by
      by_contra k; push Not at k
      exact (lst_of (F.pol y0) (F.tab y0)).x0 q0' ((lst_of (F.pol y0) (F.tab y0)).pt _ k))
    obtain ⟨w, -, w2⟩ := nf f
    obtain ⟨w', -, a2⟩ := out_edge (F.pol y0) (F.tab y0) (C y0) (q := q0') ⟨t0, m0⟩ w2 ∅ (fun f hf => hf.elim) fun f hf => hf.elim
    exact ⟨.inr ⟨(q0', w'), a2⟩, nmk _⟩

/-- a facet is not inside a pair of vertices -/
theorem fac_big {x : W → EV n} {l : Φ → EV n} (P : Pol x l) (hn : 5 ≤ n) (f : Φ) (a b : W) : ∃ w, l f ⬝ᵥ x w = 0 ∧ w ≠ a ∧ w ≠ b := by
  by_contra k; push Not at k
  let A : EV n →ₗ[ℝ] ℝ × ℝ := (vd (x a)).prod (vd (x b))
  have h1 : LinearMap.ker A ≤ Submodule.span ℝ {l f} := fun ψ hψ => by
    have e1 : x a ⬝ᵥ ψ = 0 := congrArg Prod.fst hψ
    have e2 : x b ⬝ᵥ ψ = 0 := congrArg Prod.snd hψ
    obtain ⟨c, hc⟩ := P.kf f ψ fun w hw => by
      by_cases q : w = a
      · rw [q, dotProduct_comm]; exact e1
      · rw [k w hw q, dotProduct_comm]; exact e2
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have h2 := (Submodule.finrank_mono h1).trans ((finrank_span_le_card ({l f} : Set (EV n))).trans (by simp : _ ≤ 1))
  have h3 := LinearMap.finrank_range_add_finrank_ker A
  have h4 := Submodule.finrank_le (LinearMap.range A)
  rw [Module.finrank_prod, Module.finrank_self] at h4
  rw [Module.finrank_fin_fun] at h3
  omega

end

/-! ## Phase 1 -/
theorem ph1 (y0 : Basic E H) (hn : 5 ≤ n) (S : Finset M) : ∀ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W), FamT E H ξ BB x l Z e →
    (∀ m, Nb Z (mkd e) (e m) ∨ ∀ y, G3 (x y) (l y) Z (mkd e) (e m)) → (∀ m, m ∉ S → ∀ y, G3 (x y) (l y) Z (mkd e) (e m)) →
    ∃ (W : Type) (Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W), FamT E H ξ BB x l Z e ∧ ∀ m y, G3 (x y) (l y) Z (mkd e) (e m) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun W Φ i1 i2 x l Z e F _ h => ⟨W, Φ, i1, i2, x, l, Z, e, F, fun m y => h m (Finset.notMem_empty m) y⟩
  | insert m S hm ih =>
    intro W Φ i1 i2 x l Z e F h1 h2
    rcases h1 m with ⟨q, mq, ed⟩ | g
    swap
    · exact ih W Φ i1 i2 x l Z e F h1 fun m' hm' => by
        by_cases k : m' = m
        · rw [k]; exact g
        · exact h2 m' fun h => (Finset.mem_insert.1 h).elim k hm'
    let T : Set Φ := {f | Z f (e m) ∧ Z f q}
    have on : ∀ w, On Z T w → w = e m ∨ w = q := fun w hw => ed.2 w fun f a b => hw f ⟨a, b⟩
    have nf : ∀ f, ∃ w, Z f w ∧ ¬ On Z T w := fun f => by
      obtain ⟨w, w1, w2, w3⟩ := fac_big (F.pol y0) hn f (e m) q
      exact ⟨w, (F.tab _ _ _).1 w1, fun k => (on w k).elim w2 w3⟩
    have Tn : T.Nonempty := by
      by_contra k
      obtain ⟨f, -⟩ := sepV (F.pol y0) (F.tab y0) ed.1
      obtain ⟨w, -, w2, w3⟩ := fac_big (F.pol y0) hn f (e m) q
      exact (on w fun f hf => (k ⟨f, hf⟩).elim).elim w2 w3
    haveI : Fintype (EW Z (cN Z (mkd e) T) (cO Z (mkd e) T)) := Fintype.ofFinite _
    obtain ⟨h, C, F'⟩ := fam_cut y0 F (T := T) Tn ⟨q, mq, fun f hf => hf.2⟩ nf
    have nn : ∀ m', ¬ cN Z (mkd e) T (e m') := fun m' h => h.2 ⟨m', rfl⟩
    have g3 : ∀ m', (∀ y, G3 (x y) (l y) Z (mkd e) (e m')) → ∀ y, G3 (PT4.Fac.ex (x y) Z (h y) (cN Z (mkd e) T) (cO Z (mkd e) T)) (cm (l y) (h y)) (eT Z (mkd e) T) (mkd (eN Z e T)) (eN Z e T m') := fun m' g y => by
      rw [mkd_new]; exact g3_new (F.pol y) (F.tab y) (C y) (nn m') (g y)
    have gm : ∀ y, G3 (PT4.Fac.ex (x y) Z (h y) (cN Z (mkd e) T) (cO Z (mkd e) T)) (cm (l y) (h y)) (eT Z (mkd e) T) (mkd (eN Z e T)) (eN Z e T m) := fun y => by
      rw [mkd_new]; exact g3_edge (F.pol y) (F.tab y) (fun f => Iff.rfl) (C y) ⟨m, rfl⟩ mq ed (nn m)
    refine ih _ _ _ _ _ _ _ _ F' (fun m' => ?_) fun m' hm' => ?_
    · by_cases k : m' = m
      · rw [k]; exact .inr gm
      rcases h1 m' with ⟨q', a, b⟩ | g
      · refine .inl ?_
        rw [mkd_new]
        refine nb_new (nn m') a b (.inl fun k' => ?_)
        rcases on _ k' with r | r
        exacts [k (F.inj r), mq ⟨m', r⟩]
      · exact .inr (g3 m' g)
    · by_cases k : m' = m
      · rw [k]; exact gm
      · exact g3 m' (h2 m' fun h => (Finset.mem_insert.1 h).elim k hm')

/-! ## Phase 2 -/
theorem ph2 (y0 : Basic E H) (k N : ℕ) : ∀ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W), FamT E H ξ BB x l Z e →
    (∀ m y, G3 (x y) (l y) Z (mkd e) (e m)) → (∀ Ψ, Bad (l y0) Z (mkd e) Ψ → k ≤ cd (l y0) Ψ) → Nat.card {Ψ // Bad (l y0) Z (mkd e) Ψ ∧ cd (l y0) Ψ = k} ≤ N →
    ∃ (W : Type) (Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W), FamT E H ξ BB x l Z e ∧ (∀ m y, G3 (x y) (l y) Z (mkd e) (e m)) ∧ ∀ Ψ, Bad (l y0) Z (mkd e) Ψ → k + 1 ≤ cd (l y0) Ψ := by
  classical
  induction N with
  | zero =>
    intro W Φ i1 i2 x l Z e F g h1 h2
    refine ⟨W, Φ, i1, i2, x, l, Z, e, F, g, fun Ψ hΨ => lt_of_le_of_ne (h1 Ψ hΨ) fun q => ?_⟩
    have : Nonempty {Ψ // Bad (l y0) Z (mkd e) Ψ ∧ cd (l y0) Ψ = k} := ⟨⟨Ψ, hΨ, q.symm⟩⟩
    exact absurd (Nat.card_pos (α := {Ψ // Bad (l y0) Z (mkd e) Ψ ∧ cd (l y0) Ψ = k})) (by omega)
  | succ N ih =>
    intro W Φ i1 i2 x l Z e F g h1 h2
    by_cases q : ∃ T, Bad (l y0) Z (mkd e) T ∧ cd (l y0) T = k
    swap
    · push Not at q
      exact ⟨W, Φ, i1, i2, x, l, Z, e, F, g, fun Ψ hΨ => lt_of_le_of_ne (h1 Ψ hΨ) (q Ψ hΨ).symm⟩
    obtain ⟨T, hT, hk⟩ := q
    haveI : Fintype (EW Z (cN Z (mkd e) T) (cO Z (mkd e) T)) := Fintype.ofFinite _
    obtain ⟨h, C, F'⟩ := fam_cut y0 F (T := T) (by
      by_contra k
      rw [Set.not_nonempty_iff_eq_empty] at k
      haveI : IsEmpty T := by rw [k]; infer_instance
      exact hT.2.2 linearIndependent_empty_type) hT.2.1 (bad_nf (F.pol y0) (F.tab y0) hT)
    have B := fun Ψ' (hb : Bad (cm (l y0) (h y0)) (eT Z (mkd e) T) (mkd (eN Z e T)) Ψ') => bad_new (F.pol y0) (F.tab y0) (C y0) (by rw [← mkd_new]; exact hb)
    refine ih _ _ _ _ _ _ _ _ F' (fun m y => ?_) (fun Ψ' hb => ?_) ?_
    · rw [mkd_new]; exact g3_new (F.pol y) (F.tab y) (C y) _ (g m y)
    · obtain ⟨b, ⟨-, -, c⟩ | c⟩ := B Ψ' hb
      · rw [c]; exact h1 _ b
      · exact (h1 _ b).trans c.le
    · have on : ∀ Ψ' (hb : Bad (cm (l y0) (h y0)) (eT Z (mkd e) T) (mkd (eN Z e T)) Ψ'), cd (cm (l y0) (h y0)) Ψ' = k → none ∉ Ψ' ∧ some ⁻¹' Ψ' ≠ T ∧ cd (l y0) (some ⁻¹' Ψ') = k := fun Ψ' hb hk' => by
        obtain ⟨b, ⟨a1, a2, c⟩ | c⟩ := B Ψ' hb
        · exact ⟨a1, a2, by rw [← c]; exact hk'⟩
        · have := h1 _ b; omega
      have : Nat.card {Ψ' // Bad (cm (l y0) (h y0)) (eT Z (mkd e) T) (mkd (eN Z e T)) Ψ' ∧ cd (cm (l y0) (h y0)) Ψ' = k} < Nat.card {Ψ // Bad (l y0) Z (mkd e) Ψ ∧ cd (l y0) Ψ = k} := by
        let X := {Ψ // Bad (l y0) Z (mkd e) Ψ ∧ cd (l y0) Ψ = k}
        refine (Nat.card_le_card_of_injective (β := {b : X // b ≠ ⟨T, hT, hk⟩}) (fun a => ⟨⟨some ⁻¹' a.1, (B _ a.2.1).1, (on _ a.2.1 a.2.2).2.2⟩, fun q => (on _ a.2.1 a.2.2).2.1 (congrArg (fun z : X => z.1) q)⟩) fun a b q => Subtype.ext ?_).trans_lt ?_
        · have q : some ⁻¹' a.1 = some ⁻¹' b.1 := congrArg (fun z : {b : X // b ≠ ⟨T, hT, hk⟩} => z.1.1) q
          ext o; rcases o with _ | f
          · exact iff_of_false (on _ a.2.1 a.2.2).1 (on _ b.2.1 b.2.2).1
          · exact Set.ext_iff.1 q f
        · haveI : Fintype X := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_lt (x := (⟨T, hT, hk⟩ : X)) fun q => q rfl
      omega

theorem ph3 (y0 : Basic E H) {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV n} {l : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : M → W} (F : FamT E H ξ BB x l Z e) (g : ∀ m y, G3 (x y) (l y) Z (mkd e) (e m)) (k : ℕ) :
    ∃ (W : Type) (Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : M → W), FamT E H ξ BB x l Z e ∧ (∀ m y, G3 (x y) (l y) Z (mkd e) (e m)) ∧ ∀ Ψ, Bad (l y0) Z (mkd e) Ψ → k ≤ cd (l y0) Ψ := by
  induction k with
  | zero => exact ⟨W, Φ, _, _, x, l, Z, e, F, g, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨W, Φ, i1, i2, x, l, Z, e, F, g, h⟩ := ih
    exact ph2 y0 k _ W Φ i1 i2 x l Z e F g h le_rfl

export PT4.NocE (card_li)

variable {D : ℕ} {ζ : Basic E H → M → EV (D + 2)}

/-- **THE TRUNCATION, EVERY DIMENSION** -/
theorem fam_top [Fintype M] [Nonempty M] (y0 : Basic E H) (hD : 3 ≤ D) {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : M → W} (F : FamT E H ζ BB x l Z e)
    (g : ∀ m, Nb Z (mkd e) (e m) ∨ ∀ y, G3 (x y) (l y) Z (mkd e) (e m)) :
    ∃ (G Φ : Type) (_ : Fintype G) (_ : Fintype Φ) (X : Basic E H → M ⊕ G → EV (D + 2)) (L : Basic E H → Φ → EV (D + 2)) (Z : Φ → M ⊕ G → Prop), TopFam E H X L Z ∧ (∀ y m, X y (.inl m) = ζ y m) ∧
      ∀ B ∈ BB, ∀ v, (∀ f, (∀ b ∈ B, Z f (.inl b)) → Z f v) → v ∈ Sum.inl '' B := by
  classical
  obtain ⟨W1, Φ1, i1, i2, x1, l1, Z1, e1, F1, g1⟩ := ph1 y0 (by omega) Finset.univ W Φ _ _ x l Z e F g fun m h => (h (Finset.mem_univ m)).elim
  obtain ⟨W, Φ, i1, i2, x, l, Z, e, F, g, h⟩ := ph3 y0 F1 g1 (D + 3)
  have nb : ∀ Ψ, ¬ Bad (l y0) Z (mkd e) Ψ := fun Ψ hΨ => by
    have a := h Ψ hΨ
    have b : cd (l y0) Ψ ≤ D + 2 := (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
    omega
  let ε : M ⊕ {w // ¬ mkd e w} ≃ W := (Equiv.sumCongr (Equiv.ofInjective e F.inj) (Equiv.refl _)).trans (Equiv.sumCompl fun w => w ∈ Set.range e)
  have e1 : ∀ m, ε (.inl m) = e m := fun m => rfl
  have e2 : ∀ g, ε (.inr g) = g.1 := fun g => rfl
  have ed : ∀ a b, Ed Z a.1 b.1 → Edg (fun f v => Z f (ε v)) a b := fun a b k => ⟨fun q => k.1 (congrArg _ q), fun u hu => by
    rcases k.2 (ε u) hu with q | q
    · exact .inl (ε.injective q)
    · exact .inr (ε.injective q)⟩
  have con : ∀ a b : {w // ¬ mkd e w}, Relation.ReflTransGen (Edg fun f v => Z f (ε v)) a b := fun a b => by
    have : ∀ w, Relation.ReflTransGen (US Z (mkd e)) a.1 w → ∀ hw, Relation.ReflTransGen (Edg fun f v => Z f (ε v)) a ⟨w, hw⟩ := fun w p => by
      induction p with
      | refl => exact fun _ => .refl
      | tail _ s ih => exact fun hw => (ih s.1).tail (ed ⟨_, s.1⟩ ⟨_, hw⟩ s.2.2)
    exact this b.1 (F.con _ _ a.2 b.2) b.2
  refine ⟨{w // ¬ mkd e w}, Φ, inferInstance, i2, fun y v => x y (ε v), l, fun f v => Z f (ε v), ⟨fun y => PT4.Dma.pol_rn (F.pol y) ε (Equiv.refl Φ), fun y f v => F.tab y f _, fun v => F.xr _, F.lr, fun q => ?_, ⟨con, ?_⟩, fun y a z hz => ?_⟩, fun y m => F.ex y m, fun B hB v hv => ?_⟩
  · have := nb {f | Z f q.1}
    have li : LinearIndependent ℝ fun f : {f | Z f q.1} => l y0 f.1 := by
      by_contra k
      exact this ⟨fun g hg => hg q.1 fun f hf => hf, ⟨q.1, q.2, fun f hf => hf⟩, k⟩
    have := card_li (F.pol y0) (F.tab y0) q.1 li
    show Nat.card {f // Z f q.1} = D + 1
    omega
  · obtain ⟨q, hq⟩ := F.un
    let m : M := Classical.arbitrary M
    obtain ⟨q', h1, h2⟩ : ∃ q', ¬ mkd e q' ∧ q' ≠ q := by
      by_contra k; push Not at k
      obtain ⟨c, hc⟩ := g m y0 (x y0 q) fun f _ ⟨q', a, b⟩ => (F.tab _ _ _).2 (k q' (fun m hm => a ⟨m, hm⟩) ▸ b)
      exact hq ⟨m, ((F.pol y0).iv _ _ c hc).symm⟩
    rcases (con ⟨q', h1⟩ ⟨q, hq⟩).cases_head with k | ⟨g, k, -⟩
    · exact (h2 (congrArg Subtype.val k)).elim
    · exact ⟨_, _, k⟩
  · exact g a y z fun f hf ⟨q, q1, q2⟩ => hz f hf ⟨⟨q, q1⟩, q2⟩
  · obtain ⟨b, b1, b2⟩ := F.cl B hB (ε v) hv
    exact ⟨b, b1, (ε.injective (b2.trans (e1 b).symm)).symm⟩

end PT4.Fac
