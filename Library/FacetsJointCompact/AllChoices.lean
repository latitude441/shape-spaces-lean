/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointCompact.RoadDefs
public import Library.TwoFacetsJoint.CornerChange

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Parts of the exact theorem for m marked facets.
`mM_li`: l_j is 0 on the frame of the facet j and -l_j(p) < 0 on c_j - p; the frame is independent (`frm_li`). `A_ex`: the vectors of the facet j are in the kernel of sigma, which has the dimension 4 and the base (M_j0); the coefficients are G^-1 (M_j0 . M_j) with the Gram matrix G. `wm_col`: from c_i - p = t (c_j - p) the form l_i gives (t - 1) l_i(p) = t l_i(c_j) > 0, so t > 1, and l_j gives 1/t > 1. `null_pull`: put the homotopy h into the matrices.

Notes on the statements. The definitions are imported and not changed. No cited theorem.

=== STATEMENTS
* AllFr, real_all, real_fac, real_sys, mM_li, A_uniq, A_ex, wm_det, wm_one, wm_col, null_pull : Parts of the exact theorem for m marked facets.
-/

/-! # Facets joint compact: all choices

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.JqE

export PT4.Jl (Fc)

end PT4.JqE

open Matrix unitInterval Module

set_option linter.unusedSectionVars false

namespace PT4.JqE

open PT4.GConv (Vf rk vf_univ face_rk_lt isFace_vf vf_empty rk_univ)

open PT4.Au (Fl)

open PT4.Jc

open PT4.Jl hiding frm_li

open PT4.Dm PT4.Fp PT4.Jf PT4.Mf PT4.Jk

open PT4.Ari (Basic)

open PT4Fin (Eh hom)

/-- the matrices of the joint frame map in the frame of the facet j0 -/
def RelA {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j0 : J) (A : J → S → M4) : Prop :=
  ∀ y j n, mM (fun j => l j y) (g y) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (g y) a b c d j0 i

/-- THE CONDITION FOR ALL CHOICES of the forms and of the corners -/
def AllFr {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] (j0 : J) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∀ (l : J → S → EV 5) (a b c d : ∀ j, V j) (B B' : ∀ j, Ft (L j)), (∀ j i, Continuous fun y => l j y i) → (∀ y, PosM (g y) fun j => l j y) →
    (∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) → ∃ A : J → S → M4, RelA l g a b c d j0 A ∧ NullW j0 {f : I × S → ℝ | Continuous f} A

/-! ## The class of the continuous functions -/
theorem ct_kcls (S : Type) [TopologicalSpace S] : KCls {f : I × S → ℝ | Continuous f} where
  cls := PT4.Jl.cont_cls _
  tm := continuous_subtype_val.comp continuous_fst
  sy _ h := Continuous.comp h ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  a0 _ h := Continuous.comp h (continuous_const.prodMk continuous_snd)
  r0 _ h := Continuous.comp h (((show Continuous ph0 from Continuous.subtype_mk (by fun_prop) _).comp continuous_fst).prodMk continuous_snd)
  r1 _ h := Continuous.comp h (((show Continuous ph1 from Continuous.subtype_mk (by fun_prop) _).comp continuous_fst).prodMk continuous_snd)

/-! ## A realized family consists of 3-polytopes, and its members occur -/
theorem fc_tr {V : Type} {g h : V → EV 5} {T : EV 5 ≃ₗ[ℝ] EV 5} {k : V → ℝ} (e : ∀ v, 0 < k v ∧ T (h v) = k v • g v) {Z : Set V} (F : Fc h Z) : Fc g Z := by
  obtain ⟨q, h1, h2⟩ := F
  let l : EV 5 := (dotProductEquiv ℝ (Fin 5)).symm ((vd q).comp T.symm.toLinearMap)
  have hl : ∀ z, l ⬝ᵥ T z = q ⬝ᵥ z := fun z => by
    refine (congrArg (fun φ : Dual ℝ (EV 5) => φ (T z)) ((dotProductEquiv ℝ (Fin 5)).apply_symm_apply ((vd q).comp T.symm.toLinearMap))).trans ?_
    show q ⬝ᵥ T.symm (T z) = _
    rw [LinearEquiv.symm_apply_apply]
  have hv : ∀ v, k v * (l ⬝ᵥ g v) = q ⬝ᵥ h v := fun v => by rw [← hl, (e v).2, dotProduct_smul, smul_eq_mul]
  refine ⟨l, fun v hz => ?_, fun v hz => ?_⟩
  · have := hv v; rw [h1 v hz] at this; exact (mul_eq_zero.1 this).resolve_left (e v).1.ne'
  · have := h2 v hz; rw [← hv] at this; exact (pos_iff_pos_of_mul_pos this).1 (e v).1

theorem fac_tr {V : Type} {L : Set (Set V)} {g h : V → EV 5} {T : EV 5 ≃ₗ[ℝ] EV 5} {k : V → ℝ} (e : ∀ v, 0 < k v ∧ T (h v) = k v • g v) (K : Fac3 L h) : Fac3 L g := by
  have e' : ∀ v, 0 < (k v)⁻¹ ∧ T.symm (g v) = (k v)⁻¹ • h v := fun v => ⟨inv_pos.2 (e v).1, by rw [LinearEquiv.symm_apply_eq, map_smul, (e v).2, smul_smul, inv_mul_cancel₀ (e v).1.ne', one_smul]⟩
  refine ⟨?_, fc_tr e K.pt, fun v => fc_tr e (K.vt v), fun Z => ⟨fun h => (K.ls Z).1 (fc_tr e' h), fun h => fc_tr e ((K.ls Z).2 h)⟩⟩
  have s : Submodule.span ℝ (Set.range g) = (Submodule.span ℝ (Set.range h)).map T.toLinearMap := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    · rintro _ ⟨v, rfl⟩
      refine ⟨(k v)⁻¹ • h v, Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩), ?_⟩
      show T _ = _
      rw [map_smul, (e v).2, smul_smul, inv_mul_cancel₀ (e v).1.ne', one_smul]
    · rintro _ ⟨v, rfl⟩
      show T (h v) ∈ Submodule.span ℝ (Set.range g)
      rw [(e v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  rw [s, ← K.rk]; exact LinearEquiv.finrank_map_eq T _

section real

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5}

/-- the members of a realized family are 3-polytopes with the lists L -/
theorem real_fac (J2 : 2 ≤ Fintype.card J) (R : RealizedM E H L g) (y : Basic E H) (j : J) : Fac3 (L j) (g y j) := by
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩ := R
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨Θ, -, t1, t2⟩ := q7 y
  have t := t2 ⟨Q y, q2 y, q3 y y⟩
  rw [(t1 ⟨Q y, q2 y, q3 y y⟩ y).2 (PT4.G.proj_refl _)] at t
  obtain ⟨T, k, a⟩ := t
  refine fac_tr (T := Jh.trans T) (k := k j) (h := fun v => ve (Q y (e j v))) (fun v => ⟨(a j v).1, ?_⟩)
    (fac_ve (q2 _) (i1 j) (i1 i) (i2 j i hi.symm) (q4 _ j) (q4 _ i) (fun Z => (fc_im (i1 j) (q4 y j).1 Z).trans (q5 _ j Z)) fun Z => (fc_im (i1 i) (q4 y i).1 Z).trans (q5 _ i Z)).1
  rw [LinearEquiv.trans_apply]; show T (Jh (ve _)) = _; rw [Jh_ve]; exact (a j v).2

/-- the members of a realized family occur -/
theorem real_sys (R : RealizedM E H L g) (y : Basic E H) : IsSysM (g y) := by
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩ := R
  obtain ⟨Θ, -, t1, t2⟩ := q7 y
  have t := t2 ⟨Q y, q2 y, q3 y y⟩
  rw [(t1 ⟨Q y, q2 y, q3 y y⟩ y).2 (PT4.G.proj_refl _)] at t
  exact ⟨U, fU, Q y, e, q2 y, i1, i2, q4 y, t⟩

end real

/-- **REALIZED IMPLIES THE CONDITION FOR ALL CHOICES**, every S -/
theorem real_all {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (hne : (Basic E H).Nonempty) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J)
    (gr : ∀ j v a, Continuous fun y => g y j v a) (R : RealizedM E H L g) (j0 : J) : AllFr j0 L g := by
  classical
  intro lg ca cb' cc cd B B' lc lp C
  have K := real_fac J2 R
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩ := R
  have : Nonempty (Basic E1 H1) := ⟨θ.symm ⟨_, hne.some_mem⟩⟩
  have jo : ∀ y, JointM (g y) (Q y) e := fun y => by
    obtain ⟨Θ, -, t1, t2⟩ := q7 y
    let w : PT4.G.Real (Q y) := ⟨Q y, q2 y, q3 y y⟩
    have := t2 w
    rwa [(t1 w y).2 (PT4.G.proj_refl _)] at this
  -- everything over the model
  let S1 := Basic E1 H1
  let F : Set (S1 → ℝ) := {f | Continuous f}
  have hF : FunCls F := PT4.Jl.cont_cls _
  let x : S1 → ∀ j, V j → EV 5 := fun y j v => ve (Q (θ y) (e j v))
  have jT : ∀ y : S1, ∃ (T : EV 5 ≃ₗ[ℝ] EV 5) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (x y j v) = k j v • g (θ y) j v := fun y => by
    obtain ⟨T, k, a⟩ := jo (θ y)
    exact ⟨Jh.trans T, k, fun j v => ⟨(a j v).1, by rw [LinearEquiv.trans_apply]; show T (Jh (ve _)) = _; rw [Jh_ve]; exact (a j v).2⟩⟩
  choose T k hT using jT
  have k0 := fun y j v => (hT y j v).1
  have eT := fun y j v => (hT y j v).2
  have fF : ∀ y j, PU6.IsFace (Q y) (Set.range (e j)) := fun y j => (q4 y j).1
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => by
    have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
    exact exists_ne j
  have Kh : ∀ y j, Fac3 (L j) (x y j) := fun y j => by
    obtain ⟨i, hi⟩ := oth j
    exact (fac_ve (q2 _) (i1 j) (i1 i) (i2 j i hi.symm) (q4 _ j) (q4 _ i) (fun Z => (fc_im (i1 j) (fF _ j) Z).trans (q5 _ j Z)) fun Z => (fc_im (i1 i) (fF _ i) Z).trans (q5 _ i Z)).1
  have xr : ∀ u, CV F fun y => ve (Q (θ y) u) := fun u i => by
    fin_cases i
    exacts [cls_one hF, (reg_cont (q1 u 0)), (reg_cont (q1 u 1)), (reg_cont (q1 u 2)), (reg_cont (q1 u 3))]
  have gr' : ∀ j v, CV F fun y => g (θ y) j v := fun j v a => (gr j v a).comp θ.continuous
  -- the forms
  have Px : ∀ y, ∃ l, PosM (x y) l := fun y => by
    choose n n1 n2 using fun j => vf_dot.1 ((vf_ve _ _).2 (fF (θ y) j))
    exact ⟨n, fun j v => n1 j _ ⟨v, rfl⟩, fun i j ij v => n2 i _ fun ⟨v', q⟩ => i2 i j ij v' v q⟩
  let y0 : S1 := Classical.arbitrary _
  have ne : ∀ j, Nonempty (V j) := fun j => fac_ne' (Kh y0 j)
  let l : J → S1 → EV 5 := fun j y => lg j (θ y)
  have l1 : ∀ j, CV F (l j) := fun j i => (lc j i).comp θ.continuous
  have l2 : ∀ y, PosM (g (θ y)) fun j => l j y := fun y => lp (θ y)
  obtain ⟨m, m1, m2⟩ := forms_cls hF J2 (fun j v => xr (e j v)) Kh Px ne
  have P2 : ∀ {h : ∀ j, V j → EV 5} {l} (_ : PosM h l) i j, i ≠ j → Pos2 (h j) (h i) (l i) (l j) := fun P i j h => ⟨P.p i j h, P.z j, P.z i, P.p j i h.symm⟩
  have hβ : ∀ j y, ∃ β : ℝ, 0 < β ∧ ∀ z, l j y ⬝ᵥ T y z = β * (m j y ⬝ᵥ z) := fun j y => by
    obtain ⟨i, hi⟩ := oth j
    let v1 := Classical.arbitrary (V i)
    let n : EV 5 := (dotProductEquiv ℝ (Fin 5)).symm ((vd (l j y)).comp (T y).toLinearMap)
    have hn : ∀ z, n ⬝ᵥ z = l j y ⬝ᵥ T y z := fun z => congrArg (fun φ : Dual ℝ (EV 5) => φ z) ((dotProductEquiv ℝ (Fin 5)).apply_symm_apply ((vd (l j y)).comp (T y).toLinearMap))
    obtain ⟨β, hb⟩ := dot_mult (Kh y j) (P2 (m2 y) _ _ hi) v1 (n := n) fun v => by rw [hn, eT, dotProduct_smul, (l2 y).z, smul_zero]
    refine ⟨β, ?_, fun z => by rw [← hn, hb]⟩
    have h1 : 0 < l j y ⬝ᵥ T y (x y i v1) := by rw [eT, dotProduct_smul]; exact mul_pos (k0 y i v1) ((l2 y).p j i hi.symm v1)
    rw [← hn, hb] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 ((m2 y).p j i hi.symm v1)
  choose β b0 hb using hβ
  have hc : ∀ j, ∃ c ∈ F, ∀ y, β j y = c y * β j0 y := fun j => by
    by_cases h : j = j0
    · subst h; exact ⟨fun _ => 1, cls_one hF, fun y => (one_mul _).symm⟩
    · exact quot_cls (T := fun y => (T y).toLinearMap) hF (gr' j0) (gr' j) (fun v => xr (e j0 v)) (fun v => xr (e j v)) (fun y => K _ j0) (fun y => K _ j) (fun y => Kh y j0) (fun y => Kh y j) (l1 j) (l1 j0) (m1 j) (m1 j0) (fun y => P2 (l2 y) _ _ h) (fun y => P2 (m2 y) _ _ h) (fun y => k0 y j0) (fun y => k0 y j) (fun y => eT y j0) (fun y => eT y j) (b0 j0) (b0 j) (hb j0) (hb j)
  choose c cF cb using hc
  have c0 : ∀ j y, 0 < c j y := fun j y => (pos_iff_pos_of_mul_pos (cb j y ▸ b0 j y)).2 (b0 j0 y)
  let m' : J → S1 → EV 5 := fun j y => c j y • m j y
  have m1' : ∀ j, CV F (m' j) := fun j => CV.smul hF (cF j) (m1 j)
  have m2' : ∀ y, PosM (x y) fun j => m' j y := fun y => ⟨fun j v => by show (c j y • m j y) ⬝ᵥ _ = 0; rw [smul_dotProduct, (m2 y).z, smul_zero], fun i j ij v => by show 0 < (c i y • m i y) ⬝ᵥ _; rw [smul_dotProduct]; exact mul_pos (c0 i y) ((m2 y).p i j ij v)⟩
  have hb' : ∀ y j z, l j y ⬝ᵥ T y z = β j0 y * (m' j y ⬝ᵥ z) := fun y j z => by
    show _ = _ * ((c j y • m j y) ⬝ᵥ z)
    rw [hb, cb, smul_dotProduct, smul_eq_mul]; ring
  obtain ⟨A, A1, A2⟩ := joint_null (S := S1) (G := {f : I × S1 → ℝ | Continuous f}) (ct_kcls _) (Q := fun y => Q (θ y)) (fun u i => (xr u i : Continuous _).comp continuous_snd) (fun y => q2 _) (fun y y' => q3 _ _) i1 i2 (fun y => fF _) Kh J2 j0 (l := m') (fun j i => (m1' j i : Continuous _).comp continuous_snd) m2' C
  have sp : ∀ y j v, sgm (fun j => m' j y) ⬝ᵥ x y j v ≠ 0 := fun y j v => by
    obtain ⟨i, hi⟩ := oth j
    unfold sgm; rw [sum_dotProduct]
    refine (Finset.sum_pos' (fun i' _ => ?_) ⟨i, Finset.mem_univ _, (m2' y).p i j hi v⟩).ne'
    by_cases h : i' = j
    · subst h; exact ((m2' y).z i' v).ge
    · exact ((m2' y).p i' j h v).le
  have A3 : ∀ y j n, mM (fun j => l j y) (g (θ y)) ca cb' cc cd j n = ∑ i, A j y i n • mM (fun j => l j y) (g (θ y)) ca cb' cc cd j0 i := fun y j n => by
    have tr := mM_lin (T := (T y).toLinearMap) (b0 j0 y).ne' (hb' y) (k0 y) (eT y) (sp y) ca cb' cc cd
    have := congrArg (T y).toLinearMap (A1 y j n)
    rw [map_sum] at this
    simp only [map_smul] at this
    rw [show (T y).toLinearMap (mM (fun j => m' j y) (fun j v => ve (Q (θ y) (e j v))) ca cb' cc cd j n) = _ from tr j n] at this
    refine smul_right_injective _ (b0 j0 y).ne' ?_
    refine this.trans ?_
    beta_reduce
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (T y).toLinearMap (mM (fun j => m' j y) (fun j v => ve (Q (θ y) (e j v))) ca cb' cc cd j0 i) = _ from tr j0 i, smul_comm]
  -- the pull back
  obtain ⟨Kc, Ho, n1, n2, n3, n4, n5, n6⟩ := A2
  refine ⟨fun j y => A j (θ.symm y), fun y j n => ?_, Kc, fun j z => Ho j (z.1, θ.symm z.2), fun j a b => (n1 j a b : Continuous _).comp (continuous_fst.prodMk (θ.symm.continuous.comp continuous_snd)), fun j z => n2 j _, fun z => n3 _, fun z => n4 _, fun j y => n5 j _, fun j y => n6 j _⟩
  have := A3 (θ.symm y) j n; simp only [l, θ.apply_symm_apply] at this; exact this

section pt

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : ∀ j, V j → EV 5} {l : J → EV 5} {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)}

theorem sg_pos (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (j : J) (v : V j) : 0 < sgm l ⬝ᵥ g j v := by
  classical
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨i, hi⟩ := exists_ne j
  unfold sgm; rw [sum_dotProduct]
  refine Finset.sum_pos' (fun i' _ => ?_) ⟨i, Finset.mem_univ _, P.p i j hi v⟩
  by_cases h : i' = j
  · subst h; exact (P.z i' v).ge
  · exact (P.p i' j h v).le

theorem nr_z (P : PosM g l) (j : J) (v : V j) : l j ⬝ᵥ nr (sgm l) (g j) v = 0 := by unfold nr; rw [dotProduct_smul, P.z, smul_zero]

theorem nr_o (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (j : J) (v : V j) : sgm l ⬝ᵥ nr (sgm l) (g j) v = 1 := by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (sg_pos J2 P j v).ne']

theorem ct_z (P : PosM g l) (j : J) : l j ⬝ᵥ ctr l g j = 0 := by
  unfold ctr; rw [dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun v _ => nr_z P j v, smul_zero]

theorem ct_p (J2 : 2 ≤ Fintype.card J) (P : PosM g l) {i j : J} (h : i ≠ j) (w : V j) : 0 < l i ⬝ᵥ ctr l g j := by
  have : Nonempty (V j) := ⟨w⟩
  unfold ctr; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) (Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty)
  unfold nr; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (sg_pos J2 P j v)) (P.p i j h v)

theorem ct_o (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (j : J) (w : V j) : sgm l ⬝ᵥ ctr l g j = 1 := by
  have : Nonempty (V j) := ⟨w⟩
  have h : (Fintype.card (V j) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold ctr; rw [dotProduct_smul, dotProduct_sum, Finset.sum_congr rfl fun v _ => nr_o J2 P j v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ h]

theorem p_p (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (w : ∀ j, V j) (i : J) : 0 < l i ⬝ᵥ pM l g := by
  classical
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  obtain ⟨j, hj⟩ := exists_ne i
  unfold pM; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine mul_pos (inv_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card J))) (Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, ct_p J2 P hj.symm (w j)⟩)
  by_cases h : i = k
  · subst h; exact (ct_z P i).ge
  · exact (ct_p J2 P h (w k)).le

theorem p_o (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (w : ∀ j, V j) : sgm l ⬝ᵥ pM l g = 1 := by
  have h : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card J ≠ 0)
  unfold pM; rw [dotProduct_smul, dotProduct_sum, Finset.sum_congr rfl fun j _ => ct_o J2 P j (w j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ h]

theorem mM_sg (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (j : J) (n : Fin 4) : sgm l ⬝ᵥ mM l g a b c d j n = 0 := by
  refine Fin.cases ?_ (fun n => ?_) n
  · show sgm l ⬝ᵥ (ctr l g j - pM l g) = 0; rw [dotProduct_sub, ct_o J2 P j (a j), p_o J2 P a, sub_self]
  · show sgm l ⬝ᵥ Jl.frm (sgm l) (g j) _ _ _ _ n = 0
    fin_cases n <;> simp [Jl.frm, dotProduct_sub, nr_o J2 P]

/-- the four vectors of a facet are independent -/
theorem mM_li (J2 : 2 ≤ Fintype.card J) (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) (j : J) : LinearIndependent ℝ (mM l g a b c d j) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz
  rw [Fin.sum_univ_succ] at hz
  have f0 : ∀ n : Fin 3, l j ⬝ᵥ mM l g a b c d j n.succ = 0 := fun n => by
    show l j ⬝ᵥ Jl.frm (sgm l) (g j) _ _ _ _ n = 0
    fin_cases n <;> simp [Jl.frm, dotProduct_sub, nr_z P]
  have z0 : z 0 = 0 := by
    have := congrArg (l j ⬝ᵥ ·) hz
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, f0, mul_zero, Finset.sum_const_zero, add_zero, dotProduct_zero, smul_eq_mul] at this
    rw [show mM l g a b c d j 0 = ctr l g j - pM l g from rfl, dotProduct_sub, ct_z P, zero_sub] at this
    exact (mul_eq_zero.1 this).resolve_right (neg_ne_zero.2 (p_p J2 P a j).ne')
  rw [z0, zero_smul, zero_add] at hz
  have li := Fintype.linearIndependent_iff.1 (Jl.frm_li (K j) (sg_pos J2 P j) (C j)) (fun n => z n.succ) hz
  exact Fin.cases z0 li

theorem mM_ne (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (w : ∀ j, V j) {i j : J} (ij : i ≠ j) {t : ℝ} (t0 : 0 < t) : ctr l g i - pM l g ≠ t • (ctr l g j - pM l g) := fun h => by
  have h1 := congrArg (l i ⬝ᵥ ·) h
  have h2 := congrArg (l j ⬝ᵥ ·) h
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, ct_z P] at h1 h2
  have a1 := p_p J2 P w i; have a2 := p_p J2 P w j
  have b1 := ct_p J2 P ij (w j); have b2 := ct_p J2 P ij.symm (w i)
  have t1 : 1 < t := by
    by_contra q; push Not at q
    have := mul_pos t0 b1; nlinarith
  nlinarith

/-- the Gram matrix of the base facet, and the coefficients -/
noncomputable def cf (M N : Fin 4 → EV 5) : M4 := (of fun i k => M i ⬝ᵥ M k)⁻¹ * of fun i n => M i ⬝ᵥ N n

theorem gram_det {M : Fin 4 → EV 5} (h : LinearIndependent ℝ M) : (of fun i k => M i ⬝ᵥ M k : M4).det ≠ 0 := fun q => by
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have e : (∑ k, v k • M k) ⬝ᵥ (∑ k, v k • M k) = 0 := by
    nth_rewrite 1 [Finset.sum_congr rfl fun k _ => rfl]
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hv i
    rw [smul_dotProduct, dotProduct_sum]
    simp only [mulVec, dotProduct_smul, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [show ∑ k, v k * (M i ⬝ᵥ M k) = 0 from by rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _, mul_zero]
  exact v0 (funext fun k => Fintype.linearIndependent_iff.1 h v (dotProduct_self_eq_zero.1 e) k)

theorem cf_rel {M N : Fin 4 → EV 5} (h : LinearIndependent ℝ M) {n : Fin 4} (hn : N n ∈ Submodule.span ℝ (Set.range M)) : N n = ∑ i, cf M N i n • M i := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hn
  have e : (fun i => cf M N i n) = z := by
    have : (fun i => (of fun i n => M i ⬝ᵥ N n : M4) i n) = (of fun i k => M i ⬝ᵥ M k : M4) *ᵥ z := funext fun i => by
      show M i ⬝ᵥ N n = _
      rw [← hz, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
      show _ = ∑ k, (M i ⬝ᵥ M k) * z k
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have e1 : (fun i => cf M N i n) = (of fun i k => M i ⬝ᵥ M k : M4)⁻¹ *ᵥ fun i => (of fun i n => M i ⬝ᵥ N n : M4) i n := rfl
    rw [e1, this, mulVec_mulVec, nonsing_inv_mul _ (gram_det h).isUnit, one_mulVec]
  rw [← hz]; exact Finset.sum_congr rfl fun i _ => by rw [← e]

theorem sp_ker {M : Fin 4 → EV 5} (h : LinearIndependent ℝ M) {q : EV 5} (q0 : q ≠ 0) (hq : ∀ n, q ⬝ᵥ M n = 0) {z : EV 5} (hz : q ⬝ᵥ z = 0) : z ∈ Submodule.span ℝ (Set.range M) := by
  have le : Submodule.span ℝ (Set.range M) ≤ LinearMap.ker (vd q) := Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hq n)
  have k1 : finrank ℝ (Submodule.span ℝ (Set.range M)) = 4 := by rw [finrank_span_eq_card h, Fintype.card_fin]
  have k2 : finrank ℝ (LinearMap.ker (vd q)) ≤ 4 := by
    have lt : LinearMap.ker (vd q) < ⊤ := lt_top_iff_ne_top.2 fun t => q0 (dotProduct_self_eq_zero.1 (LinearMap.mem_ker.1 (t ▸ Submodule.mem_top : q ∈ LinearMap.ker (vd q))))
    have := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top, finrank_fin_fun] at this; omega
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]; exact LinearMap.mem_ker.2 hz

theorem sg_ne (J2 : 2 ≤ Fintype.card J) (P : PosM g l) (j : J) (v : V j) : sgm l ≠ 0 := fun h => by have := sg_pos J2 P j v; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this

end pt

section fam

variable {S : Type} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} {l : J → S → EV 5} {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} {j0 : J} {A : J → S → M4}

/-- the matrices are unique -/
theorem A_uniq (J2 : 2 ≤ Fintype.card J) (K : ∀ y j, Fac3 (L j) (g y j)) (P : ∀ y, PosM (g y) fun j => l j y) (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) {A' : J → S → M4} (h : RelA l g a b c d j0 A) (h' : RelA l g a b c d j0 A') : A = A' := by
  funext j y; ext i n
  have := Fintype.linearIndependent_iff.1 (mM_li J2 (K y) (P y) C j0) (fun i => A j y i n - A' j y i n) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← h y j n, ← h' y j n, sub_self]) i
  exact sub_eq_zero.1 this

theorem wm_one (J2 : 2 ≤ Fintype.card J) (K : ∀ y j, Fac3 (L j) (g y j)) (P : ∀ y, PosM (g y) fun j => l j y) (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) (h : RelA l g a b c d j0 A) (y : S) : A j0 y = 1 := by
  classical
  ext i n
  have := Fintype.linearIndependent_iff.1 (mM_li J2 (K y) (P y) C j0) (fun i => A j0 y i n - (1 : M4) i n) (by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [← h y j0 n, Finset.sum_eq_single n (fun i _ q => by rw [one_apply_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ _) q), one_apply_eq, one_smul, sub_self]) i
  exact sub_eq_zero.1 this

theorem wm_det (J2 : 2 ≤ Fintype.card J) (K : ∀ y j, Fac3 (L j) (g y j)) (P : ∀ y, PosM (g y) fun j => l j y) (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) (h : RelA l g a b c d j0 A) (j : J) (y : S) : (A j y).det ≠ 0 := fun q => by
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  refine v0 (funext (Fintype.linearIndependent_iff.1 (mM_li J2 (K y) (P y) C j) v ?_))
  rw [Finset.sum_congr rfl fun n _ => by rw [h y j n, Finset.smul_sum], Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun hv i
  simp only [smul_smul]
  rw [← Finset.sum_smul, show ∑ n, v n * A j y i n = 0 from (Finset.sum_congr rfl fun n _ => mul_comm _ _).trans this, zero_smul]

theorem wm_col (J2 : 2 ≤ Fintype.card J) (P : ∀ y, PosM (g y) fun j => l j y) (h : RelA l g a b c d j0 A) (y : S) (i j : J) (ij : i ≠ j) (t : ℝ) (t0 : 0 < t) : (fun k => A i y k 0) ≠ t • fun k => A j y k 0 := fun q => by
  refine mM_ne J2 (P y) a ij t0 ?_
  have h1 := h y i 0; have h2 := h y j 0
  rw [show ctr (fun j => l j y) (g y) i - pM (fun j => l j y) (g y) = _ from h1, show ctr (fun j => l j y) (g y) j - pM (fun j => l j y) (g y) = _ from h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [show A i y k 0 = t * A j y k 0 from congrFun q k, mul_smul]

/-- the matrices exist and are continuous -/
theorem A_ex [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) (K : ∀ y j, Fac3 (L j) (g y j)) (gc : ∀ j v a, Continuous fun y => g y j v a) (lc : ∀ j i, Continuous fun y => l j y i) (P : ∀ y, PosM (g y) fun j => l j y)
    (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) (j0 : J) : ∃ A : J → S → M4, RelA l g a b c d j0 A ∧ ∀ j i n, Continuous fun y => A j y i n := by
  let M : J → S → Fin 4 → EV 5 := fun j y => mM (fun j => l j y) (g y) a b c d j
  have dc : ∀ {u v : S → EV 5}, (∀ i, Continuous fun y => u y i) → (∀ i, Continuous fun y => v y i) → Continuous fun y => u y ⬝ᵥ v y := fun hu hv => by
    simp only [dotProduct]; exact continuous_finsetSum _ fun i _ => (hu i).mul (hv i)
  have sc : ∀ i, Continuous fun y => sgm (fun j => l j y) i := fun i => by
    have : (fun y => sgm (fun j => l j y) i) = fun y => ∑ j, l j y i := funext fun y => Finset.sum_apply _ _ _
    rw [this]; exact continuous_finsetSum _ fun j _ => lc j i
  have nc : ∀ j v i, Continuous fun y => nr (sgm fun j => l j y) (g y j) v i := fun j v i => ((dc sc (gc j v)).inv₀ fun y => (sg_pos J2 (P y) j v).ne').mul (gc j v i)
  have cc : ∀ j i, Continuous fun y => ctr (fun j => l j y) (g y) j i := fun j i => by
    have : (fun y => ctr (fun j => l j y) (g y) j i) = fun y => (Fintype.card (V j) : ℝ)⁻¹ * ∑ v, nr (sgm fun j => l j y) (g y j) v i := funext fun y => by unfold ctr; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [this]; exact continuous_const.mul (continuous_finsetSum _ fun v _ => nc j v i)
  have pc : ∀ i, Continuous fun y => pM (fun j => l j y) (g y) i := fun i => by
    have : (fun y => pM (fun j => l j y) (g y) i) = fun y => (Fintype.card J : ℝ)⁻¹ * ∑ j, ctr (fun j => l j y) (g y) j i := funext fun y => by unfold pM; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [this]; exact continuous_const.mul (continuous_finsetSum _ fun j _ => cc j i)
  have Mc : ∀ j n i, Continuous fun y => M j y n i := fun j n i => by
    refine Fin.cases ((cc j i).sub (pc i)) (fun n => ?_) n
    show Continuous fun y => Jl.frm (sgm fun j => l j y) (g y j) _ _ _ _ n i
    fin_cases n
    exacts [(nc j _ i).sub (nc j _ i), (nc j _ i).sub (nc j _ i), (nc j _ i).sub (nc j _ i)]
  have li := fun y => mM_li J2 (K y) (P y) C j0
  refine ⟨fun j y => cf (M j0 y) (M j y), fun y j n => cf_rel (li y) (sp_ker (li y) (sg_ne J2 (P y) j0 (a j0)) (mM_sg J2 (P y) j0) (mM_sg J2 (P y) j n)), fun j i n => ?_⟩
  have Gc : Continuous fun y => (of fun i k => M j0 y i ⬝ᵥ M j0 y k : M4) := continuous_matrix fun i k => dc (Mc j0 i) (Mc j0 k)
  have Gi : Continuous fun y => (of fun i k => M j0 y i ⬝ᵥ M j0 y k : M4)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (Gc.matrix_det.inv₀ fun y => gram_det (li y)).smul Gc.matrix_adjugate
  have Nc : Continuous fun y => (of fun i n => M j0 y i ⬝ᵥ M j y n : M4) := continuous_matrix fun i k => dc (Mc j0 i) (Mc j k)
  exact (Gi.matrix_mul Nc).matrix_elem i n

/-- **PULL BACK**: a family f(h(1, y)) with h(0, y) constant satisfies the condition -/
theorem null_pull {X : Type} [TopologicalSpace S] [TopologicalSpace X] (J2 : 2 ≤ Fintype.card J) {f : X → ∀ j, V j → EV 5} (K : ∀ x j, Fac3 (L j) (f x j)) (fc : ∀ j v a, Continuous fun x => f x j v a) {m : J → X → EV 5} (mc : ∀ j i, Continuous fun x => m j x i) (P : ∀ x, PosM (f x) fun j => m j x)
    (j0 : J) {h : I × S → X} (hc : Continuous h) {x0 : X} (h0 : ∀ y, h (0, y) = x0) : NullFrMN j0 L fun y => f (h (1, y)) := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  have co : ∀ j, ∃ (a b c d : V j) (B B' : Ft (L j)), Cor (fun (f : Ft (L j)) v => v ∈ f.1) a b c d B B' := fun j => by
    obtain ⟨i, hi⟩ := exists_ne j
    obtain ⟨v1⟩ := fac_ne' (K x0 i)
    exact crn_ex (K x0 j) (l1 := m i x0) (l2 := m j x0) ⟨(P x0).p i j hi, (P x0).z j, (P x0).z i, (P x0).p j i hi.symm⟩ v1
  choose a b c d B B' C using co
  obtain ⟨A, h1, h2⟩ := A_ex J2 K fc mc P C j0
  exact ⟨fun j y => m j (h (1, y)), a, b, c, d, B, B', fun j y => A j (h (1, y)), fun j i => (mc j i).comp (hc.comp (continuous_const.prodMk continuous_id)), fun y => P _, C, fun y j n => h1 _ j n,
    fun j => A j x0, fun j z => A j (h z), fun j i n => (h2 j i n).comp hc, fun j z => wm_det J2 K P C h1 j _, fun z => wm_one J2 K P C h1 _, fun z i j ij t t0 => wm_col J2 P h1 _ i j ij t t0, fun j y => congrArg (A j) (h0 y), fun j y => rfl⟩

end fam

end PT4.JqE
