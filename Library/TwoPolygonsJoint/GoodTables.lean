/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.LimitStar
public import Library.FacetFamilyDim.Good

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Good tables at corners with a variable number of edges, R9.
One corner: the user of the host lemma picks all forms p of the star near the limit star p0, with c(p) such that the cut p + c(p) h0 has no part at its axis; the frame of the first D + 1 forms brings p + c(p) h0 to the normal form with a table that is continuous in p; a rational p in the inner part gives a rational linear change, under which a good star stays good. So tables that are good at one corner are dense near each table. All corners: being good is an open condition, the edges at one corner are different (each edge has its own table), so the corners are done one after the other, with a small change each time; at the end take a rational table in the open set.

Notes on the statements. `GoodTables D` asks one table T for ALL corners at the same time, near the given table, rational, and at each corner the full word `FGoodStarR` (one box for all S, N and all regular families). The host lemma for families is the only input; it is proved at D = 3.

=== STATEMENTS
* goodTables, goodTables3 : Good tables at corners with a variable number of edges, R9.
-/

/-! # Two polygons joint: good tables

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jc

export PT4.Pa (iv)

end PT4.Jc

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4.Fdm (TabR TabR.rel FGoodStarR FServedR FamHostR fgood_tr fgood_open famHost5)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

variable {D : ℕ} {J : Type} [Fintype J] {μ : Type} [Fintype μ] {δ : ℝ} {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)}

theorem LSJ_cont : Continuous (LSJ (μ := μ) q) := by
  refine continuous_pi fun e => ?_
  rcases e with m | ⟨a, r⟩
  · exact continuous_const
  · unfold LSJ; fun_prop

/-- the coordinates of the forms -/
theorem LSJ_a (Q : QPJ ax q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : J) (r : (Fin 3 ⊕ μ)) : LSJ q τ (.inr (a, r)) (ax a).castSucc = 0 := by
  have : ((ax a).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun k => Q.ne a i (Fin.castSucc_injective _ k).symm, mul_zero]

theorem LSJ_q (Q : QPJ ax q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : J) (r : (Fin 3 ⊕ μ)) (i : Fin D) : LSJ q τ (.inr (a, r)) (q a i).castSucc = τ a r i := by
  have : ((q a i).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero, Finset.sum_eq_single i (fun i' _ h => by rw [ite_eq_right fun k => h (Q.inj a (Fin.castSucc_injective _ k)).symm, mul_zero]) (by simp)]
  simp

theorem LSJ_4 (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (a : J) (r : (Fin 3 ⊕ μ)) : LSJ q τ (.inr (a, r)) (Fin.last (D + 1)) = -1 := by
  have : ∀ m : Fin (D + 1), (Fin.last (D + 1) : Fin (D + 2)) ≠ m.castSucc := fun m => (Fin.castSucc_lt_last _).ne'
  simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (this _), mul_zero]]; simp

/-- the frame of a list of forms -/
noncomputable def Fr (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) ((1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D)) (fun m : Fin (D + 1) => p (.inl m)) i

theorem Fr_c (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) (m : Fin (D + 1)) : Fr p m.castSucc = p (.inl m) := by
  unfold Fr; rw [Fin.lastCases_castSucc]

theorem Fr_4 (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) : Fr p (Fin.last (D + 1)) = (1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D) := by
  unfold Fr; rw [Fin.lastCases_last]

theorem Fr_cont : Continuous (Fr (D := D) (J := J) (μ := μ)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : (fun p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p (Fin.last (D + 1)) j) = fun p => (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by
      funext p; rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]; simp
    rw [this]; fun_prop
  · have : (fun p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2) => Fr p m.castSucc j) = fun p => p (.inl m) j := by funext p; rw [Fr_c]
    rw [this]; fun_prop

theorem Fr_hz (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) : hz D ᵥ* Fr p = hz D := by
  funext j
  have h4 : Fr p (Fin.last (D + 1)) j = (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by rw [Fr_4]; simp
  show ∑ i, hz D i * Fr p i j = hz D j
  rw [Fin.sum_univ_castSucc, h4, hz_l]
  simp only [hz_c, one_mul, Fr_c]
  ring

theorem Fr_LS (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fr (LSJ q τ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · rw [Fr_4]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, LSJ, Matrix.one_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [hz_l, Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1]; norm_num
    · rw [hz_c, Finset.sum_eq_single m (fun m' _ h => Pi.single_eq_of_ne (fun k => h (Fin.castSucc_injective _ k).symm) 1) (by simp), Pi.single_eq_same, sub_self, mul_zero, ite_eq_right (Fin.castSucc_lt_last m).ne']
  · rw [Fr_c]; simp [LSJ, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- the numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis -/
noncomputable def cc (ax : J → Fin (D + 1)) (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → ℝ
  | .inl _ => 0
  | .inr (a, r) => -(p (.inr (a, r)) ⬝ᵥ fun i => iv (Fr p) i (ax a).castSucc)

noncomputable def gg (ax : J → Fin (D + 1)) (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) (e : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ)) : EV (D + 2) := p e + cc ax p e • hz D

/-- the table of a list of forms -/
noncomputable def tt (ax : J → Fin (D + 1)) (q : J → Fin D → Fin (D + 1)) (p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)) (a : J) (r : (Fin 3 ⊕ μ)) (i : Fin D) : ℝ :=
  -((gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (q a i).castSucc / (gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)))

theorem cc_cont {p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) : ContinuousAt (cc ax) p := by
  rw [continuousAt_pi]
  rintro (m | ⟨a, r⟩)
  · exact continuousAt_const
  · have c := iv_cont Fr_cont h
    have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
    simp only [cc, dotProduct]
    refine ContinuousAt.neg (s5 fun i => ContinuousAt.mul ?_ (c' i _))
    exact ((continuous_apply i).comp (continuous_apply _)).continuousAt

theorem gv_cont {p : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)} (h : (Fr p).det ≠ 0) (e) (j : Fin (D + 2)) : ContinuousAt (fun p => (gg ax p e ᵥ* iv (Fr p)) j) p := by
  have c := iv_cont Fr_cont h
  have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
  show ContinuousAt (fun p => ∑ i, (p e i + cc ax p e * hz D i) * iv (Fr p) i j) p
  refine s5 fun i => ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)) (c' i _)
  · exact ((continuous_apply i).comp (continuous_apply e)).continuousAt
  · exact (continuousAt_pi.1 (cc_cont h)) e

theorem cc_LS (Q : QPJ ax q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) : cc ax (LSJ q τ) = 0 := by
  funext e
  rcases e with m | ⟨a, r⟩
  · rfl
  · show -(_ ⬝ᵥ _) = (0 : ℝ)
    rw [Fr_LS, iv_one, neg_eq_zero]
    have : (fun i => (1 : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) i (ax a).castSucc) = Pi.single (ax a).castSucc 1 := by funext i; rw [Matrix.one_apply, Pi.single_apply]
    rw [this, dotProduct_single, mul_one, LSJ_a Q]

theorem gv_LS (Q : QPJ ax q) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) (e) : gg ax (LSJ q τ) e ᵥ* iv (Fr (LSJ q τ)) = LSJ q τ e := by
  rw [Fr_LS, iv_one, Matrix.vecMul_one, gg, cc_LS Q]; simp

/-- one corner -/
theorem good_one (hD : 2 ≤ D) (DH : FamHostR (D + 2)) (Q : QPJ ax q) {τ0 : J → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarR (hz D) (LSJ q τ) := by
  set p0 := LSJ q τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ)) (hz D) p0 (cc ax) (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc ax p0 e • (hz D)) = LSJ q τ0 := by funext e; rw [hp0, cc_LS Q]; simp
    rw [this]; exact star_LSJ Q hD h0.self_of_nhds)
  have t0 : tt ax q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS Q, LSJ_q Q, LSJ_4]; ring
  have tc : ContinuousAt (tt ax q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS Q, LSJ_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS Q, LSJ_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarR (hz D) (gg ax p) := interior_subset h4
  refine ⟨tt ax q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hz D) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
    · rw [hz_c]; exact one_mem _
  have Fa : ∀ i j, Fr p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by have := rq_rat (1 / 40); push_cast at this; exact this) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Fr_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, cc ax p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, (gg ax p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (ax a).castSucc = 0 := fun a r => by
    rw [gg, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv (Fr p)) (ax a).castSucc + cc ax p (.inr (a, r)) * (hz D) (ax a).castSucc = 0
    have : (hz D) (ax a).castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine fgood_tr G (star_LSJ Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -(gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV (D + 2)) ᵥ* Fr p) = p (.inl m) + (0 : ℝ) • (hz D)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Fr_c p m
    · show (-(gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSJ q (tt ax q p) (.inr (a, r)) ᵥ* Fr p) = gg ax p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-(gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSJ q (tt ax q p) (.inr (a, r)) = gg ax p (.inr (a, r)) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSJ q (tt ax q p) (.inr (a, r)) (Fin.last (D + 1)) = -1 from LSJ_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSJ_a Q, g0, mul_zero]
          · rw [LSJ_q Q, tt]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

/-- R9: ALL CORNERS -/
theorem goodTables (hD : 2 ≤ D) (DH : FamHostR (D + 2)) : GoodTables D := by
  classical
  intro μ G L _ _ _ J _ ax q ed Q ei δ α0 hα W hW
  have := Fintype.ofFinite G
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ᶠ T' in 𝓝 T, ∀ l, TabR δ (T' l)) → ∀ v, FGoodStarR (hz D) (LSJ (q v) fun a => T (ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarR (hz D) (LSJ (q v) fun a => T' (ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin D → ℝ => LSJ (q v) fun a => T' (ed v a) := LSJ_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (fgood_open g), h] with T' h1 h2
    exact h1 (star_LSJ (Q v) hD fun a => h2 _)
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ᶠ T in 𝓝 T0, ∀ l, TabR δ (T l)) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarR (hz D) (LSJ (q v) fun a => T (ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (eventually_eventually_nhds.2 h0))).exists
      let Φ : (J v → (Fin 3 ⊕ μ) → Fin D → ℝ) → L → (Fin 3 ⊕ μ) → Fin D → ℝ := fun τ l => if h : ∃ a, ed v a = l then τ h.choose else T1 l
      have Φv : ∀ τ a, Φ τ (ed v a) = τ a := fun τ a => by
        have h : ∃ a', ed v a' = ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h, ei v h.choose_spec]
      have Φ1 : Φ (fun a => T1 (ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · rw [h.choose_spec]
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact continuous_apply _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, ((∀ w ∈ F, FGoodStarR (hz D) (LSJ (q w) fun a => T (ed w a))) ∧ T ∈ U) ∧ ∀ l, TabR δ (T l) := by
        refine (Eventually.and ?_ h2).and h3
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have e2 := (Φc.continuousAt (x := fun a => T1 (ed v a))).eventually e1
      have g1 := good_one hD DH (Q v) (τ0 := fun a => T1 (ed v a)) (e2.mono fun τ h a => by have := h.2 (ed v a); rwa [Φv] at this)
      obtain ⟨τ, t1, ⟨t2, t3⟩, -⟩ := (g1.and_eventually e2).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1, h1'⟩ := ((main Finset.univ α0 hα).and_eventually ((eventually_eventually_nhds.2 hα).and (eventually_eventually_nhds.2 hW))).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarR (hz D) (LSJ (q v) fun a => T (ed v a))) ∧ T ∈ W ∧ ∀ l, TabR δ (T l) := by
    refine Eventually.and ?_ (Eventually.and h1' h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2.1, h3, fun v => star_LSJ (Q v) hD fun a => (hV h2).2.2 _, (hV h2).1⟩

/-- R9 FOR 4-POLYTOPES, with no hypothesis -/
theorem goodTables3 : GoodTables 3 := goodTables (by norm_num) famHost5

end PT4.Jc
