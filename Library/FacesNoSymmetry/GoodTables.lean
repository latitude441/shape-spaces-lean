/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GoodTables
public import Library.SymmetryExactAnyDim.RigidClause

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
GOOD TABLES WITH RIGID HOSTS.
2. Words Q_y, y in S: the polytopes of the glue. Vertices: the marked vertices A, and at each corner v (a simple vertex of the open family) the vertices of one host H_v(y). x_V(y): the vector of the vertex V. Hidden forms of a host: its facet forms that are no facet forms of the star. RIGID CLAUSE for a host family H with numbers B, k (`RigC`): let two configurations be given, each of at most k linear copies of members of H and at most B further vectors, such that (E) for each vector of the configuration some form is 0 there and > 0 at all others, and (H) the hidden forms of each copy are > 0 at all vectors outside this copy. If a linear bijection carries the rays of the first configuration to those of the second one by ANY bijection of the names, then it carries each copy to a copy of the same member y, up to a positive factor.

4. The choice of the hosts (`fam_of_realN`) Good stars are open, dense and kept by rational linear changes, also with the rigid clause. So one rational table makes the stars of all corners good (`goodTablesN`). Take a host with more than N vertices at each corner. Let B = |A| + the number of all vertices of these hosts. At v0 replace the host by a new host that is rigid with k = 1 and this B. The other hosts stay, so at most B vertices are outside the new host. There is no circle: B does not depend on the new host. All clauses of the glue hold, since they hold for each choice of hosts with more than N vertices.
Let alpha be an automorphism of the face lattice of Q_y. Then the list V -> Q_y(alpha(V)) is a realization of the type, so it is projectively Q_y' with names for one y'. This is a linear bijection as in the lemma. So alpha is the identity.

Notes on the statements. `GoodTablesN` is the `GoodTables` with `FGoodStarG True` in the place of `FGoodStarR`. No cited theorem.

=== STATEMENTS
* goodTablesN : The host lemma with the rigid clause in R^(D+2), D >= 2, gives one rational table for all corners such that all stars are good with the rigid clause.
-/

/-! # Faces no symmetry: good tables

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc.Ns

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Syd

open PT4.Fdm (TabR TabR.rel)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5)

open PT4.Pa (iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

/-- `GoodTables` with the rigid clause for the hosts -/
def GoodTablesN (D : ℕ) : Prop := ∀ (μ G L : Type) [Fintype μ] [Finite G] [Finite L] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin (D + 1)) (q : ∀ v, J v → Fin D → Fin (D + 1)) (ed : ∀ v, J v → L),
  (∀ v, QPJ (ax v) (q v)) → (∀ v, Function.Injective (ed v)) → ∀ (δ : ℝ) (α0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) → ∀ W ∈ 𝓝 α0,
    ∃ T ∈ W, (∀ l r i, T l r i ∈ RQ) ∧ (∀ v, Star (hz D) (LSJ (q v) fun a => T (ed v a))) ∧ ∀ v, FGoodStarG True (hz D) (LSJ (q v) fun a => T (ed v a))

variable {D : ℕ} {J : Type} [Fintype J] {μ : Type} [Fintype μ] {δ : ℝ} {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)}

/-- one corner -/
theorem good_oneN (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) (Q : QPJ ax q) {τ0 : J → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarG True (hz D) (LSJ q τ) := by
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
  have G : FGoodStarG True (hz D) (gg ax p) := interior_subset h4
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
  refine fgood_trG G (star_LSJ Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -(gg ax p (.inr (a, r)) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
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

/-- all corners -/
theorem goodTablesN (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) : GoodTablesN D := by
  classical
  intro μ G L _ _ _ J _ ax q ed Q ei δ α0 hα W hW
  have := Fintype.ofFinite G
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ᶠ T' in 𝓝 T, ∀ l, TabR δ (T' l)) → ∀ v, FGoodStarG True (hz D) (LSJ (q v) fun a => T (ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarG True (hz D) (LSJ (q v) fun a => T' (ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin D → ℝ => LSJ (q v) fun a => T' (ed v a) := LSJ_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (fgood_openG g), h] with T' h1 h2
    exact h1 (star_LSJ (Q v) hD fun a => h2 _)
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ᶠ T in 𝓝 T0, ∀ l, TabR δ (T l)) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarG True (hz D) (LSJ (q v) fun a => T (ed v a)) := by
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
      have e1 : ∀ᶠ T in 𝓝 T1, ((∀ w ∈ F, FGoodStarG True (hz D) (LSJ (q w) fun a => T (ed w a))) ∧ T ∈ U) ∧ ∀ l, TabR δ (T l) := by
        refine (Eventually.and ?_ h2).and h3
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have e2 := (Φc.continuousAt (x := fun a => T1 (ed v a))).eventually e1
      have g1 := good_oneN hD DH (Q v) (τ0 := fun a => T1 (ed v a)) (e2.mono fun τ h a => by have := h.2 (ed v a); rwa [Φv] at this)
      obtain ⟨τ, t1, ⟨t2, t3⟩, -⟩ := (g1.and_eventually e2).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1, h1'⟩ := ((main Finset.univ α0 hα).and_eventually ((eventually_eventually_nhds.2 hα).and (eventually_eventually_nhds.2 hW))).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarG True (hz D) (LSJ (q v) fun a => T (ed v a))) ∧ T ∈ W ∧ ∀ l, TabR δ (T l) := by
    refine Eventually.and ?_ (Eventually.and h1' h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2.1, h3, fun v => star_LSJ (Q v) hD fun a => (hV h2).2.2 _, (hV h2).1⟩

end PT4.Jc.Ns
