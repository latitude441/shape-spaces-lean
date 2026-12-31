/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.StepsForTheHosts
public import Library.LargeLayout.Hosts
public import Library.MarkedFacetSteps.CornerStar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `good_vectors_large` (Step 4.e of the companion paper, for stars with hosts of every large size). The proof is the printed one. It uses three facts about good stars: the host theorem with the functions c_i, the fact that good stars are open among the stars with the same form h, and the fact that the image of a good star under a rational linear bijection, with positive rational factors at the p_i, is good. By Proposition A.2 the three facts hold for stars with hosts of every large size (library: `host_prop`, `strat_open`, `strat_tr`). One corner: take forms p near p⁰, shear them by multiples of h so that the cut has no part at the axis of its edge, choose a rational p in the open set of the host theorem, and return by the frame g_p. All corners: finitely many open dense conditions have a common rational point.
   `good_lists_large`: the same for the carriers of this paper, where the list of the cuts at an edge has its own length for each edge. The library has it for the hosts of the explicit construction (`goodTablesX`), and these stars have hosts of every large size (`good_strat`, `large_of_strat`).
2. `layout_rename`. A large layout stays a large layout when the vertices get new names.
3. `host_at`, `layout_of_host`. By Lemma 3.4 the family at a vertex v has hosts from the construction for all large sizes N. The facets of such a host belong to the vertices of a polytope Q, and a vertex of the host lies on a facet if its function is 0 at the vertex of Q. The facts on Q (`lem_facts`, `mixed_le`, `x_zero`, `x_low`, `x_high`) give the incidence bounds (`strat_of`), and these give (L1) to (L8) (`layout_of`). Two different facets have different vertex sets, because each facet form is determined up to a factor by its zeros at the vertices.
4. `largeHosts_of`, and from it `large_hosts_with_layout`. Take the cuts of Lemma 3.4. Let any hosts be given at the chosen vertices of the orbits, and let v₀ be one of the chosen vertices. The number k is the largest of: the bound for the bounded numbers of the hosts at v₀, and the number of the facets of P that are not facets q_k = 0 of the large hosts. The second number does not depend on the host at v₀ (`others_bounded`). For large N replace the host at v₀ by the one of 3. The polytopes P_y exist (`gluedX_ex`). A facet F(t,c,J) contains a side, so by (L2) it is a facet q_k = 0, and such a facet is a facet of P for each copy g R. The record of the large hosts has the same names (`large_of_names`), and `sectionFourTwo` gives (4.1), its converse and the Steps 4.a to 4.e.

=== FIDELITY
Printed (Section 2.4, last paragraph): "It remains to check that the arguments of [MF, Steps 4.a and 4.e] apply with this stronger notion of a good star. Step 4.a says that stars near a good star are good, and that rational linear bijections of E and rational positive factors take good stars to good stars. The two statements above, on stars near a good star and on images, take its place. Step 4.e finds vectors of the cuts for which the limiting stars at all vertices are good. Its proof uses only the host theorem, with functions c_i that are not constant, Step 4.a and an intersection of finitely many open dense sets. Hence the other results of [MF] on good stars that we use hold in this sense too."
Printed (companion paper, Step 4.e): "There are rational vectors a^r_l, as near to the a^r as we like, such that sigma_v^0 is good for all v."
Lean: `good_vectors_large` is this sentence with "has hosts of every large size" (Appendix A of the companion paper, `HasHostsOfEveryLargeSize`, with the list (L1) to (L8)) in the place of "good". The dimension is d = r + 4. The coordinates z_H and 1 of the star, the form `hw` = sum z_H - omega and the list `LSR` are those of the library theorem `good_vectors`. `good_lists_large` has omega = 40 (`hz`) and lists of different lengths.
Printed (Section 4.2, first paragraph): "Fix a vertex v_0 in V_0. For the other orbits of V_0 we choose the hosts first, in any way. [...] So there are numbers f, b and N_0 such that the family sigma_{v_0} has for each N_* >= N_0 hosts with a large layout with the numbers (N_*,b,f). We choose such hosts at v_0 and carry them to the orbit G v_0. The names of the vertices are carried along. We call these |G| hosts the large hosts." and: "In particular all F(t,c,J) are facets of P."
Lean: `large_hosts_with_layout`. `H₁` is any system of hosts, one for each orbit, for the number 0 (so for each number); `H₁.base o₀` is v₀. The hosts `R` replace the one at v₀. `Hosts` has (H1), (H2), (H3) for the cones R_y themselves, with their vertex vectors, facet forms and one table for all y; the layout is a statement about this table, and not about a polar polytope. The printed b is `k`; N_* is `N`, and h.N = N, h.f = f. `FQ H g o₀ q` is the facet q of the host at g v₀, as a set of vertices of P. `L.lg` gives the names of the vertices of the large hosts in P, and they are the names of the layout. The last clause is (4.1), its converse, the Steps 4.a to 4.e and alpha = s(g).
Lean says less at one place: the number k is one bound for the layout and for the number of the other facets of P. This gives the printed sentence with b = k. The way through a star that is near a good star is in the proof and not in the statement.
Lean says more: the numbers f, k and N₀ depend on the other hosts, which are arbitrary.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `large_hosts_with_layout` STRONGER: it gives also the glued polytope and, at the given point, Aut(P) = s(G).
* `good_vectors_large` WEAKER than the paragraph of Section 2.4: it is Step 4.e of the companion paper, for hosts of every large size. Missing: Step 4.a in this sense, that is, the stars near such a star and its images under rational linear bijections; MarkedFacets.LargeLayouts.proposition_A_2_ii is the printed source for it, and `StrongGoodStars` has it.
* `good_lists_large` WEAKER in the same way: the form of Step 4.e that Lemma 3.4 uses, with omega = 40.
-/


section
open Module Matrix Filter Topology PT4.Ari

namespace NamelessShapes.LargeLayoutHosts

/-! ## 1. Step 4.e of the companion paper for stars with hosts of every large size -/

section step4e
open PLM3
open PT4.Dm PT4.Fp PT4.Fdm
open PT4.Dm.Ct (QP QP.bij QP.split QP.cases QP.other s5)
open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont box box_nhds)
open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

theorem strat_openL {r : ℕ} {I : Type} [Fintype I] {h : EV (r + 5)} {p : I → EV (r + 5)} (G : PL.HostP.StratGood h p) : ∀ᶠ p' in 𝓝 p, Star h p' → PL.HostP.StratGood h p' :=
  (Continuous.prodMk_right h).continuousAt.eventually (PL.HostP.strat_open G)

variable {rr : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin (rr + 3) → Fin (rr + 3) → Fin ((rr + 3) + 1)} {ω : ℝ} [hw0 : Fact (0 < ω)]
variable {G N L B : Type} {C : Comb (rr + 3) G N L B}

/-- one corner -/
theorem good_oneL {l : ℝ} (l0 : 0 < l) (hω : ((rr + 3 : ℕ) : ℝ) + 1 < l * (ω - 1)) (wr : ω ∈ RQ) (Q : QP q) {τ0 : Fin (rr + 3) → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, Tw l (τ a)) : ∃ᶠ τ in 𝓝 τ0, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR q τ) := by
  set p0 := LSR q τ0 with hp0
  have d0 : ((Frw ω) p0).det ≠ 0 := by rw [hp0, Frw_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, ((Frw ω) p).det ≠ 0 := Frw_cont.matrix_det.continuousAt.eventually_ne d0
  have H := PL.HostP.host_prop rr (Fin ((rr + 3) + 1) ⊕ Fin (rr + 3) × (Fin 3 ⊕ μ)) (hw (rr + 3) ω) p0 (ccw ω) (dn.mono fun p hp => ccw_cont hp) (by
    have : (fun e => p0 e + (ccw ω) p0 e • (hw (rr + 3) ω)) = LSR q τ0 := by funext e; rw [hp0, ccw_LS Q]; simp
    rw [this]; exact starw Q (by omega) l0 hω h0.self_of_nhds)
  have t0 : (ttw ω) q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gvw_LS Q, LSR_q Q, LSR_4]; ring
  have tc : ContinuousAt ((ttw ω) q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gvw_cont d0 _ _).div (gvw_cont d0 _ _) ?_).neg
    rw [hp0, gvw_LS Q, LSR_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, ((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last ((rr + 3) + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gvw_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gvw_LS Q, LSR_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) ((ggw ω) p) := interior_subset h4
  refine ⟨(ttw ω) q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hw (rr + 3) ω) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hw_l]; exact neg_mem wr
    · rw [hw_c]; exact one_mem _
  have Fa : ∀ i j, (Frw ω) p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show (Frw ω) p (Fin.last ((rr + 3) + 1)) = _ from Frw_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by rw [one_div]; exact inv_mem wr) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Frw_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, (ccw ω) p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, ((ggw ω) p e ᵥ* iv ((Frw ω) p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hw (rr + 3) ω) ᵥ* iv ((Frw ω) p) = (hw (rr + 3) ω) := by
    conv_lhs => rw [← Frw_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, ((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) a.castSucc.castSucc = 0 := fun a r => by
    rw [ggw, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) a.castSucc.castSucc + (ccw ω) p (.inr (a, r)) * (hw (rr + 3) ω) a.castSucc.castSucc = 0
    have : (hw (rr + 3) ω) a.castSucc.castSucc = 1 := hw_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine PL.HostP.strat_tr G (starw Q (by omega) l0 hω a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last ((rr + 3) + 1))) ?_ ?_ (Frw_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV ((rr + 3) + 2)) ᵥ* (Frw ω) p) = p (.inl m) + (0 : ℝ) • (hw (rr + 3) ω)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Frw_c p m
    · show (-((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last ((rr + 3) + 1))) • (LSR q ((ttw ω) q p) (.inr (a, r)) ᵥ* (Frw ω) p) = (ggw ω) p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last ((rr + 3) + 1))) • LSR q ((ttw ω) q p) (.inr (a, r)) = (ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSR q ((ttw ω) q p) (.inr (a, r)) (Fin.last ((rr + 3) + 1)) = -1 from LSR_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSR_a Q, g0, mul_zero]
          · rw [LSR_q Q, ttw]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]


/-- ALL CORNERS -/
theorem good_tablesL [Finite G] [Finite L] {l : ℝ} (l0 : 0 < l) (hω : ((rr + 3 : ℕ) : ℝ) + 1 < l * (ω - 1)) (wr : ω ∈ RQ) {W : Set ((Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ)} (oW : IsOpen W) {α0 : (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ} (tW : α0 ∈ W) (hW : ∀ α ∈ W, Tw l α) : ∃ T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ, (∀ l, T l ∈ W) ∧ (∀ l r s, T l r s ∈ RQ) ∧
    ∀ v, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun a => T (C.ed v a)) := by
  classical
  have := Fintype.ofFinite G
  have ev : ∀ {T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ}, (∀ l, T l ∈ W) → ∀ᶠ T' in 𝓝 T, ∀ l, T' l ∈ W := fun {T} h => by
    rw [eventually_all]; exact fun l => (continuous_apply l).continuousAt.eventually (oW.mem_nhds (h l))
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ}, (∀ l, T l ∈ W) → ∀ v, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun a => T (C.ed v a)) → ∀ᶠ T' in 𝓝 T, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun a => T' (C.ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ => LSR (C.q v) fun a => T' (C.ed v a) := LSR_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (strat_openL g), ev h] with T' h1 h2
    exact h1 (starw (C.qp v) (by omega) l0 hω fun a => hW _ (h2 _))
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ), (∀ l, T0 l ∈ W) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun a => T (C.ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (ev h0))).exists
      let Φ : (Fin (rr + 3) → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ) → L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ := fun τ l => if h : ∃ a, C.ed v a = l then τ h.choose else T1 l
      have Φv : ∀ τ a, Φ τ (C.ed v a) = τ a := fun τ a => by
        have h : ∃ a', C.ed v a' = C.ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h, C.ed_inj v h.choose_spec]
      have Φ1 : Φ (fun a => T1 (C.ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · rw [h.choose_spec]
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact continuous_apply _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, (∀ w ∈ F, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q w) fun a => T (C.ed w a))) ∧ T ∈ U := by
        refine Eventually.and ?_ h2
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have g1 := good_oneL l0 hω wr (C.qp v) (τ0 := fun a => T1 (C.ed v a)) (by
        rw [eventually_all]; intro a
        have h : ∀ᶠ τ : Fin (rr + 3) → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ in 𝓝 (fun a => T1 (C.ed v a)), τ a ∈ W :=
          (continuous_apply a).continuousAt (x := fun a => T1 (C.ed v a)) (oW.mem_nhds (h3 (C.ed v a)))
        exact h.mono fun _ h => hW _ h)
      obtain ⟨τ, t1, t2, t3⟩ := (g1.and_eventually (Φc.continuousAt.eventually e1)).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1⟩ := ((main Finset.univ (fun _ => α0) fun _ => tW).and_eventually (ev fun _ => tW)).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun a => T (C.ed v a))) ∧ ∀ l, T l ∈ W := by
    refine Eventually.and ?_ (ev h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2, h3, (hV h2).1⟩


theorem good_vectorsL [Finite G] [Finite L] {a : Fin 3 ⊕ μ → Fin (rr + 3) → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : ((rr + 3 : ℕ) : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, PL.HostP.StratGood (r := rr) (hw (rr + 3) ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ)) := by
  have w0 : (0 : ℝ) < ω := by
    by_contra k; push Not at k
    have := mul_nonpos_of_nonneg_of_nonpos l0.le (by linarith : (ω : ℝ) - 1 ≤ 0)
    have : (0 : ℝ) ≤ ((rr + 3 : ℕ) : ℝ) := Nat.cast_nonneg (rr + 3)
    linarith
  have : Fact ((0 : ℝ) < ω) := ⟨w0⟩
  let W : Set ((Fin 3 ⊕ μ) → Fin (rr + 3) → ℝ) := interior {α | Tw l α ∧ ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0} ∩ {α | ∀ r s, |α r s - a r s| < ρ}
  have oW : IsOpen W := isOpen_interior.inter (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun s => isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨T, t1, t2, t3⟩ := good_tablesL (C := C) (ω := (ω : ℝ)) (l := l) l0 hω (rq_rat (ω : ℚ)) oW (α0 := a) ⟨mem_interior_iff_mem_nhds.2 (tw_near ha hl), fun r s => by rw [sub_self, abs_zero]; exact ρ0⟩ fun α h => (interior_subset h.1).1
  choose T' hT' using fun e r s => (show ∃ x : ℚ, (x : ℝ) = T e r s from t2 e r s)
  have e : (fun e r s => (T' e r s : ℝ)) = T := by funext e r s; exact hT' e r s
  subst e
  exact ⟨T', fun e r s => (t1 e).2 r s, fun e => (interior_subset (t1 e).1).1, fun e s => (interior_subset (t1 e).1).2 s, t3⟩


theorem good_vectors_large [Finite G] [Finite L] {a : Fin 3 ⊕ μ → Fin (rr + 3) → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : ((rr + 3 : ℕ) : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (hw (rr + 3) ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ)) := by
  obtain ⟨T, t1, t2, t3, t4⟩ := good_vectorsL (C := C) ha l0 hl hω ρ0
  exact ⟨T, t1, t2, t3, fun v => MarkedFacets.LargeLayouts.large_of_strat (t4 v)⟩

/-- The same for the carriers of this paper: the list of the cuts at an edge has its own length for each edge, and the condition is that at finitely many vertices together. -/
theorem good_lists_large {G L : Type} [Finite G] [Finite L] (μ : L → Type) [∀ l, Fintype (μ l)] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin ((rr + 3) + 1)) (q : ∀ v, J v → Fin (rr + 3) → Fin ((rr + 3) + 1)) (ed : ∀ v, J v → L)
    (Q : ∀ v, PT4.Jc.QPJ (ax v) (q v)) (ei : ∀ v, Function.Injective (ed v)) (δ : ℝ) (α0 : (l : L) → (Fin 3 ⊕ μ l) → Fin (rr + 3) → ℝ) (hα : ∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) (W) (hW : W ∈ 𝓝 α0) :
    ∃ T ∈ W, (∀ l r i, ∃ x : ℚ, (x : ℝ) = T l r i) ∧ ∀ v, MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (PT4.Dm.Ct.hz (rr + 3)) (PL.N2.St.LSD (q v) fun a => T (ed v a)) := by
  obtain ⟨T, h1, h2, -, h4⟩ := PL.N2.St.goodTablesX (D := rr + 3) (by omega) (PL.N2.St.famX rr) μ J ax q ed Q ei δ α0 hα W hW
  exact ⟨T, h1, h2, fun v => MarkedFacets.LargeLayouts.large_of_strat (PL.HostP.good_strat (PL.N2.St.goodX_iff.1 (h4 v)))⟩

end step4e

end NamelessShapes.LargeLayoutHosts
end

section
open Module Matrix PT4.Ari
set_option linter.unusedSectionVars false

namespace NamelessShapes.LargeLayoutHosts
open MarkedFacets.LargeLayouts
open PL.N2 PL.N2.Ex PL.N2.Gl
open PT4.Dm (EV Pol fct)
open PT4.Dim (FF Ix)
open PT4.Fp (Reg)
open PT4.Mf (chM hm)
open PT4.Fdm.W.Big
open PT4Fin (hom Eh IsFacet)
open PU6 (IsPolytope IsFace IsCombIso)
open PL.N2.St (FServedX servedX_iff)
open scoped Classical

/-! ## 2. New names in a large layout -/

theorem layout_rename {Φ U U' : Type} {r N f k : ℕ} {own : Φ → Prop} {Z : Φ → U → Prop} {a : Fin (N + 101 + f) → U} {b : Fin (N + 101) → U} {s s' : Fin r → U} (T : IsLargeLayout own Z N k f a b s s') (e : U' ≃ U) :
    IsLargeLayout own (fun φ u => Z φ (e u)) N k f (fun t => e.symm (a t)) (fun c => e.symm (b c)) (fun i => e.symm (s i)) fun i => e.symm (s' i) := by
  have hc : ∀ φ t c J, ContainsCorner (fun φ u => Z φ (e u)) (fun t => e.symm (a t)) (fun c => e.symm (b c)) (fun i => e.symm (s i)) (fun i => e.symm (s' i)) φ t c J ↔ ContainsCorner Z a b s s' φ t c J := fun φ t c J => by
    simp only [ContainsCorner, Equiv.apply_symm_apply]
  have hv : ∀ t c J, IsValid (fun φ u => Z φ (e u)) (fun t => e.symm (a t)) (fun c => e.symm (b c)) (fun i => e.symm (s i)) (fun i => e.symm (s' i)) t c J ↔ IsValid Z a b s s' t c J := fun t c J => exists_congr fun φ => hc φ t c J
  have he : ∀ t c, IsEmptyCell (fun φ u => Z φ (e u)) (fun t => e.symm (a t)) (fun c => e.symm (b c)) (fun i => e.symm (s i)) (fun i => e.symm (s' i)) t c ↔ IsEmptyCell Z a b s s' t c := fun t c => forall_congr' fun J => not_congr (hv t c J)
  have hk : ∀ u, IsCap (fun t => e.symm (a t)) (fun c => e.symm (b c)) (fun i => e.symm (s i)) (fun i => e.symm (s' i)) u ↔ IsCap a b s s' (e u) := fun u => by
    simp only [IsCap, ne_eq, Equiv.eq_symm_apply]
  constructor
  · exact T.numbers
  · have : Sum.elim (Sum.elim (fun t => e.symm (a t)) fun c => e.symm (b c)) (Sum.elim (fun i => e.symm (s i)) fun i => e.symm (s' i)) = e.symm ∘ Sum.elim (Sum.elim a b) (Sum.elim s s') := by
      funext x; rcases x with (x | x) | (x | x) <;> rfl
    rw [this]; exact e.symm.injective.comp T.L1
  · exact fun φ hφ u hu => (hk u).2 (T.L2 φ hφ _ hu)
  · simpa only [Equiv.apply_symm_apply] using T.L3a
  · simpa only [Equiv.apply_symm_apply] using T.L3b
  · simpa only [Equiv.apply_symm_apply] using T.L3s
  · exact fun φ φ' t c J h h' => T.L3u φ φ' t c J ((hc ..).1 h) ((hc ..).1 h')
  · simpa only [hv] using T.L4a
  · simpa only [hv] using T.L4b
  · simpa only [Equiv.apply_symm_apply] using T.L5a
  · simpa only [Equiv.apply_symm_apply] using T.L5b
  · exact fun u hu => T.L5c _ ((hk u).1 hu)
  · simpa only [he] using T.L6a
  · simpa only [he] using T.L6b
  · simpa only [he] using T.L6c
  · simpa only [he] using T.L6d
  · simpa only [he] using T.L6e
  · simpa only [he] using T.L6f
  · simpa only [hv] using T.L7
  · obtain ⟨t, c, φ, h1, h2⟩ := T.L8
    exact ⟨t, c, φ, (hc ..).2 h1, fun u hu => h2 _ ((hk u).1 hu)⟩

section
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}

/-! ## 3. The record of the large hosts, with the names of its vertices -/

theorem large_of_names (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {H : HostSys ρ D ω N} (P : Glued H) (y0 : S) (o0 : H.O) (Hs : Host r) (e : (H.host o0).U ≃ Hs.U)
    (P1 : ∀ f, ∃ q ∈ Hs.Ex, ∀ a, (H.host o0).inc f a ↔ Hs.fn (e a) q = 0) (P2 : ∀ q ∈ Hs.Ex, ∃ f, ∀ a, (H.host o0).inc f a ↔ Hs.fn (e a) q = 0)
    (P3 : ∀ i a, (H.host o0).inc (.inl i) a → ¬ (Hs.sideU (e a) ∨ Hs.cubeU (e a))) (b : ℕ)
    (bd : {F : Set (Nm H) | (∃ g o k, o ≠ o0 ∧ F = FQ H g o k) ∨ (∃ u ∈ V0, ∃ p ∈ IN D u, F = FM H p y0) ∨ ∃ Z, Fc X Z ∧ Z ∩ V0 = ∅ ∧ F = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}}.ncard ≤ b) :
    ∃ L : Large Hs G (Nm H) (P.P y0) b, (∀ g, L.act g = sg C H g) ∧ ∀ g u, L.lg (g, u) = .inr (g, ⟨o0, e.symm u⟩) := by
  let lg : G × Hs.U → Nm H := fun x => .inr (x.1, ⟨o0, e.symm x.2⟩)
  have lgi : Function.Injective lg := by
    rintro ⟨g, u⟩ ⟨g', u'⟩ h
    have h := Sum.inr.inj h
    have h1 := congrArg Prod.fst h
    have h2 := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
    exact Prod.ext h1 (e.symm.injective h2)
  have FQe : ∀ g k q, (∀ a, (H.host o0).inc (.inr k) a ↔ Hs.fn (e a) q = 0) → FQ H g o0 k = (fun u => lg (g, u)) '' Hs.zer q := fun g k q hq => by
    ext i; constructor
    · rintro ⟨a, rfl, ha⟩
      exact ⟨e a, (hq a).1 ha, by show (.inr (g, ⟨o0, e.symm (e a)⟩) : Nm H) = _; rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e.symm u, rfl, (hq _).2 (by rw [Equiv.apply_symm_apply]; exact hu)⟩
  refine ⟨{ poly := P.poly y0, lg := lg, inj := lgi, act := sgH C H, act_lg := fun g h u => rfl, act_aut := fun g => sg_comb C P hn g y0, own := fun F hF g u hu hm => ?_, isf := fun g q hq hu => ?_, oth := ?_ }, fun g => rfl, fun g u => rfl⟩
  · rcases (P.facets y0 F).1 hF with ⟨g', o, k, rfl⟩ | ⟨v, hv, p, hp, rfl⟩ | ⟨Z, -, -, rfl⟩
    · obtain ⟨a, ha, hi⟩ := hm
      have ha := Sum.inr.inj ha
      obtain rfl : g = g' := congrArg Prod.fst ha
      obtain rfl : o0 = o := congrArg Sigma.fst (congrArg Prod.snd ha)
      obtain ⟨q, hq, hz⟩ := P1 (.inr k)
      exact ⟨q, hq, FQe g k q hz⟩
    · obtain ⟨h1, h2⟩ : p ∈ IN D (g • H.base o0) ∧ fm ρ D p y0 (vec H y0 (lg (g, u))) = 0 := hm
      obtain ⟨p', hp'⟩ := fm_base C hn H g o0 p h1
      have h2 : fm ρ D p y0 (ac (ρ g).1 ((H.host o0).R (g⁻¹ • y0) (e.symm u))) = 0 := h2
      rw [hp'] at h2
      have := P3 (some p') _ (((H.host o0).table (g⁻¹ • y0) (.inl (some p')) (e.symm u)).1 h2)
      rw [Equiv.apply_symm_apply] at this; exact absurd hu this
    · obtain ⟨a, ha, -⟩ := hm; cases ha
  · obtain ⟨u, hs, hz⟩ := hu
    obtain ⟨f, hf⟩ := P2 q hq
    rcases f with i | k
    · have := P3 i (e.symm u) ((hf _).2 (by rw [Equiv.apply_symm_apply]; exact hz))
      rw [Equiv.apply_symm_apply] at this; exact absurd hs this
    · rw [← FQe g k q hf]; exact (P.facets y0 _).2 (Or.inl ⟨g, o0, k, rfl⟩)
  · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans bd
    rintro F ⟨hF, hno⟩
    rcases (P.facets y0 F).1 hF with ⟨g', o, k, rfl⟩ | h | h
    · by_cases q : o = o0
      · subst q
        obtain ⟨q, hq, hz⟩ := P1 (.inr k)
        exact absurd ⟨g', q, hq, FQe g' k q hz⟩ hno
      · exact Or.inl ⟨g', o, k, q, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)


/-- the system of hosts with the host at `o₀` replaced by `R` -/
noncomputable def putHost (H : HostSys ρ D ω N) (o₀ : H.O) (R : Hosts S (hv D ω (H.base o₀)) (fun (p : IN D (H.base o₀)) y => fm ρ D p.1 y) N) : HostSys ρ D ω N :=
  { O := H.O, fO := H.fO, base := H.base, base_mem := H.base_mem, orb := H.orb, orb_uniq := H.orb_uniq, host := Function.update H.host o₀ R }

theorem putHost_self (H : HostSys ρ D ω N) (o₀ : H.O) (R) : (putHost H o₀ R).host o₀ = R := Function.update_self _ _ _

theorem putHost_ne (H : HostSys ρ D ω N) (o₀ : H.O) (R) (o : H.O) (h : o ≠ o₀) : (putHost H o₀ R).host o = H.host o := Function.update_of_ne h _ _
end

section
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
attribute [local instance] DatX.fQ DatX.fP DatX.fI DatX.fW

/-- the number of the facets of `P_y` that are not facets `q_k = 0` of the hosts at the orbit of `o₀` has a bound that does not depend on the host at `o₀` -/
theorem others_bounded (T : DatX ρ X V0) (H1 : HostSys ρ T.D 40 0) (o₀ : H1.O) (R) (y0 : Basic E0 H0) :
    {Y : Set (Nm (putHost H1 o₀ R)) | (∃ g o k, o ≠ o₀ ∧ Y = FQ (putHost H1 o₀ R) g o k) ∨ (∃ u ∈ V0, ∃ p ∈ IN T.D u, Y = FM (putHost H1 o₀ R) p y0) ∨ ∃ Z, Fc X Z ∧ Z ∩ V0 = ∅ ∧ Y = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}}.ncard
      ≤ Nat.card ((G × Σ q : {q : H1.O // q ≠ o₀}, (H1.host q.1).K) ⊕ T.P ⊕ Set V) := by
  have e : (fun q : {q : H1.O // q ≠ o₀} => ((putHost H1 o₀ R).host q.1).K) = fun q => (H1.host q.1).K := funext fun q => by rw [putHost_ne H1 o₀ R q.1 q.2]
  have e2 : Nat.card ((G × Σ q : {q : H1.O // q ≠ o₀}, (H1.host q.1).K) ⊕ T.P ⊕ Set V) = Nat.card ((G × Σ q : {q : H1.O // q ≠ o₀}, ((putHost H1 o₀ R).host q.1).K) ⊕ T.P ⊕ Set V) :=
    congrArg (fun t : {q : H1.O // q ≠ o₀} → Type => Nat.card ((G × Σ q, t q) ⊕ T.P ⊕ Set V)) e.symm
  rw [e2]
  have : Finite H1.O := Finite.of_fintype _
  have f1 : ∀ q : {q : H1.O // q ≠ o₀}, Finite ((putHost H1 o₀ R).host q.1).K := fun q => Finite.of_fintype _
  let ψ : (G × Σ q : {q : H1.O // q ≠ o₀}, ((putHost H1 o₀ R).host q.1).K) ⊕ T.P ⊕ Set V → Set (Nm (putHost H1 o₀ R)) := fun x => match x with
    | .inl x => FQ (putHost H1 o₀ R) x.1 x.2.1.1 x.2.2
    | .inr (.inl p) => FM (putHost H1 o₀ R) (T.ν p) y0
    | .inr (.inr Z) => {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}
  rw [← Set.ncard_univ]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := ψ) (Set.toFinite _))
  rintro Y (⟨g, o, k, ho, rfl⟩ | ⟨u, hu, p, hp, rfl⟩ | ⟨Z, -, -, rfl⟩)
  · exact ⟨.inl (g, ⟨⟨o, ho⟩, k⟩), trivial, rfl⟩
  · obtain ⟨v, rfl⟩ := (T.φr u).1 hu
    obtain ⟨i, rfl⟩ := (T.hI v p).1 hp
    exact ⟨.inr (.inl _), trivial, rfl⟩
  · exact ⟨.inr (.inr Z), trivial, rfl⟩

/-- the hosts from the construction at one vertex, for all large sizes -/
theorem host_at (T : DatX ρ X V0) (y0 : Basic E0 H0) (v : G × T.Q) (u : V) (hu : T.φ v = u) :
    ∃ Sr : Src r, ∀ N (hN : Sr.L + 10 ≤ N), ∃ (HN : Hosts (Basic E0 H0) (hv T.D 40 u) (fun (p : IN T.D u) y => fm ρ T.D p.1 y) 0) (e : HN.U ≃ (Sr.host N hN).U), N < Nat.card HN.U ∧
      (∀ f, ∃ q ∈ (Sr.host N hN).Ex, ∀ a, HN.inc f a ↔ (Sr.host N hN).fn (e a) q = 0) ∧ (∀ q ∈ (Sr.host N hN).Ex, ∃ f, ∀ a, HN.inc f a ↔ (Sr.host N hN).fn (e a) q = 0) ∧
      ∀ i a, HN.inc (.inl i) a → ¬ ((Sr.host N hN).sideU (e a) ∨ (Sr.host N hN).cubeU (e a)) := by
  subst hu
  obtain ⟨KU, _, D, Γ, O, -, k⟩ := servedX_iff.1 (T.srv v)
  refine ⟨srcSh D O y0, fun N hN => ?_⟩
  have hL : D.L ≤ N := by have : D.L + 10 ≤ N := hN; omega
  obtain ⟨fU, big, own, Hh⟩ := k N N hL hL
  obtain ⟨HN, e1, hx⟩ := host_of T v Hh
  have key : ∃ e : HN.U ≃ ((srcSh D O y0).host N hN).U, (∀ f, ∃ q ∈ ((srcSh D O y0).host N hN).Ex, ∀ a, HN.inc f a ↔ ((srcSh D O y0).host N hN).fn (e a) q = 0) ∧
      (∀ q ∈ ((srcSh D O y0).host N hN).Ex, ∃ f, ∀ a, HN.inc f a ↔ ((srcSh D O y0).host N hN).fn (e a) q = 0) ∧
      ∀ i a, HN.inc (.inl i) a → ¬ (((srcSh D O y0).host N hN).sideU (e a) ∨ ((srcSh D O y0).host N hN).cubeU (e a)) := by
    have fin : Finite (IN T.D (T.φ v)) := Finite.of_surjective (fun i : T.I v => (⟨T.ν (T.r v i), (T.hI v _).2 ⟨i, rfl⟩⟩ : IN T.D (T.φ v))) fun p => by
      obtain ⟨i, hi⟩ := (T.hI v p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩
    let _ : Fintype (IN T.D (T.φ v)) := Fintype.ofFinite _
    have PP := pol_of (HN.cone y0) (chM (r + 3 + 1)) (Equiv.refl _) (h := fun φ => ve ((Sum.elim (fun o : Option (IN T.D (T.φ v)) => o.elim (-hv T.D 40 (T.φ v) y0) fun p => fm ρ T.D p.1 y0) (HN.q y0) φ : Dual ℝ (Eh (r + 3 + 1))))) fun φ z => ve_dot _ z
    obtain ⟨e, he, p1, p2⟩ := facets_Q D O y0 hN (Γ y0) e1 (x := fun a => chM (r + 3 + 1) (HN.R y0 a)) (hx y0) PP
    have tb : ∀ f a, ve ((Sum.elim (fun o : Option (IN T.D (T.φ v)) => o.elim (-hv T.D 40 (T.φ v) y0) fun p => fm ρ T.D p.1 y0) (HN.q y0) f : Dual ℝ (Eh (r + 3 + 1)))) ⬝ᵥ chM (r + 3 + 1) (HN.R y0 a) = 0 ↔ HN.inc f a := fun f a => by
      rw [ve_dot]; exact HN.table y0 f a
    refine ⟨e, fun f => ?_, fun q hq => ?_, fun i a hi => ?_⟩
    · obtain ⟨q, hq, h⟩ := p1 f; exact ⟨q, hq, fun a => (tb f a).symm.trans (h a)⟩
    · obtain ⟨f, h⟩ := p2 q hq; exact ⟨f, fun a => (tb f a).symm.trans (h a)⟩
    · have h0 := (HN.table y0 (.inl i) a).2 hi
      obtain ⟨k, hk⟩ := own y0 (e1 a) (by
        rcases i with _ | p
        · left
          have h0 : -(hv T.D 40 (T.φ v) y0 (HN.R y0 a)) = 0 := h0
          rw [T.hB, hx] at h0; exact neg_eq_zero.1 h0
        · right
          obtain ⟨i, hi⟩ := (T.hI v p.1).1 p.2
          have h0 : fm ρ T.D p.1 y0 (HN.R y0 a) = 0 := h0
          rw [← hi, T.hA, hx] at h0; exact ⟨i, h0⟩)
      rw [← he] at hk
      generalize e a = t at hk ⊢
      rcases t with u | u | ⟨u, _ | _⟩ | (u | u) | u
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · exact absurd hk (by simp [nmE])
      · rintro (h | h) <;> exact h

  obtain ⟨e, P1, P2, P3⟩ := key
  exact ⟨HN, e, by rw [Nat.card_congr e1, Nat.card_eq_fintype_card]; exact big, P1, P2, P3⟩

/-- hosts whose facets are the vertices of the polytope `Q` of the construction have a large layout -/
theorem layout_of_host {u : V} {D : CutData G X V0} [Finite (IN D u)] (y0 : Basic E0 H0) (HN : Hosts (Basic E0 H0) (hv D 40 u) (fun (p : IN D u) y => fm ρ D p.1 y) 0) {Sr : Src r} {N : ℕ} {hN : Sr.L + 10 ≤ N} (e : HN.U ≃ (Sr.host N hN).U)
    (P1 : ∀ f, ∃ q ∈ (Sr.host N hN).Ex, ∀ a, HN.inc f a ↔ (Sr.host N hN).fn (e a) q = 0) (P2 : ∀ q ∈ (Sr.host N hN).Ex, ∃ f, ∀ a, HN.inc f a ↔ (Sr.host N hN).fn (e a) q = 0)
    (P3 : ∀ i a, HN.inc (.inl i) a → ¬ ((Sr.host N hN).sideU (e a) ∨ (Sr.host N hN).cubeU (e a))) {b : ℕ} (F : (Sr.host N hN).Facts b) (hb : PL.HostP.bW Sr ≤ b) :
    IsLargeLayout (fun φ => ∃ o, φ = .inl o) HN.inc (Sr.host N hN).N b (Sr.host N hN).f (fun t => e.symm (.a t)) (fun c => e.symm (.b c)) (fun i => e.symm (.c i true)) fun i => e.symm (.c i false) := by
  let Ho := Sr.host N hN
  let Z : Option (IN D u) ⊕ HN.K → Ho.U → Prop := fun φ w => HN.inc φ (e.symm w)
  have Q1 : ∀ φ, ∃ q ∈ Ho.Ex, ∀ w, Z φ w ↔ Ho.fn w q = 0 := fun φ => by
    obtain ⟨q, hq, h⟩ := P1 φ
    exact ⟨q, hq, fun w => (h _).trans (by rw [Equiv.apply_symm_apply])⟩
  have Q2 : ∀ q ∈ Ho.Ex, ∃ φ, ∀ w, Z φ w ↔ Ho.fn w q = 0 := fun q hq => by
    obtain ⟨φ, h⟩ := P2 q hq
    exact ⟨φ, fun w => (h _).trans (by rw [Equiv.apply_symm_apply])⟩
  have inj : ∀ φ φ', (∀ w, Z φ w ↔ Z φ' w) → φ = φ' := fun φ φ' h => by
    by_contra k
    obtain ⟨c, hc⟩ := ((HN.cone y0).facet φ).2 _ fun a ha => (HN.table y0 φ' a).2 (by
      have := (h (e a)).1 (by show HN.inc φ _; rw [Equiv.symm_apply_apply]; exact (HN.table y0 φ a).1 ha)
      change HN.inc φ' _ at this; rwa [Equiv.symm_apply_apply] at this)
    exact (HN.cone y0).distinct φ φ' k c hc
  have Sf := PL.HostP.strat_of Q1 Q2 F inj (fun φ => ∃ o, φ = .inl o) (by
    rintro _ ⟨o, rfl⟩ w hw
    have := P3 o _ hw; rwa [Equiv.apply_symm_apply] at this) (PL.HostP.x_zero Sr hN) (PL.HostP.x_low Sr hN) (PL.HostP.x_high Sr hN) ((PL.HostP.mixed_le Sr hN).trans hb)
  have two : 2 ≤ Ho.N := le_trans (by have : Sr.L + 10 ≤ N := hN; omega) (le_refl N)
  have := layout_rename (layout_of Sf two Ho.f1) (e.trans (PL.HostP.nmEq Ho))
  have e0 : (fun φ a => PL.HostP.Zn Ho Z φ ((e.trans (PL.HostP.nmEq Ho)) a)) = HN.inc := by
    funext φ a
    show HN.inc φ (e.symm ((PL.HostP.nmEq Ho).symm ((PL.HostP.nmEq Ho) (e a)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [e0] at this
  exact this

/-- **Section 4.2, first paragraph**, for the cuts `D` and the integer `ω`: there are hosts, and for any hosts `H₁` and each orbit `o₀` there are numbers `f`, `k`, `N₀` such that for each `N ≥ N₀` the family at `v₀ = H₁.base o₀` has hosts `R`
with more than `N` vertices and with a large layout with the numbers `(N, k, f)`; with these hosts at `v₀` the polytopes `P_y` exist, `s` is injective, all `F(t,c,J)` are facets of `P`, and the equation (4.1), its converse and the Steps 4.a to 4.e hold at each point `y₀`. -/
def LargeHosts (C : Carrier ρ X V0) (D : CutData G X V0) (ω : ℕ) : Prop :=
  Nonempty (HostSys ρ D ω 0) ∧ ∀ (H₁ : HostSys ρ D ω 0) (o₀ : H₁.O), ∃ f k N₀ : ℕ, 1 ≤ f ∧ ∀ N, N₀ ≤ N →
      ∃ R : Hosts (Basic E0 H0) (hv D ω (H₁.base o₀)) (fun (p : IN D (H₁.base o₀)) y => fm ρ D p.1 y) 0,
        N < Nat.card ((putHost H₁ o₀ R).host o₀).U ∧
        ∃ (h : Host r) (a : Fin (h.N + 101 + h.f) → ((putHost H₁ o₀ R).host o₀).U) (b : Fin (h.N + 101) → ((putHost H₁ o₀ R).host o₀).U) (s s' : Fin r → ((putHost H₁ o₀ R).host o₀).U), h.N = N ∧ h.f = f ∧
          IsLargeLayout (fun φ => ∃ o, φ = .inl o) ((putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
          Nonempty (Glued (putHost H₁ o₀ R)) ∧ Function.Injective (sg C (putHost H₁ o₀ R)) ∧
          ∀ P : Glued (putHost H₁ o₀ R),
            (∀ φ t c J, ContainsCorner ((putHost H₁ o₀ R).host o₀).inc a b s s' φ t c J → ∃ q, φ = .inr q ∧ ∀ g y, IsFacet (P.P y) (FQ (putHost H₁ o₀ R) g o₀ q)) ∧
            ∀ y₀ : Basic E0 H0, ∃ L : Large h G (Nm (putHost H₁ o₀ R)) (P.P y₀) k, (∀ g, L.act g = sg C (putHost H₁ o₀ R) g) ∧
              (∀ g t, L.lg (g, .a t) = .inr (g, ⟨o₀, a t⟩)) ∧ (∀ g c, L.lg (g, .b c) = .inr (g, ⟨o₀, b c⟩)) ∧ (∀ g i, L.lg (g, .c i true) = .inr (g, ⟨o₀, s i⟩)) ∧ (∀ g i, L.lg (g, .c i false) = .inr (g, ⟨o₀, s' i⟩)) ∧
              NamelessShapes.Remarks.SectionFourTwo L

/-- Section 4.2, first paragraph, for the cuts of each choice `T`. -/
theorem largeHosts_of (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (T : DatX ρ X V0) (y₀ : Basic E0 H0) : LargeHosts C T.D 40 := by
  have hne : (Basic E0 H0).Nonempty := ⟨_, y₀.2⟩
  refine ⟨?_, fun H₁ o₀ => ?_⟩
  · obtain ⟨Sr, b, N0, K⟩ := steps_ex C hne hn T y₀
    obtain ⟨H, -⟩ := K (max (Sr.L + 10) N0) (le_max_left _ _) (le_max_right _ _)
    exact ⟨H⟩
  obtain ⟨v, hv⟩ := (T.φr _).1 (H₁.base_mem o₀)
  obtain ⟨Sr, K⟩ := host_at T y₀ v _ hv
  obtain ⟨b0, hb⟩ := Src.lem_facts Sr
  let k := max (max b0 (PL.HostP.bW Sr)) (Nat.card ((G × Σ q : {q : H₁.O // q ≠ o₀}, (H₁.host q.1).K) ⊕ T.P ⊕ Set V))
  have k1 : b0 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : PL.HostP.bW Sr ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have fin : Finite (IN T.D (H₁.base o₀)) := by
    rw [← hv]
    exact Finite.of_surjective (fun i : T.I v => (⟨T.ν (T.r v i), (T.hI v _).2 ⟨i, rfl⟩⟩ : IN T.D (T.φ v))) fun p => by
      obtain ⟨i, hi⟩ := (T.hI v p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩
  refine ⟨Sr.f, k, max (Sr.L + 10) (2 ^ (r + 8) * (k + 1)), Sr.f1, fun N hN' => ?_⟩
  have hN : Sr.L + 10 ≤ N := (le_max_left _ _).trans hN'
  have big : 2 ^ (r + 8) * (k + 1) ≤ N := (le_max_right _ _).trans hN'
  have F : (Sr.host N hN).Facts k := PL.HostP.facts_mono (hb N hN ((Nat.mul_le_mul_left _ (by omega)).trans big)).2.2.1 k1 big
  obtain ⟨R, e, c, P1, P2, P3⟩ := K N hN
  have key : ∃ e : ((putHost H₁ o₀ R).host o₀).U ≃ (Sr.host N hN).U, N < Nat.card ((putHost H₁ o₀ R).host o₀).U ∧
      (∀ f, ∃ q ∈ (Sr.host N hN).Ex, ∀ a, ((putHost H₁ o₀ R).host o₀).inc f a ↔ (Sr.host N hN).fn (e a) q = 0) ∧ (∀ q ∈ (Sr.host N hN).Ex, ∃ f, ∀ a, ((putHost H₁ o₀ R).host o₀).inc f a ↔ (Sr.host N hN).fn (e a) q = 0) ∧
      ∀ i a, ((putHost H₁ o₀ R).host o₀).inc (.inl i) a → ¬ ((Sr.host N hN).sideU (e a) ∨ (Sr.host N hN).cubeU (e a)) := by
    rw [putHost_self H₁ o₀ R]; exact ⟨e, c, P1, P2, P3⟩
  clear e c P1 P2 P3
  obtain ⟨e, c, P1, P2, P3⟩ := key
  have lay := layout_of_host (u := H₁.base o₀) y₀ ((putHost H₁ o₀ R).host o₀) e P1 P2 P3 F k2
  refine ⟨R, c, Sr.host N hN, _, _, _, _, rfl, rfl, lay, gluedX_ex C nf hn ga ρr T _, sg_inj C y₀ _, fun P => ⟨fun φ t c J h => ?_, ?_⟩⟩
  · rcases φ with o | q
    · exact absurd rfl ((lay.L2 _ ⟨o, rfl⟩ _ h.2.1).1 t)
    · exact ⟨q, rfl, fun g y => (P.facets y _).2 (.inl ⟨g, o₀, q, rfl⟩)⟩
  · intro y₀
    obtain ⟨L, l1, l2⟩ := large_of_names C hn P y₀ o₀ _ e P1 P2 P3 k ((others_bounded T H₁ o₀ R y₀).trans (le_max_right _ _))
    exact ⟨L, l1, fun g t => l2 g _, fun g t => l2 g _, fun g t => l2 g _, fun g t => l2 g _, NamelessShapes.Remarks.sectionFourTwo F L⟩

/-- **Section 4.2, first paragraph, for the hosts themselves.** -/
theorem large_hosts_with_layout (cl' : IsClosed (Basic E0 H0)) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (y₀ : Basic E0 H0) :
    ∃ D : CutData G X V0, Nonempty (HostSys ρ D 40 0) ∧ ∀ (H₁ : HostSys ρ D 40 0) (o₀ : H₁.O), ∃ f k N₀ : ℕ, 1 ≤ f ∧ ∀ N, N₀ ≤ N →
      ∃ R : Hosts (Basic E0 H0) (hv D 40 (H₁.base o₀)) (fun (p : IN D (H₁.base o₀)) y => fm ρ D p.1 y) 0,
        N < Nat.card ((putHost H₁ o₀ R).host o₀).U ∧
        ∃ (h : Host r) (a : Fin (h.N + 101 + h.f) → ((putHost H₁ o₀ R).host o₀).U) (b : Fin (h.N + 101) → ((putHost H₁ o₀ R).host o₀).U) (s s' : Fin r → ((putHost H₁ o₀ R).host o₀).U), h.N = N ∧ h.f = f ∧
          IsLargeLayout (fun φ => ∃ o, φ = .inl o) ((putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
          Nonempty (Glued (putHost H₁ o₀ R)) ∧ Function.Injective (sg C (putHost H₁ o₀ R)) ∧
          ∀ P : Glued (putHost H₁ o₀ R),
            (∀ φ t c J, ContainsCorner ((putHost H₁ o₀ R).host o₀).inc a b s s' φ t c J → ∃ q, φ = .inr q ∧ ∀ g y, IsFacet (P.P y) (FQ (putHost H₁ o₀ R) g o₀ q)) ∧
            ∃ L : Large h G (Nm (putHost H₁ o₀ R)) (P.P y₀) k, (∀ g, L.act g = sg C (putHost H₁ o₀ R) g) ∧
              (∀ g t, L.lg (g, .a t) = .inr (g, ⟨o₀, a t⟩)) ∧ (∀ g c, L.lg (g, .b c) = .inr (g, ⟨o₀, b c⟩)) ∧ (∀ g i, L.lg (g, .c i true) = .inr (g, ⟨o₀, s i⟩)) ∧ (∀ g i, L.lg (g, .c i false) = .inr (g, ⟨o₀, s' i⟩)) ∧
              NamelessShapes.Remarks.SectionFourTwo L := by
  obtain ⟨T⟩ := datX_ex (by omega) cl' ⟨_, y₀.2⟩ C nf hn ga
  obtain ⟨h0, h⟩ := largeHosts_of C nf hn ga ρr T y₀
  refine ⟨T.D, h0, fun H₁ o₀ => ?_⟩
  obtain ⟨f, k, N₀, f1, h⟩ := h H₁ o₀
  refine ⟨f, k, N₀, f1, fun N hN => ?_⟩
  obtain ⟨R, hR, hh, a, b, s, s', e1, e2, lay, ne, inj, hP⟩ := h N hN
  exact ⟨R, hR, hh, a, b, s, s', e1, e2, lay, ne, inj, fun P => ⟨(hP P).1, (hP P).2 y₀⟩⟩
end
end NamelessShapes.LargeLayoutHosts
end
