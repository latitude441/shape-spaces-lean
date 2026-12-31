/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Algebraic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: group fine

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Set Topology Filter Metric

open PU6 (IsPolytope IsFace)

open PT4.Syd (Ed pE In0)

namespace PL.N1

section

variable {d : ℕ}

/-- all coordinates are in K -/
def KC (K : IntermediateField ℚ ℝ) (x : Ed d) : Prop := ∀ k, x k ∈ K

theorem near (K : IntermediateField ℚ ℝ) (hd : 0 < d) (x : Ed d) (hx : ‖x‖ = 1) {ε : ℝ} (e0 : 0 < ε) : ∃ y : Ed d, ‖y‖ = 1 ∧ KC K y ∧ ‖y - x‖ < ε := by
  let e1 : Ed d := EuclideanSpace.single ⟨0, hd⟩ 1
  have n1 : ‖e1‖ = 1 := by simp [e1]
  have k1 : KC K e1 := fun k => by
    show (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Fin d → ℝ) k ∈ K
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  by_cases h : x = e1
  · exact ⟨e1, n1, k1, by rw [h, sub_self, norm_zero]; exact e0⟩
  let t0 : Fin d → ℝ := fun k => e1 k - x k
  have pt0 : pE t0 = e1 - x := by ext k; rfl
  have t00 : pE t0 ≠ 0 := fun q => h (sub_eq_zero.1 (pt0.symm.trans q)).symm
  let R : (Fin d → ℝ) → Ed d := fun t => e1 - (2 * inner ℝ (pE t) e1 / inner ℝ (pE t) (pE t)) • pE t
  have pc : Continuous (pE : (Fin d → ℝ) → Ed d) := PiLp.continuous_toLp 2 _
  have R0 : R t0 = x := by
    have h1 : inner ℝ e1 e1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
    have h2 : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    have h3 : 2 * inner ℝ (pE t0) e1 = inner ℝ (pE t0) (pE t0) := by
      rw [pt0, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, real_inner_comm e1 x]; ring
    show e1 - (2 * inner ℝ (pE t0) e1 / inner ℝ (pE t0) (pE t0)) • pE t0 = x
    rw [h3, div_self (inner_self_ne_zero.2 t00), one_smul, pt0, sub_sub_cancel]
  have Rc : ContinuousAt R t0 := by
    have a1 : ContinuousAt (fun t => 2 * inner ℝ (pE t) e1) t0 := (continuous_const.mul (pc.inner continuous_const)).continuousAt
    have a2 : ContinuousAt (fun t => inner ℝ (pE t) (pE t)) t0 := (pc.inner pc).continuousAt
    have a3 := (a1.div a2 (inner_self_ne_zero.2 t00)).smul pc.continuousAt
    exact (continuousAt_const (y := e1)).sub a3
  have ev : ∀ᶠ t in 𝓝 t0, ‖R t - x‖ < ε ∧ pE t ≠ 0 := by
    refine Filter.Eventually.and ?_ (pc.continuousAt.eventually_ne t00)
    have := Metric.tendsto_nhds.1 Rc.tendsto ε e0
    rw [R0] at this
    exact this.mono fun t ht => by rwa [dist_eq_norm] at ht
  have dn : DenseRange (Pi.map fun _ : Fin d => ((↑) : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨U, hU, Uo, Ut⟩ := _root_.mem_nhds_iff.1 ev
  obtain ⟨q, hq⟩ := dn.exists_mem_open Uo ⟨t0, Ut⟩
  obtain ⟨h1, h2⟩ := hU hq
  set t : Fin d → ℝ := Pi.map (fun _ : Fin d => ((↑) : ℚ → ℝ)) q
  have tK : ∀ k, t k ∈ K := fun k => by
    show ((q k : ℚ) : ℝ) ∈ K
    exact_mod_cast K.algebraMap_mem (q k)
  have ip : ∀ a b : Ed d, KC K a → KC K b → inner ℝ a b ∈ K := fun a b ha hb => by
    rw [PiLp.inner_apply]
    exact sum_mem fun k _ => mul_mem (hb k) (ha k)
  refine ⟨R t, ?_, fun k => ?_, h1⟩
  · have h3 : ‖R t‖ ^ 2 = 1 := by
      have q0 : inner ℝ (pE t) (pE t) ≠ (0 : ℝ) := inner_self_ne_zero.2 h2
      show ‖e1 - (2 * inner ℝ (pE t) e1 / inner ℝ (pE t) (pE t)) • pE t‖ ^ 2 = 1
      rw [norm_sub_sq_real, n1, norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (pE t), inner_smul_right, real_inner_comm (pE t) e1, Real.norm_eq_abs, sq_abs]
      field_simp; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  · show e1 k - (2 * inner ℝ (pE t) e1 / inner ℝ (pE t) (pE t)) * t k ∈ K
    refine sub_mem (k1 k) (mul_mem (div_mem (mul_mem ?_ (ip _ _ tK k1)) (ip _ _ tK tK)) (tK k))
    exact_mod_cast K.algebraMap_mem (2 : ℚ)

theorem near_inf (K : IntermediateField ℚ ℝ) (hd : 2 ≤ d) (x : Ed d) (hx : ‖x‖ = 1) {ε : ℝ} (e0 : 0 < ε) : {y : Ed d | ‖y‖ = 1 ∧ KC K y ∧ ‖y - x‖ < ε}.Infinite := by
  intro hf
  let X := sphere (0 : Ed d) 1
  have cX : IsConnected X := isConnected_sphere (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Fintype.card_fin]; exact_mod_cast hd) 0 zero_le_one
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 cX
  let x' : X := ⟨x, by simp [X, hx]⟩
  have : Nontrivial X := ⟨⟨x', ⟨-x, by simp [X, hx]⟩, fun q => by
    have h1 : x = -x := congrArg Subtype.val q
    have h2 : x = 0 := (smul_eq_zero.1 ((two_smul ℝ x).trans (add_eq_zero_iff_eq_neg.2 h1))).resolve_left two_ne_zero
    rw [h2, norm_zero] at hx; exact zero_ne_one hx⟩⟩
  have dn : Dense {y : X | KC K y.1} := by
    rw [Metric.dense_iff]
    intro y r r0
    obtain ⟨z, z1, z2, z3⟩ := near K (by omega) y.1 (by simpa [X] using y.2) r0
    exact ⟨⟨z, by simpa [X] using z1⟩, by rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]; exact z3, z2⟩
  have fin : {y : X | KC K y.1 ∧ ‖y.1 - x‖ < ε}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) (hf.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa [X] using y.2, h1, h2⟩
  obtain ⟨z, z1, z2⟩ := (Metric.dense_iff.1 (dn.sdiff_finite fin)) x' ε e0
  refine z2.2 ⟨z2.1, ?_⟩
  rwa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at z1

variable {G : Type} [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d))

theorem free_pt (hd : 0 < d) (ρi : Function.Injective ρ) : ∃ x : Ed d, ‖x‖ = 1 ∧ ∀ g, g ≠ 1 → ρ g x ≠ x := by
  classical
  have := Fintype.ofFinite G
  let e1 : Ed d := EuclideanSpace.single ⟨0, hd⟩ 1
  have e10 : e1 ≠ 0 := fun q => by have : ‖e1‖ = 1 := by simp [e1]
                                   rw [q, norm_zero] at this; exact zero_ne_one this
  let W : Option {g : G // g ≠ 1} → Submodule ℝ (Ed d) := fun o => o.elim ⊥ fun g => LinearMap.ker ((ρ g.1).toLinearEquiv.toLinearMap - LinearMap.id)
  have hW : ∀ o, W o ≠ ⊤ := by
    rintro (_ | g) q
    · exact e10 ((Submodule.mem_bot ℝ).1 (show e1 ∈ (⊥ : Submodule ℝ (Ed d)) from (show (⊥ : Submodule ℝ (Ed d)) = ⊤ from q) ▸ trivial))
    · refine g.2 (ρi ((LinearIsometryEquiv.ext fun x => ?_).trans (map_one ρ).symm))
      have : x ∈ W (some g) := q ▸ trivial
      exact sub_eq_zero.1 (LinearMap.mem_ker.1 this)
  have := Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image W) (by simpa using hW)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.iUnion_exists, Set.iUnion_iUnion_eq', Set.mem_iUnion, not_exists, SetLike.mem_coe] at hx
  have x0 : x ≠ 0 := fun q => hx none ((Submodule.mem_bot ℝ).2 q)
  refine ⟨(‖x‖)⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x0)], fun g g1 h => hx (some ⟨g, g1⟩) ?_⟩
  rw [map_smul] at h
  exact LinearMap.mem_ker.2 (sub_eq_zero.2 (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 x0)) h))

/--
A POLYTOPE Q WITH A FINE BOUNDARY (a step of the proof of Lemma lem:base).
SOURCE. the |G|M points g p_i are different.
HAND PROOF. the mirror images of e_1 for rational mirrors are rational and dense (`near`); so infinitely many of them are near x (`near_inf`). Take p_1, .., p_M among them, so near to x that ρ(g)p_i = ρ(h)p_k gives g = h and then i = k. Let η be smaller than all distances of different points ρ(g)p_i. Let V be the set of all ±ρ(g)b. It is invariant, lies on the sphere (so its points are the vertices of their hull), and it is symmetric, so 0 is an inner point. Let Z be a proper face, n the vector with n·a ≤ 1 on V and = 1 exactly on Z, and c = n/|n|. For b in B with |b - c| < η/4 and a in Z we have c·b ≤ c·a, so |a - c| ≤ |b - c| < η/4. So two points of Z have a distance < η/2.
FIDELITY. The Lean set V is symmetric (±) in the place of the condition that B contains ±e_i; this only adds vertices. The claim is stated for all proper faces, so for the facets. -/
theorem fine_poly (hd : 2 ≤ d) (ρi : Function.Injective ρ) (K : IntermediateField ℚ ℝ) (hK : ∀ g x, KC K x → KC K (ρ g x)) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (pm : G →* Equiv.Perm V) (p : Fin M → V), IsPolytope v ∧ (∀ a k, v a k ∈ K) ∧ (∀ g a, ρ g (pE (v a)) = pE (v (pm g a))) ∧ (∀ a, ∃ b, v b = -v a) ∧
      ∀ Z, IsFace v Z → Z ≠ univ → ∀ g h i k, pm g (p i) ∈ Z → pm h (p k) ∈ Z → g = h ∧ i = k := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨x, x1, xf⟩ := free_pt ρ (by omega) ρi
  obtain ⟨ε, e1, e0⟩ : ∃ ε : ℝ, (∀ g : G, g ≠ 1 → 2 * ε < ‖ρ g x - x‖) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : G, g ≠ 1 → 2 * ε < ‖ρ g x - x‖ := by
      refine eventually_all.2 fun g => ?_
      by_cases g1 : g = 1
      · exact .of_forall fun _ q => absurd g1 q
      · have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        exact (h2.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (xf g g1)))).mono fun _ h _ => h
    exact (h1.and self_mem_nhdsWithin).exists
  have : Infinite {y : Ed d | ‖y‖ = 1 ∧ KC K y ∧ ‖y - x‖ < ε} := (near_inf K hd x x1 e0).to_subtype
  let q0 := Infinite.natEmbedding {y : Ed d | ‖y‖ = 1 ∧ KC K y ∧ ‖y - x‖ < ε}
  let p0 : Fin M → Ed d := fun i => (q0 i).1
  have p1 : ∀ i, ‖p0 i‖ = 1 ∧ KC K (p0 i) ∧ ‖p0 i - x‖ < ε := fun i => (q0 i).2
  have pf : ∀ g h i k, ρ g (p0 i) = ρ h (p0 k) → g = h ∧ i = k := fun g h i k e => by
    have h1 : ρ (h⁻¹ * g) (p0 i) = p0 k := by
      rw [map_mul]; show ρ h⁻¹ (ρ g (p0 i)) = _
      rw [e]; show (ρ h⁻¹ * ρ h) (p0 k) = _; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : h⁻¹ * g = 1 := by
      by_contra q
      have h3 := e1 _ q
      have h4 : ‖ρ (h⁻¹ * g) x - x‖ ≤ ‖ρ (h⁻¹ * g) x - ρ (h⁻¹ * g) (p0 i)‖ + ‖p0 k - x‖ := by rw [h1]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev x] at h4
      linarith [(p1 i).2.2, (p1 k).2.2]
    refine ⟨(inv_mul_eq_one.1 h2).symm, ?_⟩
    rw [h2, map_one] at h1
    exact Fin.ext (q0.injective (Subtype.ext h1))
  obtain ⟨η, n1, n0⟩ : ∃ η : ℝ, (∀ a b : G × Fin M, a ≠ b → η < ‖ρ a.1 (p0 a.2) - ρ b.1 (p0 b.2)‖) ∧ 0 < η := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ a b : G × Fin M, a ≠ b → η < ‖ρ a.1 (p0 a.2) - ρ b.1 (p0 b.2)‖ := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases ab : a = b
      · exact .of_forall fun _ q => absurd ab q
      · have h2 : 0 < ‖ρ a.1 (p0 a.2) - ρ b.1 (p0 b.2)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ab (Prod.ext (pf _ _ _ _ e).1 (pf _ _ _ _ e).2))
        exact ((eventually_lt_nhds h2).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact (h1.and self_mem_nhdsWithin).exists
  -- the net
  obtain ⟨B, B1, Bf, B2⟩ := Metric.finite_approx_of_totallyBounded (s := {y : Ed d | ‖y‖ = 1 ∧ KC K y}) ((isCompact_sphere (0 : Ed d) 1).totallyBounded.subset fun y hy => by simpa using hy.1) (η / 8) (by positivity)
  have net : ∀ c : Ed d, ‖c‖ = 1 → ∃ b ∈ B, ‖b - c‖ < η / 4 := fun c hc => by
    obtain ⟨y, y1, y2, y3⟩ := near K (by omega) c hc (show 0 < η / 8 by positivity)
    obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.1 (B2 ⟨y1, y2⟩)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h
    exact ⟨b, hb, by linarith [norm_sub_le_norm_sub_add_norm_sub b y c]⟩
  let e : Fin d → Ed d := fun k => EuclideanSpace.single k 1
  have ek : ∀ k, ‖e k‖ = 1 ∧ KC K (e k) := fun k => ⟨by simp [e], fun j => by
    show (Pi.single k (1 : ℝ) : Fin d → ℝ) j ∈ K
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]⟩
  let C : Set (Ed d) := B ∪ (range p0 ∪ range e)
  have Cf : C.Finite := Bf.union ((finite_range _).union (finite_range _))
  have C1 : ∀ y ∈ C, ‖y‖ = 1 ∧ KC K y := by
    rintro y (h | ⟨i, rfl⟩ | ⟨k, rfl⟩)
    exacts [B1 h, ⟨(p1 i).1, (p1 i).2.1⟩, ek k]
  let F : G × Bool × C → Ed d := fun q => (if q.2.1 then (1 : ℝ) else -1) • ρ q.1 q.2.2.1
  have : Finite C := Cf
  let W : Set (Ed d) := range F
  have fW : Finite W := finite_range F
  have : Fintype W := Fintype.ofFinite _
  have W1 : ∀ y ∈ W, ‖y‖ = 1 ∧ KC K y := by
    rintro _ ⟨⟨g, b, c⟩, rfl⟩
    have h1 := C1 _ c.2
    refine ⟨?_, fun k => ?_⟩
    · show ‖(if b then (1 : ℝ) else -1) • ρ g c.1‖ = 1
      rw [norm_smul, LinearIsometryEquiv.norm_map, h1.1]; cases b <;> simp
    · show (if b then (1 : ℝ) else -1) * ρ g c.1 k ∈ K
      refine mul_mem ?_ (hK g _ h1.2 k); cases b
      exacts [neg_mem (one_mem _), one_mem _]
  have Wn : ∀ y ∈ W, -y ∈ W := by
    rintro _ ⟨⟨g, b, c⟩, rfl⟩
    refine ⟨⟨g, !b, c⟩, ?_⟩
    show (if !b then (1 : ℝ) else -1) • _ = -((if b then (1 : ℝ) else -1) • _)
    rw [← neg_smul]; congr 1; cases b <;> norm_num
  have WG : ∀ g, ∀ y ∈ W, ρ g y ∈ W := by
    rintro g _ ⟨⟨h, b, c⟩, rfl⟩
    refine ⟨⟨g * h, b, c⟩, ?_⟩
    show _ • ρ (g * h) _ = ρ g (_ • ρ h _); rw [map_smul, map_mul]; rfl
  have CW : ∀ y ∈ C, y ∈ W := fun y hy => ⟨⟨1, true, ⟨y, hy⟩⟩, by show (if true then (1 : ℝ) else -1) • ρ 1 _ = _; rw [map_one]; simp⟩
  let act : MulAction G W :=
    { smul := fun g y => ⟨ρ g y.1, WG g _ y.2⟩
      one_smul := fun y => Subtype.ext (by show ρ 1 y.1 = y.1; rw [map_one]; rfl)
      mul_smul := fun g h y => Subtype.ext (by show ρ (g * h) y.1 = ρ g (ρ h y.1); rw [map_mul]; rfl) }
  let v : W → Fin d → ℝ := fun a k => a.1 k
  have vE : ∀ a, pE (v a) = a.1 := fun a => by ext k; rfl
  have neg : ∀ a : W, ∃ b : W, v b = -v a := fun a => ⟨⟨_, Wn _ a.2⟩, rfl⟩
  have dp : ∀ a b : W, ∑ k, a.1 k * v b k = inner ℝ a.1 b.1 := fun a b => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv : IsPolytope v := by
    refine ⟨PT4.Syd.span_neg neg (fun k => ⟨⟨e k, CW _ (.inr (.inr ⟨k, rfl⟩))⟩, 1, one_ne_zero, ?_⟩) (by omega), PT4.Syd.ci_face fun a => ?_⟩
    · rw [one_smul]; rfl
    · have key : ∀ b : W, 1 + ∑ k, -a.1 k * v b k = ‖a.1 - b.1‖ ^ 2 / 2 := fun b => by
        rw [norm_sub_sq_real, (W1 _ a.2).1, (W1 _ b.2).1, ← dp]
        simp only [neg_mul, Finset.sum_neg_distrib]; ring
      refine ⟨1, fun k => -a.1 k, fun b => by rw [key]; positivity, ?_⟩
      ext b
      show b = a ↔ 1 + ∑ k, -a.1 k * v b k = 0
      rw [key]
      constructor
      · rintro rfl; rw [sub_self, norm_zero]; norm_num
      · intro h
        have : ‖a.1 - b.1‖ = 0 := by nlinarith [norm_nonneg (a.1 - b.1)]
        exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  let P : Fin M → W := fun i => ⟨p0 i, CW _ (.inr (.inl ⟨i, rfl⟩))⟩
  refine ⟨W, inferInstance, v, MulAction.toPermHom G W, P, hv, fun a k => (W1 _ a.2).2 k, fun g a => ?_, neg, fun Z hZ hp g h i k ha hb => ?_⟩
  · rw [vE, vE]; rfl
  · obtain ⟨ν, hν⟩ := PT4.Syd.nu_ex (PT4.Syd.in0_neg hv neg) hZ hp
    let n : Ed d := (InnerProductSpace.toDual ℝ (Ed d)).symm (LinearMap.toContinuousLinearMap ν)
    have hn : ∀ y, inner ℝ n y = ν y := fun y => InnerProductSpace.toDual_symm_apply
    have n00 : n ≠ 0 := fun q => by
      have := (hν _).2.2 ha
      rw [← hn, q, inner_zero_left] at this; exact zero_ne_one this
    have np : 0 < ‖n‖ := norm_pos_iff.2 n00
    let c : Ed d := (‖n‖)⁻¹ • n
    have c1 : ‖c‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ np.ne']
    obtain ⟨b, bB, hbc⟩ := net c c1
    have b1 : ‖b‖ = 1 := (B1 bB).1
    have close : ∀ a : W, a ∈ Z → ‖a.1 - c‖ < η / 4 := fun a ha => by
      have h1 := (hν a).2.2 ha
      have h2 := (hν ⟨b, CW _ (.inl bB)⟩).1
      rw [vE, ← hn] at h1 h2
      have h3 : inner ℝ b c ≤ inner ℝ a.1 c := by
        rw [real_inner_comm, real_inner_comm c a.1]
        show inner ℝ ((‖n‖)⁻¹ • n) b ≤ inner ℝ ((‖n‖)⁻¹ • n) a.1
        rw [real_inner_smul_left, real_inner_smul_left, h1]
        exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 np).le
      have h4 : ‖a.1 - c‖ ^ 2 ≤ ‖b - c‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, (W1 _ a.2).1, b1]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4 |>.trans_lt hbc
    by_contra q
    have h1 : η < ‖ρ g (p0 i) - ρ h (p0 k)‖ := n1 (g, i) (h, k) fun e => q (Prod.mk.inj e)
    have ap : ∀ g i, (MulAction.toPermHom G W g (P i) : W).1 = ρ g (p0 i) := fun _ _ => rfl
    have h2 := close (MulAction.toPermHom G W g (P i)) ha
    have h3 := close (MulAction.toPermHom G W h (P k)) hb
    rw [ap] at h2 h3
    have h4 := norm_sub_le_norm_sub_add_norm_sub (ρ g (p0 i)) c (ρ h (p0 k))
    rw [norm_sub_rev c] at h4
    linarith

end

end PL.N1
