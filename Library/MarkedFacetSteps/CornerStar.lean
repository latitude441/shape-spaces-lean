/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Good
public import Library.FacetFamilyDim.State
public import Library.Family.Host
public import Library.MarkedFacetSteps.StarFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
simp_near. For sets X, Y of inequalities: if their linear parts are independent, they stay independent. If not, X and Y are not tight at a point of T; Y is not empty, so points with Y tight stay in one compact box for near data, and by compactness X, Y are not tight for near data.

starw. A tight cut of the edge a at a point with last coordinate t > 0 gives Σ z ≤ t/l on the coordinates of the corner of a, so the axis coordinate of a is ≥ (ω - 1/l) t, and the cuts of the other edges are > 0, because l ω > 2. So the tight forms are those of one corner T, which is simple, or coordinates only.

good_vectors. (As in the paper; it has a rational list p, and g_p takes this star to the star at v for the rational vectors a(p). Being good is an open condition on the vectors, so for finitely many v there is a common rational choice.

Definitions. `Simp`: T(b) = {z ≥ 0, ⟨a^r, z⟩ ≥ b_r} is simple: at each of its points the linear parts of the tight inequalities are independent. `lp`: The linear parts of the inequalities z_s ≥ 0, s in X, and ⟨a^r, z⟩ ≥ b_r, r in Y. `Tt`: a point where the inequalities X, Y are tight. `Tw`: What the star at a vertex uses of the vectors of one edge: entries ≥ l, T simple, each a^r gives a facet. `hw`: The form Σ z_H - ω. `Frw`: The frame of a list of forms. `ccw`: The numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis. `ttw`: The table of a list of forms.

=== STATEMENTS
* tw_near : Vectors near a corner list have the same properties
* good_one : One corner
* good_tables : ALL CORNERS
-/

/-! # Marked facet steps: corner star

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PLM3

open PT4.Dm PT4.Fp PT4.Fdm

open PT4.Dm.Ct (QP QP.bij QP.split QP.cases QP.other s5)

open PT4.Pa (iv iv_mul mul_iv iv_one iv_cont box box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

variable {D : ℕ} {μ : Type} [Fintype μ]

/-! ## the polyhedra T(ϑ) -/
/-- T(b) = {z ≥ 0, ⟨a^r, z⟩ ≥ b_r} is simple: at each of its points the linear parts of the tight inequalities are independent -/
def Simp (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Prop :=
  ∀ z : Fin D → ℝ, (∀ s, 0 ≤ z s) → (∀ r, b r ≤ ∑ s, α r s * z s) → ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ), (∀ s, z s ≠ 0 → d s = 0) → (∀ r, ∑ s, α r s * z s ≠ b r → g r = 0) →
    (∀ s, d s + ∑ r, g r * α r s = 0) → (∀ s, d s = 0) ∧ ∀ r, g r = 0

/-- the linear parts of the inequalities z_s ≥ 0, s in X, and ⟨a^r, z⟩ ≥ b_r, r in Y -/
noncomputable def lp (α : Fin 3 ⊕ μ → Fin D → ℝ) (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)) : X ⊕ Y → Fin D → ℝ := Sum.elim (fun s => Pi.single s.1 1) fun r => α r.1

open Classical in
theorem lp_sum (α : Fin 3 ⊕ μ → Fin D → ℝ) (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)) (c : X ⊕ Y → ℝ) (s : Fin D) :
    (∑ i, c i • lp α X Y i) s = (if k : s ∈ X then c (.inl ⟨s, k⟩) else 0) + ∑ r, (if k : r ∈ Y then c (.inr ⟨r, k⟩) else 0) * α r s := by
  classical
  rw [Fintype.sum_sum_type, Pi.add_apply]
  congr 1
  · rw [Finset.sum_apply]
    simp only [lp, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with k
    · rw [Finset.sum_eq_single ⟨s, k⟩ (fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e.symm)) (by simp), ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun b _ => ite_eq_right fun e => k (by rw [e]; exact b.2)
  · rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ Y) (fun r _ k => by rw [dite_eq_right k, zero_mul]), ← Finset.sum_coe_sort Y]
    exact Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.2]; rfl

/-- a point where the inequalities X, Y are tight -/
def Tt (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)) (z : Fin D → ℝ) : Prop :=
  (∀ s, 0 ≤ z s) ∧ (∀ r, b r ≤ ∑ s, α r s * z s) ∧ (∀ s ∈ X, z s = 0) ∧ ∀ r ∈ Y, ∑ s, α r s * z s = b r

theorem simp_iff (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) : Simp α b ↔ ∀ X Y, (∃ z, Tt α b X Y z) → LinearIndependent ℝ (lp α X Y) := by
  classical
  constructor
  · rintro h X Y ⟨z, z1, z2, z3, z4⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨h1, h2⟩ := h z z1 z2 (fun s => if k : s ∈ X then c (.inl ⟨s, k⟩) else 0) (fun r => if k : r ∈ Y then c (.inr ⟨r, k⟩) else 0) (fun s k => dite_eq_right fun q => k (z3 s q)) (fun r k => dite_eq_right fun q => k (z4 r q))
      fun s => by rw [← lp_sum, hc]; rfl
    rintro (s | r)
    · have := h1 s.1; rwa [dite_eq_left s.2] at this
    · have := h2 r.1; rwa [dite_eq_left r.2] at this
  · intro h z z1 z2 d g hd hg hs
    let X : Finset (Fin D) := Finset.univ.filter fun s => z s = 0
    let Y : Finset (Fin 3 ⊕ μ) := Finset.univ.filter fun r => ∑ s, α r s * z s = b r
    have li := h X Y ⟨z, z1, z2, fun s k => (Finset.mem_filter.1 k).2, fun r k => (Finset.mem_filter.1 k).2⟩
    have dX : ∀ s, s ∉ X → d s = 0 := fun s k => hd s fun q => k (by simp [X, q])
    have gY : ∀ r, r ∉ Y → g r = 0 := fun r k => hg r fun q => k (by simp [Y, q])
    rw [Fintype.linearIndependent_iff] at li
    have := li (Sum.elim (fun s => d s.1) fun r => g r.1) (funext fun s => by
      rw [lp_sum]
      refine Eq.trans ?_ (hs s)
      congr 1
      · split_ifs with k; exacts [rfl, (dX s k).symm]
      · refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with k; exacts [rfl, by rw [gY r k]])
    exact ⟨fun s => by by_cases k : s ∈ X; exacts [this (.inl ⟨s, k⟩), dX s k], fun r => by by_cases k : r ∈ Y; exacts [this (.inr ⟨r, k⟩), gY r k]⟩

/-- SOURCE. Lines 293: a simple T keeps this property under a small change of the vectors and of the right sides.
HAND PROOF. For sets X, Y of inequalities: if their linear parts are independent, they stay independent. If not, X and Y are not tight at a point of T; Y is not empty, so points with Y tight stay in one compact box for near data, and by compactness X, Y are not tight for near data.
FIDELITY. The numbers b_r near 1 are the ϑ^r. -/
theorem simp_near {a : Fin 3 ⊕ μ → Fin D → ℝ} (pos : ∀ r s, 0 < a r s) (h : Simp a fun _ => 1) : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), Simp q.1 q.2 := by
  classical
  simp only [simp_iff]
  refine eventually_all.2 fun X => eventually_all.2 fun Y => ?_
  by_cases li : LinearIndependent ℝ (lp a X Y)
  · have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => lp q.1 X Y := by
      refine continuous_pi fun i => ?_
      rcases i with s | r
      · exact continuous_const
      · exact (continuous_apply r.1).comp continuous_fst
    exact ((c.continuousAt (x := (a, fun _ => 1))).eventually (isOpen_setOf_linearIndependent.mem_nhds li)).mono fun _ h _ => h
  · have no : ¬ ∃ z, Tt a (fun _ => 1) X Y z := fun k => li ((simp_iff _ _).1 h X Y k)
    -- a bound for the entries
    obtain ⟨l, l0, hl⟩ : ∃ l : ℝ, 0 < l ∧ ∀ r s, l < a r s := by
      have : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ r s, l < a r s := eventually_all.2 fun r => eventually_all.2 fun s => (eventually_lt_nhds (pos r s)).filter_mono nhdsWithin_le_nhds
      obtain ⟨l, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨l, h2, h1⟩
    by_cases hY : Y.Nonempty
    swap
    · exfalso; apply li
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have e : Y = ∅ := Finset.not_nonempty_iff_eq_empty.1 hY
      rintro (s | r)
      · have := congrFun hc s.1
        rw [lp_sum, dite_eq_left s.2, Finset.sum_eq_zero fun r _ => by rw [dite_eq_right (by rw [e]; simp), zero_mul], add_zero] at this
        exact this
      · exact absurd ⟨r.1, r.2⟩ hY
    obtain ⟨r0, hr0⟩ := hY
    have cl : IsClosed {q : ((Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ)) × (Fin D → ℝ) | Tt q.1.1 q.1.2 X Y q.2} := by
      simp only [Tt, Set.setOf_and, Set.setOf_forall]
      refine (isClosed_iInter fun s => isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))))
    have K : IsCompact (Set.Icc (fun _ : Fin D => (0 : ℝ)) fun _ => 2 / l) := isCompact_Icc
    have ev : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), ∀ z ∈ Set.Icc (fun _ : Fin D => (0 : ℝ)) fun _ => 2 / l, ¬ Tt q.1 q.2 X Y z :=
      K.eventually_forall_of_forall_eventually fun z _ => cl.isOpen_compl.mem_nhds (show ((a, fun _ => 1), z) ∈ {q : ((Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ)) × (Fin D → ℝ) | Tt q.1.1 q.1.2 X Y q.2}ᶜ from fun k => no ⟨z, k⟩)
    have e1 : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), ∀ s, l < q.1 r0 s := eventually_all.2 fun s => by
      have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => q.1 r0 s := by fun_prop
      exact (c.continuousAt (x := (a, fun _ => 1))).eventually (lt_mem_nhds (hl r0 s))
    have e2 : ∀ᶠ q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) in 𝓝 (a, fun _ => 1), q.2 r0 < 2 := by
      have c : Continuous fun q : (Fin 3 ⊕ μ → Fin D → ℝ) × (Fin 3 ⊕ μ → ℝ) => q.2 r0 := by fun_prop
      exact (c.continuousAt (x := (a, fun _ => 1))).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [ev, e1, e2] with q h1 h2 h3
    rintro ⟨z, hz⟩
    refine absurd hz (h1 z ⟨hz.1, fun s => ?_⟩)
    show z s ≤ 2 / l
    rw [le_div_iff₀ l0]
    have h4 := hz.2.2.2 r0 hr0
    have h5 := Finset.single_le_sum (f := fun s => q.1 r0 s * z s) (fun s _ => mul_nonneg (l0.trans (h2 s)).le (hz.1 s)) (Finset.mem_univ s)
    have h6 := mul_le_mul_of_nonneg_right (h2 s).le (hz.1 s)
    linarith

/-- what the star at a vertex uses of the vectors of one edge: entries ≥ l, T simple, each a^r gives a facet -/
structure Tw (l : ℝ) (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop where
  lo : ∀ r s, l ≤ α r s
  sm : Simp α fun _ => 1
  fac : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s

theorem corner_simp {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) : Simp a fun _ => 1 := fun z z0 h d g hd hg h2 => ha.simple z z0 h d g hd hg h2

/-- vectors near a corner list have the same properties -/
theorem tw_near {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l : ℝ} (hl : ∀ r s, l < a r s) : ∀ᶠ α in 𝓝 a, Tw l α ∧ ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0 := by
  have e1 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, ∀ r s, l < α r s := eventually_all.2 fun r => eventually_all.2 fun s => by
    have c : Continuous fun α : Fin 3 ⊕ μ → Fin D → ℝ => α r s := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (hl r s))
  have e2 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, Simp α fun _ => 1 := by
    have c : Continuous fun α : Fin 3 ⊕ μ → Fin D → ℝ => (α, fun _ : Fin 3 ⊕ μ => (1 : ℝ)) := by fun_prop
    exact c.continuousAt.eventually (simp_near ha.pos (corner_simp ha))
  have e3 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s := eventually_all.2 fun r => by
    obtain ⟨z, z0, z1, z2⟩ := ha.fa r
    have ct : ∀ r', Continuous fun α : Fin 3 ⊕ μ → Fin D → ℝ => ∑ s, α r' s * z s := fun r' => by fun_prop
    have p1 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, 0 < ∑ s, α r s * z s := (ct r).continuousAt.eventually (lt_mem_nhds (by show 0 < ∑ s, a r s * z s; rw [z1]; exact one_pos))
    have p2 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, ∀ r', r' ≠ r → ∑ s, α r s * z s < ∑ s, α r' s * z s := eventually_all.2 fun r' => by
      by_cases k : r' = r
      · exact Eventually.of_forall fun _ q => absurd k q
      · exact ((ct r).continuousAt.eventually_lt (ct r').continuousAt (by show ∑ s, a r s * z s < ∑ s, a r' s * z s; rw [z1]; exact z2 r' k)).mono fun _ h _ => h
    filter_upwards [p1, p2] with α h1 h2
    have sm : ∀ r', ∑ s, α r' s * ((∑ s, α r s * z s)⁻¹ * z s) = (∑ s, α r s * z s)⁻¹ * ∑ s, α r' s * z s := fun r' => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    exact ⟨fun s => (∑ s, α r s * z s)⁻¹ * z s, fun s => mul_pos (inv_pos.2 h1) (z0 s), by rw [sm, inv_mul_cancel₀ h1.ne'], fun r' k => by rw [sm, ← div_eq_inv_mul, one_lt_div h1]; exact h2 r' k⟩
  have e4 : ∀ᶠ α : Fin 3 ⊕ μ → Fin D → ℝ in 𝓝 a, ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0 := eventually_all.2 fun s => by
    have c : Continuous fun α : Fin 3 ⊕ μ → Fin D → ℝ => α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s := by fun_prop
    exact c.continuousAt.eventually_ne (ha.B s)
  filter_upwards [e1, e2, e3, e4] with α h1 h2 h3 h4
  exact ⟨⟨fun r s => (h1 r s).le, h2, h3⟩, h4⟩

/-! ## the star at a vertex -/
/-- the form Σ z_H - ω -/
def hw (D : ℕ) (ω : ℝ) : EV (D + 2) := fun i => Fin.lastCases (motive := fun _ => ℝ) (-ω) (fun _ => 1) i

theorem hw_c {ω : ℝ} (m : Fin (D + 1)) : hw D ω m.castSucc = 1 := by unfold hw; rw [Fin.lastCases_castSucc]

theorem hw_l {ω : ℝ} : hw D ω (Fin.last (D + 1)) = -ω := by unfold hw; rw [Fin.lastCases_last]

theorem hw_dot {ω : ℝ} (y : EV (D + 2)) : hw D ω ⬝ᵥ y = ∑ m : Fin (D + 1), y m.castSucc - ω * y (Fin.last (D + 1)) := by
  rw [dotProduct, Fin.sum_univ_castSucc, hw_l]; simp only [hw_c, one_mul]; ring

variable {q : Fin D → Fin D → Fin (D + 1)} (Q : QP q)

include Q in
/-- SOURCE. st:good, first half of the proof: the list for κ = ε = 0 is a star.
HAND PROOF. A tight cut of the edge a at a point with last coordinate t > 0 gives Σ z ≤ t/l on the coordinates of the corner of a, so the axis coordinate of a is ≥ (ω - 1/l) t, and the cuts of the other edges are > 0, because l ω > 2. So the tight forms are those of one corner T, which is simple, or coordinates only.
FIDELITY. The coordinates are z_H (first D + 1) and the form 1 (last). l ≤ all entries, D + 1 < l (ω - 1); this follows from ω > dβ + 1 with β ≥ 1/(smallest entry). -/
theorem starw (hD : 2 ≤ D) {l ω : ℝ} (l0 : 0 < l) (hω : (D : ℝ) + 1 < l * (ω - 1)) {τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (hτ : ∀ a, Tw l (τ a)) : Star (hw D ω) (LSR q τ) := by
  have D2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have w1 : 1 < ω := by
    by_contra k; push Not at k
    have := mul_nonneg l0.le (sub_nonneg.2 k); linarith [mul_sub l ω 1, mul_sub l 1 ω]
  have lw : (D : ℝ) + 1 < l * ω := by linarith [mul_sub l ω 1]
  have oneS : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r, l * ∑ i, y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (hy _)
  have one : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r i, l * y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => y (q a i).castSucc) (fun i _ => hy _) (Finset.mem_univ i)) l0.le).trans (oneS y hy a r)
  refine ⟨?_, ?_, ?_, ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => 1) ((((D : ℝ) + 1) / ω + l * D) / 2), ?_, ?_⟩⟩
  · intro y h0 h1
    have a1 : ∀ m : Fin (D + 1), y m.castSucc = 0 := fun m => by have := h1 (.inl m); rwa [LSR_inl] at this
    rw [hw_dot] at h0
    simp only [a1, Finset.sum_const_zero] at h0
    funext i
    refine Fin.lastCases ?_ (fun m => a1 m) i
    show y (Fin.last (D + 1)) = 0
    rw [zero_sub, neg_eq_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by linarith)
  · intro y y0 h0 h1 a c hc he
    have n1 : ∀ m : Fin (D + 1), 0 ≤ y m.castSucc := fun m => by have := h1 (.inl m); rwa [LSR_inl] at this
    have n2 : ∀ a r, y (Fin.last (D + 1)) ≤ ∑ i, τ a r i * y (q a i).castSucc := fun a r => by have := h1 (.inr (a, r)); rw [LSR_inr] at this; linarith
    rw [hw_dot] at h0
    have p4 : 0 < y (Fin.last (D + 1)) := by
      have s1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => n1 m
      have s2 : 0 ≤ ω * y (Fin.last (D + 1)) := by linarith
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right s2 (by linarith)) fun k => y0 ?_
      rw [← k, mul_zero, sub_zero] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => n1 m).1 h0
      funext i
      exact Fin.lastCases k.symm (fun m => this m (Finset.mem_univ m)) i
    have E : ∀ y' : EV (D + 2), a * (∑ m : Fin (D + 1), y' m.castSucc - ω * y' (Fin.last (D + 1))) + (∑ m : Fin (D + 1), c (.inl m) * y' m.castSucc + ∑ b, ∑ r, c (.inr (b, r)) * (∑ i, τ b r i * y' (q b i).castSucc - y' (Fin.last (D + 1)))) = 0 := fun y' => by
      have := congrArg (· ⬝ᵥ y') he
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, smul_eq_mul, Fintype.sum_sum_type (α₁ := Fin (D + 1)) (α₂ := Fin D × (Fin 3 ⊕ μ)), Fintype.sum_prod_type, LSR_inl, LSR_inr, hw_dot] at this
      exact this
    have e4 := E (Pi.single (Fin.last (D + 1)) 1)
    have ne4 : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [ne4, Pi.single_eq_same, mul_zero, Finset.sum_const_zero, zero_sub, mul_one, zero_add, mul_neg, Finset.sum_neg_distrib] at e4
    have em : ∀ m : Fin (D + 1), a + (c (.inl m) + ∑ b, ∑ r, c (.inr (b, r)) * ∑ i, τ b r i * (if q b i = m then 1 else 0)) = 0 := fun m => by
      have := E (Pi.single m.castSucc 1)
      have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
      have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by
        rw [Pi.single_apply]; simp
      simp only [k4, km, mul_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_one, ite_true] at this
      simpa only [mul_ite, mul_one, mul_zero] using this
    by_cases k : ∃ a0 r0, c (.inr (a0, r0)) ≠ 0
    · obtain ⟨a0, r0, hr⟩ := k
      have t0 : ∑ i, τ a0 r0 i * y (q a0 i).castSucc = y (Fin.last (D + 1)) := by
        by_contra q'; exact hr (hc _ (by rw [LSR_inr]; exact sub_ne_zero.2 q'))
      have big : 2 * y (Fin.last (D + 1)) ≤ l * y a0.castSucc.castSucc := by
        rw [Q.split a0 fun m => y m.castSucc] at h0
        have b0 := oneS y n1 a0 r0
        rw [t0] at b0
        have b1 : l * y a0.castSucc.castSucc = l * ω * y (Fin.last (D + 1)) - l * ∑ i, y (q a0 i).castSucc := by
          have : y a0.castSucc.castSucc = ω * y (Fin.last (D + 1)) - ∑ i, y (q a0 i).castSucc := by linarith
          rw [this]; ring
        have b2 := mul_le_mul_of_nonneg_right lw.le p4.le
        have b3 := mul_le_mul_of_nonneg_right D2 p4.le
        linarith
      have ya : 0 < y a0.castSucc.castSucc := pos_of_mul_pos_right (by linarith : 0 < l * y a0.castSucc.castSucc) l0.le
      have c0 : ∀ b, b ≠ a0 → ∀ r, c (.inr (b, r)) = 0 := fun b hb r => hc _ (by
        rw [LSR_inr]
        obtain ⟨i, hi⟩ := Q.other hb
        have := one y n1 b r i
        rw [hi] at this; intro z; linarith)
      have ca : c (.inl a0.castSucc) = 0 := hc _ (by rw [LSR_inl]; exact ya.ne')
      have sb : ∀ g : Fin D → (Fin 3 ⊕ μ) → ℝ, ∑ b, ∑ r, c (.inr (b, r)) * g b r = ∑ r, c (.inr (a0, r)) * g a0 r := fun g =>
        Finset.sum_eq_single a0 (fun b _ hb => Finset.sum_eq_zero fun r _ => by rw [c0 b hb r, zero_mul]) (by simp)
      have a00 : a = 0 := by
        have := em a0.castSucc
        rw [sb, ca] at this
        simpa [Q.ne a0] using this
      have key := ((hτ a0).sm (fun i => y (q a0 i).castSucc / y (Fin.last (D + 1))) (fun i => div_nonneg (n1 _) p4.le)
        (fun r => by simp only [mul_div_assoc']; rw [← Finset.sum_div, one_le_div p4]; exact n2 a0 r) (fun i => c (.inl (q a0 i))) (fun r => c (.inr (a0, r)))
        (fun i hi => hc _ (by rw [LSR_inl]; intro z; exact hi (by simp only [z, zero_div])))
        (fun r hr' => hc _ (by
          rw [LSR_inr]; intro z; apply hr'
          simp only [mul_div_assoc']; rw [← Finset.sum_div, sub_eq_zero.1 z, div_self p4.ne']))
        (fun i => by
          have := em (q a0 i)
          rw [sb, a00, zero_add] at this
          simpa [(Q.inj a0).eq_iff] using this)).2
      exact absurd (key r0) hr
    · push Not at k
      simp only [k, Finset.sum_const_zero, zero_mul, neg_zero, add_zero] at e4 em
      have a00 : a = 0 := by
        have : a * ω = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      refine ⟨a00, ?_⟩
      rintro (m | ⟨b, r⟩)
      · have := em m; rwa [a00, zero_add] at this
      · exact k b r
  · rintro (m | ⟨a, r⟩)
    · let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) (fun m' : Fin (D + 1) => if m' = m then 0 else 1) ((D : ℝ) / ω)
      have y4 : y (Fin.last (D + 1)) = (D : ℝ) / ω := Fin.snoc_last (α := fun _ => ℝ) _ _
      have ym : ∀ m' : Fin (D + 1), y m'.castSucc = if m' = m then 0 else 1 := fun m' => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ m'
      have yn : ∀ m' : Fin (D + 1), 0 ≤ y m'.castSucc := fun m' => by rw [ym]; split_ifs <;> norm_num
      have ys : ∑ m' : Fin (D + 1), y m'.castSucc = D := by
        simp only [ym]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
      refine ⟨y, ?_, by rw [LSR_inl, ym]; simp, ?_⟩
      · rw [hw_dot, y4, ys, mul_div_cancel₀ _ (by linarith : ω ≠ 0), sub_self]
      · rintro (m' | ⟨a, r⟩) hne
        · rw [LSR_inl, ym, ite_eq_right fun k => hne (by rw [k])]; exact one_pos
        · rw [LSR_inr, y4]
          have b1 := oneS y yn a r
          rw [Q.split a fun m => y m.castSucc] at ys
          have b2 : y a.castSucc.castSucc ≤ 1 := by rw [ym]; split_ifs <;> norm_num
          have b3 : l * ((D : ℝ) - 1) ≤ l * ∑ i, y (q a i).castSucc := mul_le_mul_of_nonneg_left (by linarith) l0.le
          have b4 : (D : ℝ) / ω < l * ((D : ℝ) - 1) := by
            rw [div_lt_iff₀ (by linarith)]
            have := mul_lt_mul_of_pos_right lw (by linarith : (0 : ℝ) < (D : ℝ) - 1)
            nlinarith
          linarith
    · obtain ⟨z, z0, z1, z2⟩ := (hτ a).fac r
      have zs : l * ∑ i, z i ≤ 1 := by
        rw [← z1, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (z0 i).le
      have zw : 1 < l * (ω - ∑ i, z i) := by rw [mul_sub]; linarith
      have zp : 0 < ω - ∑ i, z i := pos_of_mul_pos_right (by linarith : 0 < l * (ω - ∑ i, z i)) l0.le
      let g : Fin (D + 1) → ℝ := fun m => Option.elim ((Equiv.ofBijective _ (Q.bij a)).symm m) (ω - ∑ i, z i) z
      have gi : ∀ i, g (q a i) = z i := fun i => by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (q a i) = some i := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      have ga : g a.castSucc = ω - ∑ i, z i := by
        have : (Equiv.ofBijective _ (Q.bij a)).symm a.castSucc = none := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) g 1
      have y4 : y (Fin.last (D + 1)) = 1 := Fin.snoc_last (α := fun _ => ℝ) 1 g
      have ym : ∀ m : Fin (D + 1), y m.castSucc = g m := fun m => Fin.snoc_castSucc (α := fun _ => ℝ) 1 g m
      have gp : ∀ m, 0 < g m := fun m => by
        rcases Q.cases a m with rfl | ⟨i, rfl⟩
        · rw [ga]; exact zp
        · rw [gi]; exact z0 i
      refine ⟨y, ?_, ?_, ?_⟩
      · rw [hw_dot, y4]; simp only [ym]; rw [Q.split a, ga]; simp only [gi]; ring
      · rw [LSR_inr, y4]; simp only [ym, gi]; linarith
      · rintro (m | ⟨a', r'⟩) hne
        · rw [LSR_inl, ym]; exact gp m
        · rw [LSR_inr, y4]
          by_cases h : a' = a
          · subst h
            simp only [ym, gi]
            have := z2 r' fun k => hne (by rw [k])
            linarith
          · obtain ⟨i, hi⟩ := Q.other h
            have := one y (fun m => by rw [ym]; exact (gp m).le) a' r' i
            rw [hi, ym, ga] at this; linarith
  · have h1 : ((D : ℝ) + 1) / ω < l * D := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have h2 : (D : ℝ) + 1 < ω * ((((D : ℝ) + 1) / ω + l * D) / 2) := by
      have := mul_lt_mul_of_pos_left h1 (by linarith : 0 < ω)
      rw [mul_div_cancel₀ _ (by linarith : ω ≠ 0)] at this
      have e : ω * ((((D : ℝ) + 1) / ω + l * D) / 2) = (ω * (((D : ℝ) + 1) / ω) + ω * (l * D)) / 2 := by ring
      rw [e, mul_div_cancel₀ _ (by linarith : ω ≠ 0)]; linarith
    rw [hw_dot, Fin.snoc_last (α := fun _ => ℝ)]
    simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    linarith
  · rintro (m | ⟨a, r⟩)
    · rw [LSR_inl, Fin.snoc_castSucc (α := fun _ => ℝ)]; exact one_pos
    · have h1 : ((D : ℝ) + 1) / ω < l * D := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      have b1 := oneS (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) ((((D : ℝ) + 1) / ω + l * D) / 2)) (fun m => by rw [Fin.snoc_castSucc (α := fun _ => ℝ)]; exact zero_le_one) a r
      rw [LSR_inr, Fin.snoc_last (α := fun _ => ℝ)]
      simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at b1 ⊢
      linarith

variable {ω : ℝ} [hw0 : Fact (0 < ω)]

/-- the frame of a list of forms -/
noncomputable def Frw (ω : ℝ) (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) ((1 / ω : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hw D ω)) (fun m : Fin (D + 1) => p (.inl m)) i

theorem Frw_c (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (m : Fin (D + 1)) : (Frw ω) p m.castSucc = p (.inl m) := by
  unfold Frw; rw [Fin.lastCases_castSucc]

theorem Frw_4 (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : (Frw ω) p (Fin.last (D + 1)) = (1 / ω : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hw D ω) := by
  unfold Frw; rw [Fin.lastCases_last]

theorem Frw_cont : Continuous (Frw ω (D := D) (μ := μ)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : (fun p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2) => (Frw ω) p (Fin.last (D + 1)) j) = fun p => (1 / ω : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hw D ω j) := by
      funext p; rw [show (Frw ω) p (Fin.last (D + 1)) = _ from Frw_4 p]; simp
    rw [this]; fun_prop
  · have : (fun p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2) => (Frw ω) p m.castSucc j) = fun p => p (.inl m) j := by funext p; rw [Frw_c]
    rw [this]; fun_prop

theorem Frw_hz (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : hw D ω ᵥ* (Frw ω) p = hw D ω := by
  funext j
  have h4 : (Frw ω) p (Fin.last (D + 1)) j = (1 / ω : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hw D ω j) := by rw [Frw_4]; simp
  show ∑ i, hw D ω i * (Frw ω) p i j = hw D ω j
  rw [Fin.sum_univ_castSucc, h4, hw_l]
  simp only [hw_c, one_mul, Frw_c]
  have := hw0.out.ne'
  field_simp; ring

theorem Frw_LS (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) : (Frw ω) (LSR q τ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · rw [Frw_4]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, LSR, Matrix.one_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [hw_l, Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1]; have := hw0.out.ne'; field_simp; simp
    · rw [hw_c, Finset.sum_eq_single m (fun m' _ h => Pi.single_eq_of_ne (fun k => h (Fin.castSucc_injective _ k).symm) 1) (by simp), Pi.single_eq_same, sub_self, mul_zero, ite_eq_right (Fin.castSucc_lt_last m).ne']
  · rw [Frw_c]; simp [LSR, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- the numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis -/
noncomputable def ccw (ω : ℝ) (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → ℝ
  | .inl _ => 0
  | .inr (a, r) => -(p (.inr (a, r)) ⬝ᵥ fun i => iv ((Frw ω) p) i a.castSucc.castSucc)

noncomputable def ggw (ω : ℝ) (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (e : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) : EV (D + 2) := p e + (ccw ω) p e • hw D ω

/-- the table of a list of forms -/
noncomputable def ttw (ω : ℝ) (q : Fin D → Fin D → Fin (D + 1)) (p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)) (a : Fin D) (r : (Fin 3 ⊕ μ)) (i : Fin D) : ℝ :=
  -(((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (q a i).castSucc / ((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last (D + 1)))

theorem ccw_cont {p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)} (h : ((Frw ω) p).det ≠ 0) : ContinuousAt (ccw ω) p := by
  rw [continuousAt_pi]
  rintro (m | ⟨a, r⟩)
  · exact continuousAt_const
  · have c := iv_cont Frw_cont h
    have c' : ∀ i j, ContinuousAt (fun p => iv ((Frw ω) p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
    simp only [ccw, dotProduct]
    refine ContinuousAt.neg (s5 fun i => ContinuousAt.mul ?_ (c' i _))
    exact ((continuous_apply i).comp (continuous_apply _)).continuousAt

theorem gvw_cont {p : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → EV (D + 2)} (h : ((Frw ω) p).det ≠ 0) (e) (j : Fin (D + 2)) : ContinuousAt (fun p => ((ggw ω) p e ᵥ* iv ((Frw ω) p)) j) p := by
  have c := iv_cont Frw_cont h
  have c' : ∀ i j, ContinuousAt (fun p => iv ((Frw ω) p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
  show ContinuousAt (fun p => ∑ i, (p e i + (ccw ω) p e * hw D ω i) * iv ((Frw ω) p) i j) p
  refine s5 fun i => ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)) (c' i _)
  · exact ((continuous_apply i).comp (continuous_apply e)).continuousAt
  · exact (continuousAt_pi.1 (ccw_cont h)) e

theorem ccw_LS (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) : (ccw ω) (LSR q τ) = 0 := by
  funext e
  rcases e with m | ⟨a, r⟩
  · rfl
  · show -(_ ⬝ᵥ _) = (0 : ℝ)
    rw [Frw_LS, iv_one, neg_eq_zero]
    have : (fun i => (1 : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) i a.castSucc.castSucc) = Pi.single a.castSucc.castSucc 1 := by funext i; rw [Matrix.one_apply, Pi.single_apply]
    rw [this, dotProduct_single, mul_one, LSR_a Q]

theorem gvw_LS (Q : QP q) (τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) (e) : (ggw ω) (LSR q τ) e ᵥ* iv ((Frw ω) (LSR q τ)) = LSR q τ e := by
  rw [Frw_LS, iv_one, Matrix.vecMul_one, ggw, ccw_LS Q]; simp

/-- one corner -/
theorem good_one (hD : 2 ≤ D) (DH : FamHostR (D + 2)) {l : ℝ} (l0 : 0 < l) (hω : (D : ℝ) + 1 < l * (ω - 1)) (wr : ω ∈ RQ) (Q : QP q) {τ0 : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, Tw l (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarR (hw D ω) (LSR q τ) := by
  set p0 := LSR q τ0 with hp0
  have d0 : ((Frw ω) p0).det ≠ 0 := by rw [hp0, Frw_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, ((Frw ω) p).det ≠ 0 := Frw_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) (hw D ω) p0 (ccw ω) (dn.mono fun p hp => ccw_cont hp) (by
    have : (fun e => p0 e + (ccw ω) p0 e • (hw D ω)) = LSR q τ0 := by funext e; rw [hp0, ccw_LS Q]; simp
    rw [this]; exact starw Q hD l0 hω h0.self_of_nhds)
  have t0 : (ttw ω) q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gvw_LS Q, LSR_q Q, LSR_4]; ring
  have tc : ContinuousAt ((ttw ω) q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gvw_cont d0 _ _).div (gvw_cont d0 _ _) ?_).neg
    rw [hp0, gvw_LS Q, LSR_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, ((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last (D + 1)) < 0 := by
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
  have G : FGoodStarR (hw D ω) ((ggw ω) p) := interior_subset h4
  refine ⟨(ttw ω) q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hw D ω) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hw_l]; exact neg_mem wr
    · rw [hw_c]; exact one_mem _
  have Fa : ∀ i j, (Frw ω) p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show (Frw ω) p (Fin.last (D + 1)) = _ from Frw_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by rw [one_div]; exact inv_mem wr) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Frw_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, (ccw ω) p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, ((ggw ω) p e ᵥ* iv ((Frw ω) p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hw D ω) ᵥ* iv ((Frw ω) p) = (hw D ω) := by
    conv_lhs => rw [← Frw_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, ((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) a.castSucc.castSucc = 0 := fun a r => by
    rw [ggw, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) a.castSucc.castSucc + (ccw ω) p (.inr (a, r)) * (hw D ω) a.castSucc.castSucc = 0
    have : (hw D ω) a.castSucc.castSucc = 1 := hw_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine fgood_tr G (starw Q hD l0 hω a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr (a, r) => -((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last (D + 1))) ?_ ?_ (Frw_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV (D + 2)) ᵥ* (Frw ω) p) = p (.inl m) + (0 : ℝ) • (hw D ω)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Frw_c p m
    · show (-((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last (D + 1))) • (LSR q ((ttw ω) q p) (.inr (a, r)) ᵥ* (Frw ω) p) = (ggw ω) p (.inr (a, r))
      have ne := (a4 a r).ne
      have : (-((ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p)) (Fin.last (D + 1))) • LSR q ((ttw ω) q p) (.inr (a, r)) = (ggw ω) p (.inr (a, r)) ᵥ* iv ((Frw ω) p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSR q ((ttw ω) q p) (.inr (a, r)) (Fin.last (D + 1)) = -1 from LSR_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSR_a Q, g0, mul_zero]
          · rw [LSR_q Q, ttw]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

variable {G N L B : Type} {C : Comb D G N L B}

/-- ALL CORNERS -/
theorem good_tables [Finite G] [Finite L] (hD : 2 ≤ D) (DH : FamHostR (D + 2)) {l : ℝ} (l0 : 0 < l) (hω : (D : ℝ) + 1 < l * (ω - 1)) (wr : ω ∈ RQ) {W : Set ((Fin 3 ⊕ μ) → Fin D → ℝ)} (oW : IsOpen W) {α0 : (Fin 3 ⊕ μ) → Fin D → ℝ} (tW : α0 ∈ W) (hW : ∀ α ∈ W, Tw l α) : ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℝ, (∀ l, T l ∈ W) ∧ (∀ l r s, T l r s ∈ RQ) ∧
    ∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun a => T (C.ed v a)) := by
  classical
  have := Fintype.ofFinite G
  have ev : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ᶠ T' in 𝓝 T, ∀ l, T' l ∈ W := fun {T} h => by
    rw [eventually_all]; exact fun l => (continuous_apply l).continuousAt.eventually (oW.mem_nhds (h l))
  -- being good is open
  have op : ∀ {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ}, (∀ l, T l ∈ W) → ∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun a => T (C.ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarR (hw D ω) (LSR (C.q v) fun a => T' (C.ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : L → (Fin 3 ⊕ μ) → Fin D → ℝ => LSR (C.q v) fun a => T' (C.ed v a) := LSR_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (fgood_open g), ev h] with T' h1 h2
    exact h1 (starw (C.qp v) hD l0 hω fun a => hW _ (h2 _))
  have main : ∀ (F : Finset G) (T0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ l, T0 l ∈ W) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarR (hw D ω) (LSR (C.q v) fun a => T (C.ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (ev h0))).exists
      let Φ : (Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ) → L → (Fin 3 ⊕ μ) → Fin D → ℝ := fun τ l => if h : ∃ a, C.ed v a = l then τ h.choose else T1 l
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
      have e1 : ∀ᶠ T in 𝓝 T1, (∀ w ∈ F, FGoodStarR (hw D ω) (LSR (C.q w) fun a => T (C.ed w a))) ∧ T ∈ U := by
        refine Eventually.and ?_ h2
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have g1 := good_one hD DH l0 hω wr (C.qp v) (τ0 := fun a => T1 (C.ed v a)) (by
        rw [eventually_all]; intro a
        have h : ∀ᶠ τ : Fin D → (Fin 3 ⊕ μ) → Fin D → ℝ in 𝓝 (fun a => T1 (C.ed v a)), τ a ∈ W :=
          (continuous_apply a).continuousAt (x := fun a => T1 (C.ed v a)) (oW.mem_nhds (h3 (C.ed v a)))
        exact h.mono fun _ h => hW _ h)
      obtain ⟨τ, t1, t2, t3⟩ := (g1.and_eventually (Φc.continuousAt.eventually e1)).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1⟩ := ((main Finset.univ (fun _ => α0) fun _ => tW).and_eventually (ev fun _ => tW)).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun a => T (C.ed v a))) ∧ ∀ l, T l ∈ W := by
    refine Eventually.and ?_ (ev h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2, h3, (hV h2).1⟩

variable {G N L B : Type} {C : Comb D G N L B}

/-- SOURCE. st:good (), last sentence: there are rational vectors a^r_l, as near to the a^r as we like, such that the star σ_v^0 for κ = ε = 0 is good for all v.
HAND PROOF. (As in the paper; it has a rational list p, and g_p takes this star to the star at v for the rational vectors a(p).
Being good is an open condition on the vectors, so for finitely many v there is a common rational choice.
FIDELITY. a^r is any list with (A) and (B) (`CornerOK`); R = 3 + |μ| is arbitrary (paper: n + 4). The names C are those of the graph Γ_0: `C.Hv v m` are the d = D + 1 forms at v, `C.ed v i` the D edges at v.
The coordinates of σ_v^0 are z_H, H in H(v), and the form 1; `LSR` lists z_H and Σ_s a^r_(l,s) z_(H_s) - 1, and `hw` is Σ z_H - ω. (B) is kept for the new vectors. -/
theorem good_vectors [Finite G] [Finite L] (hD : 3 ≤ D) {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : (D : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin D → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, FGoodStarR (hw D ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ)) := by
  have DH : FamHostR (D + 2) := by
    obtain ⟨r, rfl⟩ : ∃ r, D = r + 3 := ⟨D - 3, by omega⟩
    exact PT4.Fh.families_host r
  have w0 : (0 : ℝ) < ω := by
    by_contra k; push Not at k
    have := mul_nonpos_of_nonneg_of_nonpos l0.le (by linarith : (ω : ℝ) - 1 ≤ 0)
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  haveI : Fact ((0 : ℝ) < ω) := ⟨w0⟩
  let W : Set ((Fin 3 ⊕ μ) → Fin D → ℝ) := interior {α | Tw l α ∧ ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0} ∩ {α | ∀ r s, |α r s - a r s| < ρ}
  have oW : IsOpen W := isOpen_interior.inter (by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun s => isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨T, t1, t2, t3⟩ := good_tables (C := C) (ω := (ω : ℝ)) (l := l) (by omega) DH l0 hω (by simpa using rq_rat (ω : ℚ)) oW (α0 := a) ⟨mem_interior_iff_mem_nhds.2 (tw_near ha hl), fun r s => by rw [sub_self, abs_zero]; exact ρ0⟩ fun α h => (interior_subset h.1).1
  choose T' hT' using fun e r s => (show ∃ x : ℚ, (x : ℝ) = T e r s from t2 e r s)
  have e : (fun e r s => (T' e r s : ℝ)) = T := by funext e r s; exact hT' e r s
  subst e
  exact ⟨T', fun e r s => (t1 e).2 r s, fun e => (interior_subset (t1 e).1).1, fun e s => (interior_subset (t1 e).1).2 s, t3⟩

end PLM3
