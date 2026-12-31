/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.StraightFamily
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
**WELD** FROM `Gauge` AND `TabFam`. Part C, the end theorem.
(wts) rho_k a partition of unity for the neighbourhoods. For an unrelated pair the sum of rho_k d_k is > 0 at each y, so with rho_k + eps also, for small eps (S compact, finitely many pairs). For a related pair each d_k is a constant >= 0, so the sum is 0 for all y or for no y. Divide by 1 + n eps. (weld_of) `loc` at each y*, finitely many neighbourhoods cover S. Common list of forms; pieces = its chambers with `Sp`; vectors: (H_y(r), T_y r) for the generators r of all pieces, scaled to the sum 1 of the coordinates, for the vertices p_jv, and (1, 0). Forms: (1, -phi_j) and (1, -sum w_k theta_k,P). The table is constant by `wts`. If all forms are >= 0 at (s, x): x = T_y a, a in a piece P by `cover`, so s >= H(a), and a is a combination of generators of P, on which H and T_y are additive. `TabFam` gives the family. The vertex p_jv stays: if p_jv - delta x_w is in the cone of all vectors and both are on the facet j, then it is in the cone of p_j, so w is on the ray of p_jv, and the sum 1 gives w = p_jv. The facet j stays: its vectors have rank 4; its form is (1, -phi_j), because the first coordinate is 1. Multiply this form by a_j. A vector on the facet j is a combination of the (1, p_jv), so it is one of them (extreme rays).

=== STATEMENTS
* wts, weld_of : **WELD** FROM `Gauge` AND `TabFam`. Part C, the end theorem.
* span_top : Forms describe the cone, one point with all forms positive: the vectors span
-/

/-! # Facets joint compact: weld

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Jq

open PT4.Dm PT4.Jl PT4.Jp

/-- THE WEIGHTS -/
theorem wts {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] {ι Q : Type} [Fintype ι] [Finite Q] (N : ι → Set S) (No : ∀ k, IsOpen (N k)) (cov : ∀ y, ∃ k, y ∈ N k)
    (d : Q → ι → S → ℝ) (dc : ∀ q k, Continuous (d q k)) (G : Q → Prop) (h1 : ∀ q, G q → ∀ k, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ y, d q k y = κ) (h2 : ∀ q, ¬ G q → ∀ k, ∀ y ∈ N k, 0 < d q k y) :
    ∃ (w : ι → S → ℝ) (Z : Q → Prop), (∀ k, Continuous (w k)) ∧ (∀ k y, 0 < w k y) ∧ (∀ y, ∑ k, w k y = 1) ∧ (∀ q y, 0 ≤ ∑ k, w k y * d q k y) ∧ (∀ q y, ∑ k, w k y * d q k y = 0 ↔ Z q) ∧ (∀ q, Z q → G q) ∧ ∀ q, G q → (∀ k y, d q k y = 0) → Z q := by
  classical
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_univ (X := S)) N No fun y _ => Set.mem_iUnion.2 (cov y)
  have f1 : ∀ y, ∑ k, f k y = 1 := fun y => by have := f.sum_eq_one (Set.mem_univ y); rwa [finsum_eq_sum_of_fintype] at this
  have f0 : ∀ k y, 0 ≤ f k y := fun k y => f.nonneg k y
  have fs : ∀ k y, f k y ≠ 0 → y ∈ N k := fun k y h => hf k (subset_tsupport _ h)
  have pos : ∀ q, ¬ G q → ∀ y, 0 < ∑ k, f k y * d q k y := fun q hq y => by
    have nn : ∀ k ∈ Finset.univ, 0 ≤ f k y * d q k y := fun k _ => by
      by_cases h : f k y = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (f0 k y) (h2 q hq k y (fs k y h)).le
    refine Finset.sum_pos' nn ?_
    by_contra h; push Not at h
    have : ∀ k, f k y = 0 := fun k => by
      by_contra r
      exact absurd (h k (Finset.mem_univ _)) (not_le.2 (mul_pos (lt_of_le_of_ne (f0 k y) (Ne.symm r)) (h2 q hq k y (fs k y r))))
    have e := f1 y; simp only [this, Finset.sum_const_zero] at e; exact zero_ne_one e
  have ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ q, ¬ G q → ∀ y ∈ (Set.univ : Set S), 0 < ∑ k, (f k y + ε) * d q k y := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : G q
    · exact .of_forall fun _ h => absurd hq h
    · refine (isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_).mono fun ε h _ => h
      have c : Continuous fun z : ℝ × S => ∑ k, (f k z.2 + z.1) * d q k z.2 := by
        have := fun k => (f k).continuous
        have := fun k => dc q k
        fun_prop
      refine c.continuousAt.eventually (lt_mem_nhds ?_)
      simp only [add_zero]; exact pos q hq y
  obtain ⟨ε, h3, e0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have e0 : 0 < ε := e0
  set n : ℝ := 1 + Fintype.card ι * ε with hn
  have n0 : 0 < n := by positivity
  let w : ι → S → ℝ := fun k y => n⁻¹ * (f k y + ε)
  have w0 : ∀ k y, 0 < w k y := fun k y => mul_pos (inv_pos.2 n0) (add_pos_of_nonneg_of_pos (f0 k y) e0)
  have ws : ∀ q y, ∑ k, w k y * d q k y = n⁻¹ * ∑ k, (f k y + ε) * d q k y := fun q y => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have np : ∀ q, ¬ G q → ∀ y, 0 < ∑ k, w k y * d q k y := fun q hq y => by rw [ws]; exact mul_pos (inv_pos.2 n0) (h3 q hq y (Set.mem_univ y))
  have dn : ∀ q, G q → ∀ k y, 0 ≤ d q k y := fun q hq k y => by obtain ⟨κ, a, b⟩ := h1 q hq k; rw [b]; exact a
  refine ⟨w, fun q => G q ∧ ∀ k y, d q k y = 0, fun k => continuous_const.mul ((f k).continuous.add continuous_const), w0, fun y => ?_, fun q y => ?_, fun q y => ?_, fun q h => h.1, fun q a b => ⟨a, b⟩⟩
  · show ∑ k, n⁻¹ * (f k y + ε) = 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, f1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact inv_mul_cancel₀ n0.ne'
  · by_cases hq : G q
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (w0 k y).le (dn q hq k y)
    · exact (np q hq y).le
  · refine ⟨fun h => ?_, fun h => Finset.sum_eq_zero fun k _ => by rw [h.2, mul_zero]⟩
    have hq : G q := by by_contra hq; exact (np q hq y).ne' h
    refine ⟨hq, fun k y' => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (w0 k y).le (dn q hq k y)).1 h k (Finset.mem_univ _)
    obtain ⟨κ, -, b⟩ := h1 q hq k
    rw [b] at this ⊢
    exact (mul_eq_zero.1 this).resolve_left (w0 k y).ne'

section inc

variable {n : ℕ} {V : Type} [Fintype V] {p : V → EV n}

theorem InC.add {x y : EV n} (hx : InC p x) (hy : InC p y) : InC p (x + y) := by
  obtain ⟨b, b0, rfl⟩ := hx; obtain ⟨c, c0, rfl⟩ := hy
  exact ⟨fun v => b v + c v, fun v => add_nonneg (b0 v) (c0 v), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm⟩

theorem InC.smul {x : EV n} (hx : InC p x) {t : ℝ} (t0 : 0 ≤ t) : InC p (t • x) := by
  obtain ⟨b, b0, rfl⟩ := hx
  exact ⟨fun v => t * b v, fun v => mul_nonneg t0 (b0 v), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _⟩

theorem InC.zero : InC p 0 := ⟨0, fun _ => le_rfl, by simp⟩

theorem InC.pt (v : V) : InC p (p v) := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs; exacts [zero_le_one, le_rfl], ?_⟩
  rw [Finset.sum_eq_single v (fun w _ q => by simp [q]) fun q => absurd (Finset.mem_univ v) q]; simp

theorem InC.sum {ι : Type} (I : Finset ι) (g : ι → EV n) (h : ∀ i ∈ I, InC p (g i)) : InC p (∑ i ∈ I, g i) := Finset.sum_induction g (InC p) (fun _ _ => InC.add) InC.zero h

theorem InC.span {x : EV n} (hx : InC p x) : x ∈ Submodule.span ℝ (Set.range p) := by
  obtain ⟨b, -, rfl⟩ := hx; exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- forms describe the cone, one point with all forms positive: the vectors span -/
theorem span_top {F : Type} [Finite F] {m : F → EV n} (cov : ∀ z, (∀ f, 0 ≤ m f ⬝ᵥ z) → InC p z) (o : EV n) (ho : ∀ f, 0 < m f ⬝ᵥ o) : Submodule.span ℝ (Set.range p) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have : ∀ᶠ t : ℝ in atTop, ∀ f, 0 ≤ m f ⬝ᵥ (z + t • o) := eventually_all.2 fun f => by
    filter_upwards [eventually_ge_atTop (-(m f ⬝ᵥ z) / (m f ⬝ᵥ o))] with t ht
    rw [div_le_iff₀ (ho f)] at ht
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  obtain ⟨t, ht⟩ := this.exists
  have a := (cov _ ht).span
  have b := (cov o fun f => (ho f).le).span
  have := Submodule.sub_mem _ a (Submodule.smul_mem _ t b)
  rwa [add_sub_cancel_right] at this

end inc

theorem cv_up {S : Type} [TopologicalSpace S] {n : ℕ} {r : S → ℝ} {u : S → EV n} (h : Continuous r) (h' : ∀ i, Continuous fun y => u y i) : CV (Cn S) fun y => up (r y) (u y) := fun i => by
  show Continuous _
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [up] using h
  · simpa [up] using h' k

set_option maxHeartbeats 1000000 in
/-- **WELD** -/
theorem weld_of (G0 : Gauge) (TF : TabFam) : Weld := by
  classical
  intro S _ _ _ neS J _ U Φ _ _ p m Z φ a c τ J2 C t0 St
  obtain ⟨W, _, K, A0, T, D, Bo⟩ := bod_of C t0 St
  choose A' η' N' hA' No Ny Ad' bod' pos' in' jn' using loc G0 J2 C t0 D Bo
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N' fun y _ => (No y).mem_nhds (Ny y)
  let ι := {y // y ∈ t}
  have cov : ∀ y, ∃ k : ι, y ∈ N' k.1 := fun y => by
    obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y)); exact ⟨⟨k, hk⟩, hy⟩
  have neι : Nonempty ι := ⟨(cov neS.some).choose⟩
  let A := A0 ∪ t.biUnion A'
  have hA : A0 ⊆ A := Finset.subset_union_left
  have hk : ∀ k : ι, A' k.1 ⊆ A := fun k => (Finset.subset_biUnion_of_mem A' k.2).trans Finset.subset_union_right
  obtain ⟨H, HC, hH⟩ := cl_fin A (Cc K)
  have LA : ∀ g ∈ Cc K, Ln K T (cl A g) := fun g hg => ln_cl D hA hg
  choose! R R1 R2 using fun (g : W → ℝ) (hg : g ∈ Cc K) => cl_gen A g fun x hx => (cl_sub D hA hg hx).1
  have Adk : ∀ (k : ι), ∀ g ∈ Cc K, Add (cl A g) (η' k.1) := fun k g hg => (Ad' k.1 g hg).sub (LA g hg).2.1 (LA g hg).2.2.1 (LA g hg).2.2.2.1 (cl_mono (hk k) g)
  -- the vertices of the bodies
  choose X XC XT X1 using Bo.pt
  let nm : (W → ℝ) → W → ℝ := fun r => (∑ i, r i)⁻¹ • r
  let RR : Finset (W → ℝ) := (((H.biUnion R).filter fun r => r ≠ 0).image nm) ∪ Finset.univ.image fun u : Σ j, U j => X u.1 u.2
  have sp0 : ∀ r ∈ Cc K, r ≠ 0 → 0 < ∑ i, r i := fun r hr h => by
    refine Finset.sum_pos' (fun i _ => hr.1 i) ?_
    by_contra q; push Not at q
    exact h (funext fun i => le_antisymm (q i (Finset.mem_univ i)) (hr.1 i))
  have smC : ∀ r ∈ Cc K, ∀ s : ℝ, 0 ≤ s → s • r ∈ Cc K := fun r hr s hs => ((LA r hr).2.2.2.1 s hs r (cl_self _ _)) |> fun h => (LA r hr).1 h
  have RRp : ∀ r ∈ RR, r ∈ Cc K ∧ ∑ i, r i = 1 := fun r hr => by
    rcases Finset.mem_union.1 hr with h | h
    · obtain ⟨r', h', rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h'
      obtain ⟨g, gH, h3⟩ := Finset.mem_biUnion.1 h1
      have rC := (LA g (HC g gH)).1 (R1 g (HC g gH) r' h3)
      have s0 := sp0 r' rC h2
      refine ⟨smC r' rC _ (inv_pos.2 s0).le, ?_⟩
      show ∑ i, (∑ i, r' i)⁻¹ * r' i = 1
      rw [← Finset.mul_sum, inv_mul_cancel₀ s0.ne']
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨XC _ _, X1 _ _⟩
  have XR : ∀ j v, X j v ∈ RR := fun j v => Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨j, v⟩, Finset.mem_univ _, rfl⟩)
  have RR0 : ∀ r ∈ RR, r ≠ 0 := fun r hr h => by have := (RRp r hr).2; rw [h] at this; simp at this
  -- the pieces and their forms
  let H' := H.filter fun g => Sp T (cl A g)
  have H'C : ∀ g ∈ H', g ∈ Cc K ∧ Sp T (cl A g) := fun g hg => by obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg; exact ⟨HC g h1, h2⟩
  have exθ : ∀ (k : ι) (g : {g // g ∈ H'}), ∃ θ : S → EV 4, (∀ i, Continuous fun y => θ y i) ∧ ∀ y, ∀ x ∈ cl A g.1, θ y ⬝ᵥ T y x = η' k.1 x := fun k g => form_ex D (LA _ (H'C g.1 g.2).1) (H'C g.1 g.2).2 (Adk k _ (H'C g.1 g.2).1)
  choose θ θc hθ using exθ
  let Y := J ⊕ {g // g ∈ H'}
  let ϑ : Y → ι → S → EV 4 := fun f k y => match f with | .inl j => φ j y | .inr g => θ k g y
  have ϑc : ∀ f k, Continuous fun y => ϑ f k y := fun f k => continuous_pi fun i => by
    rcases f with j | g
    exacts [C.fc j i, θc k g i]
  -- the big pieces
  have big : ∀ (k : ι) (g : {g // g ∈ H'}) y, ∀ x ∈ cl (A' k.1) g.1, θ k g y ⬝ᵥ T y x = η' k.1 x := fun k g y x hx => by
    obtain ⟨gC, gs⟩ := H'C g.1 g.2
    have sub := cl_mono (hk k) g.1
    have s' : Sp T (cl (A' k.1) g.1) := by obtain ⟨b, b1, b2⟩ := gs; exact ⟨b, fun i => sub (b1 i), b2⟩
    obtain ⟨θ', -, h'⟩ := form_ex D (ln_cl D (hA' k.1) gC) s' (Ad' k.1 g.1 gC)
    have e0 : θ k g y = θ' y := form_un gs fun x hx => by rw [hθ k g y x hx, h' y x (sub hx)]
    rw [e0]; exact h' y x hx
  let d : Y × {r // r ∈ RR} → ι → S → ℝ := fun q k y => η' k.1 q.2.1 - ϑ q.1 k y ⬝ᵥ T y q.2.1
  let Gq : Y × {r // r ∈ RR} → Prop := fun q => match q.1 with | .inl j => ∀ y, InC (p y j) (T y q.2.1) | .inr g => Rl K T p (cl A g.1) q.2.1
  obtain ⟨w, Zq, wc, w0, w1, v0, vz, ZG, GZ⟩ := wts (fun k : ι => N' k.1) (fun k => No k.1) cov d (fun q k => continuous_const.sub ((ϑc q.1 k).dotProduct (D.ct _))) Gq (fun q hq k => by
      obtain ⟨f, r, hr⟩ := q
      have rC := (RRp r hr).1
      rcases f with j | g
      · exact ⟨0, le_rfl, fun y => sub_eq_zero.2 (bod' k.1 j r rC hq y)⟩
      · obtain ⟨gC, gs⟩ := H'C g.1 g.2
        obtain ⟨κ, hκ⟩ := Rl.const (φ := φ) D (LA _ gC).1 gs (bod' k.1) rC hq
        have e : ∀ y, η' k.1 r - θ k g y ⬝ᵥ T y r = η' k.1 r - κ := fun y => by rw [hκ y _ (hθ k g y)]
        refine ⟨η' k.1 r - κ, ?_, e⟩
        rw [← e k.1]
        have s' : Sp T (cl (A' k.1) g.1) := by obtain ⟨b, b1, b2⟩ := gs; exact ⟨b, fun i => cl_mono (hk k) g.1 (b1 i), b2⟩
        exact (in' k.1 k.1 (Ny k.1) g.1 gC s' _ (big k g k.1) r rC).1) (fun q hq k y hy => by
      obtain ⟨f, r, hr⟩ := q
      have rC := (RRp r hr).1
      rcases f with j | g
      · obtain ⟨h1, h2⟩ := jn' k.1 y hy j r rC
        exact lt_of_le_of_ne h1 fun e => hq (h2 e.symm)
      · obtain ⟨gC, gs⟩ := H'C g.1 g.2
        have s' : Sp T (cl (A' k.1) g.1) := by obtain ⟨b, b1, b2⟩ := gs; exact ⟨b, fun i => cl_mono (hk k) g.1 (b1 i), b2⟩
        obtain ⟨h1, h2⟩ := in' k.1 y hy g.1 gC s' _ (big k g y) r rC
        exact lt_of_le_of_ne h1 fun e => hq ((h2 e.symm).mono (cl_mono (hk k) g.1)))
  let Hh : S → (W → ℝ) → ℝ := fun y r => ∑ k, w k y * η' k.1 r
  let Θ : Y → S → EV 4 := fun f y => ∑ k, w k y • ϑ f k y
  let x : S → Option {r // r ∈ RR} → EV 5 := fun y o => o.elim (up 1 0) fun r => up (Hh y r.1) (T y r.1)
  let M : S → Y → EV 5 := fun y f => up 1 (-Θ f y)
  let Zt : Y → Option {r // r ∈ RR} → Prop := fun f o => o.elim False fun r => Zq (f, r)
  have Θj : ∀ j y, Θ (.inl j) y = φ j y := fun j y => by show ∑ k, w k y • φ j y = _; rw [← Finset.sum_smul, w1, one_smul]
  have Θd : ∀ f y z, Θ f y ⬝ᵥ z = ∑ k, w k y * (ϑ f k y ⬝ᵥ z) := fun f y z => by
    show (∑ k, w k y • ϑ f k y) ⬝ᵥ z = _
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun k _ => smul_dotProduct _ _ _
  have Mu : ∀ y f s z, M y f ⬝ᵥ up s z = s - Θ f y ⬝ᵥ z := fun y f s z => by show up 1 _ ⬝ᵥ _ = _; rw [up_dot, one_mul, neg_dotProduct]; ring
  have Mn : ∀ y f, M y f ⬝ᵥ x y none = 1 := fun y f => by show M y f ⬝ᵥ up 1 0 = 1; rw [Mu, dotProduct_zero, sub_zero]
  have Mr : ∀ y f r, M y f ⬝ᵥ x y (some r) = ∑ k, w k y * d (f, r) k y := fun y f r => by
    show M y f ⬝ᵥ up _ _ = _
    rw [Mu, Θd, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  have Hadd : ∀ y, ∀ g ∈ Cc K, Add (cl A g) (Hh y) := fun y g hg => by
    have B := LA g hg
    refine ⟨B.2.1, B.2.2.1, B.2.2.2.1, fun u hu v hv => ?_, fun s hs u hu => ?_⟩
    · show ∑ k, _ = ∑ k, _ + ∑ k, _
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [(Adk k g hg).ga u hu v hv, mul_add]
    · show ∑ k, _ = s • ∑ k, _
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [(Adk k g hg).gs s hs u hu, smul_eq_mul, smul_eq_mul]; ring
  have Hbod : ∀ y j, ∀ r ∈ Cc K, (∀ y, InC (p y j) (T y r)) → Hh y r = φ j y ⬝ᵥ T y r := fun y j r rC h => by
    show ∑ k, _ = _
    simp only [bod' _ j r rC h y]
    rw [← Finset.sum_mul, w1, one_mul]
  have Hpos : ∀ y, ∀ r ∈ RR, 0 < Hh y r := fun y r hr => Finset.sum_pos (fun k _ => mul_pos (w0 k y) (pos' k.1 r (RRp r hr).1 (RR0 r hr))) Finset.univ_nonempty
  have hϑ : ∀ (k : ι) (g : {g // g ∈ H'}) y, ∀ b ∈ cl A g.1, ϑ (.inr g) k y ⬝ᵥ T y b = η' k.1 b := fun k g y b hb => hθ k g y b hb
  have Θg : ∀ (g : {g // g ∈ H'}) y, ∀ b ∈ cl A g.1, Θ (.inr g) y ⬝ᵥ T y b = Hh y b := fun g y b hb => by
    exact (Θd (.inr g) y _).trans (Finset.sum_congr rfl fun k _ => by rw [hϑ k g y b hb])
  have Hc : ∀ r, Continuous fun y => Hh y r := fun r => by
    show Continuous fun y => ∑ k, w k y * η' k.1 r
    fun_prop
  have Θc : ∀ f, Continuous fun y => Θ f y := fun f => by
    have := ϑc f
    show Continuous fun y => ∑ k, w k y • ϑ f k y
    fun_prop
  have xc : ∀ o, CV (Cn S) fun y => x y o := fun o => by
    cases o with
    | none => exact fun i => continuous_const
    | some r => exact cv_up (Hc r.1) fun i => (continuous_apply i).comp (D.ct r.1)
  have Mc : ∀ f, CV (Cn S) fun y => M y f := fun f => cv_up continuous_const fun i => (continuous_apply i).comp (Θc f).neg
  have xs : ∀ y (r : {r // r ∈ RR}), x y (some r) = up (Hh y r.1) (T y r.1) := fun y r => rfl
  have xn : ∀ y, x y none = up 1 0 := fun y => rfl
  have M0 : ∀ y f, M y f 0 = 1 := fun y f => up_zero _ _
  have Mj : ∀ j y, M y (.inl j) = up 1 (-φ j y) := fun j y => by show up 1 (-Θ (.inl j) y) = _; rw [Θj]
  have Zj : ∀ j (r : {r // r ∈ RR}), Zq (.inl j, r) ↔ ∀ y, InC (p y j) (T y r.1) := fun j r =>
    ⟨fun h => ZG _ h, fun h => GZ (.inl j, r) h fun k y => sub_eq_zero.2 (bod' k.1 j r.1 (RRp r.1 r.2).1 h y)⟩
  have nR : ∀ g ∈ H, ∀ r ∈ R g, r ≠ 0 → nm r ∈ RR := fun g gH r hr r0 => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨g, gH, hr⟩, r0⟩))
  have nme : ∀ r, nm r = (∑ i, r i)⁻¹ • r := fun r => rfl
  have nnM : ∀ y f o, 0 ≤ M y f ⬝ᵥ x y o := fun y f o => by
    cases o with
    | none => rw [Mn]; exact zero_le_one
    | some r => rw [Mr]; exact v0 (f, r) y
  have tabM : ∀ y f o, M y f ⬝ᵥ x y o = 0 ↔ Zt f o := fun y f o => by
    cases o with
    | none => rw [Mn]; exact ⟨fun h => absurd h one_ne_zero, fun h => h.elim⟩
    | some r => rw [Mr]; exact vz (f, r) y
  have H'm : ∀ g ∈ H, Sp T (cl A g) → g ∈ H' := fun g h1 h2 => Finset.mem_filter.2 ⟨h1, h2⟩
  clear v0 vz ZG GZ Mr Θd hϑ bod' pos' in' jn' big
  clear_value x M Θ Hh d ϑ Gq RR nm H'
  -- the cone of the vectors is the cone of the forms
  have cone : ∀ y z, (∀ f, 0 ≤ M y f ⬝ᵥ z) → InC (x y) z := fun y z hz => by
    obtain ⟨b, bC, hb⟩ := D.sur y (Fin.tail z)
    obtain ⟨g0, g0C, sp, bg⟩ := cover D hA bC
    obtain ⟨g, gH, eg⟩ := hH g0 g0C
    have gC := HC g gH
    have bm : b ∈ cl A g := by rw [eg]; exact bg
    have gH' : g ∈ H' := H'm g gH (by rw [eg]; exact sp)
    have ez : z = up (z 0) (T y b) := by rw [hb]; exact (up_eta z).symm
    have h0 : 0 ≤ z 0 - Hh y b := by
      have := hz (.inr ⟨g, gH'⟩)
      have e3 : M y (.inr ⟨g, gH'⟩) ⬝ᵥ z = z 0 - Θ (.inr ⟨g, gH'⟩) y ⬝ᵥ T y b := by
        conv_lhs => rw [ez]
        exact Mu _ _ _ _
      rw [e3, Θg ⟨g, gH'⟩ y b bm] at this; exact this
    obtain ⟨β, β0, eb⟩ := R2 g gC b bm
    have s1 := ((Hadd y g gC).sum (R g) β id (fun r _ => β0 r) fun r hr => R1 g gC r hr).2
    have s2 := (((LA g gC).add D y).sum (R g) β id (fun r _ => β0 r) fun r hr => R1 g gC r hr).2
    simp only [id] at s1 s2
    rw [← eb] at s1 s2
    have e : z = (z 0 - Hh y b) • x y none + ∑ r ∈ R g, β r • up (Hh y r) (T y r) := by
      have us : ∀ I : Finset (W → ℝ), ∑ r ∈ I, β r • up (Hh y r) (T y r) = up (∑ r ∈ I, β r • Hh y r) (∑ r ∈ I, β r • T y r) := fun I => by
        induction I using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [up]
        | insert r I hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, Finset.sum_insert hr, ih, up_smul, up_add]; rfl
      rw [us, ← s1, ← s2]
      rw [xn, up_smul, up_add, smul_zero, zero_add, mul_one, sub_add_cancel]; exact ez
    rw [e]
    refine ((InC.pt none).smul h0).add (InC.sum _ _ fun r hr => InC.smul ?_ (β0 r))
    have rm := R1 g gC r hr
    have rC := (LA g gC).1 rm
    by_cases r0 : r = 0
    · rw [r0, (Hadd y g gC).zero, ((LA g gC).add D y).zero]
      have : up (0 : ℝ) (0 : EV 4) = 0 := by funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [up]
      rw [this]; exact InC.zero
    · have s0 := sp0 r rC r0
      have rR : nm r ∈ RR := nR g gH r hr r0
      have e2 : up (Hh y r) (T y r) = (∑ i, r i) • x y (some ⟨nm r, rR⟩) := by
        rw [xs]; show _ = _ • up (Hh y (nm r)) (T y (nm r))
        rw [nme, (Hadd y g gC).gs _ (inv_pos.2 s0).le r rm, D.hm y _ r (inv_pos.2 s0).le, up_smul, smul_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ s0.ne', one_mul, one_smul]
      rw [e2]; exact (InC.pt _).smul s0.le
  obtain ⟨A1, B1, FF, vk, fk⟩ := TF S (Cn S) (Option {r // r ∈ RR}) Y x M Zt xc Mc nnM tabM (fun y => ⟨up 1 0, fun o => by
      cases o with
      | none => rw [xn, up_dot, dotProduct_zero]; norm_num
      | some r => rw [xs, up_dot, zero_dotProduct, one_mul, add_zero]; exact Hpos y r.1 r.2⟩)
    (fun y => span_top (cone y) (x y none) fun f => by rw [Mn]; exact zero_lt_one) (fun f => ⟨none, id⟩) cone
  have ZX : ∀ j v, Zq (.inl j, ⟨X j v, XR j v⟩) := fun j v => (Zj j _).2 fun y => by rw [XT]; exact InC.pt v
  have HX : ∀ y j v, Hh y (X j v) = 1 := fun y j v => by rw [Hbod y j _ (XC j v) fun y => by rw [XT]; exact InC.pt v, XT, C.one]
  have xX : ∀ y j v, x y (some ⟨X j v, XR j v⟩) = up 1 (p y j v) := fun y j v => by rw [xs]; show up (Hh y (X j v)) (T y (X j v)) = _; rw [HX, XT]
  have uniq : ∀ y j v (r : {r // r ∈ RR}) (s : ℝ), 0 ≤ s → T y r.1 = s • p y j v → r = ⟨X j v, XR j v⟩ := fun y j v r s hs e => by
    have e1 : r.1 = s • X j v := D.inj y _ (RRp r.1 r.2).1 _ (smC _ (XC j v) s hs) (by rw [D.hm y s _ hs, XT, e])
    have e2 := (RRp r.1 r.2).2
    rw [e1] at e2
    simp only [Pi.smul_apply, smul_eq_mul] at e2
    rw [← Finset.mul_sum, X1, mul_one] at e2
    exact Subtype.ext (by rw [e1, e2, one_smul])
  -- a nonnegative number that a body has on its own cone
  have φnn : ∀ y j z, InC (p y j) z → 0 ≤ φ j y ⬝ᵥ z := fun y j z hz => by
    obtain ⟨b, b0, rfl⟩ := hz
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul, C.one, smul_eq_mul, mul_one]; exact b0 v
  -- the vertices stay
  have VA : ∀ j v, (some ⟨X j v, XR j v⟩ : Option {r // r ∈ RR}) ∈ A1 := fun j v => by
    obtain ⟨y⟩ := neS
    set o0 : Option {r // r ∈ RR} := some ⟨X j v, XR j v⟩ with ho
    obtain ⟨w', wA, w1', w2⟩ := vk o0 fun w' hw f hf => by
      have a1 := hw (.inl j) (ZX j v)
      rcases w' with _ | r
      · exact a1.elim
      suffices r = ⟨X j v, XR j v⟩ by rw [this] at hf; exact hf
      have rI := (Zj j r).1 a1 y
      have ev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ f, ¬ Zt f o0 → 0 < M y f ⬝ᵥ (x y o0 - δ • x y (some r)) := eventually_all.2 fun f => by
        by_cases q : Zt f o0
        · exact .of_forall fun _ h => absurd q h
        · have p0 : 0 < M y f ⬝ᵥ x y o0 := lt_of_le_of_ne (nnM y f o0) fun e => q ((tabM y f o0).1 e.symm)
          have c1 : Continuous fun δ : ℝ => M y f ⬝ᵥ (x y o0 - δ • x y (some r)) := by
            simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; fun_prop
          refine (c1.continuousAt.eventually (lt_mem_nhds ?_)).mono fun _ h _ => h
          show 0 < M y f ⬝ᵥ (x y o0 - (0 : ℝ) • x y (some r))
          rw [zero_smul, sub_zero]; exact p0
      obtain ⟨δ, hδ, δ0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      have δ0 : 0 < δ := δ0
      obtain ⟨b, b0, hb⟩ := cone y (x y o0 - δ • x y (some r)) fun f => by
        by_cases q : Zt f o0
        · rw [dotProduct_sub, dotProduct_smul, (tabM y f o0).2 q, (tabM y f (some r)).2 (hw f q), smul_zero, sub_zero]
        · exact (hδ f q).le
      have L0 : M y (.inl j) ⬝ᵥ (x y o0 - δ • x y (some r)) = 0 := by rw [dotProduct_sub, dotProduct_smul, (tabM y _ o0).2 (ZX j v), (tabM y _ (some r)).2 a1, smul_zero, sub_zero]
      rw [hb, dotProduct_sum] at L0
      have each := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => by rw [dotProduct_smul]; exact mul_nonneg (b0 o) (nnM y _ o)).1 L0
      have tl : ∀ o, InC (p y j) (Fin.tail (b o • x y o)) := fun o => by
        by_cases q : b o = 0
        · rw [q, zero_smul]; exact InC.zero
        · have := each o (Finset.mem_univ _)
          rw [dotProduct_smul, smul_eq_mul] at this
          have z := (tabM y _ o).1 ((mul_eq_zero.1 this).resolve_left q)
          rcases o with _ | r'
          · exact z.elim
          · have : Fin.tail (b (some r') • x y (some r')) = b (some r') • T y r'.1 := by rw [xs, up_smul, up_tail]
            rw [this]; exact ((Zj j r').1 z y).smul (b0 _)
      have I1 : InC (p y j) (p y j v - δ • T y r.1) := by
        have e1 : p y j v - δ • T y r.1 = ∑ o, Fin.tail (b o • x y o) := by
          have e2 := congrArg Fin.tail hb
          have e3 : Fin.tail (x y o0 - δ • x y (some r)) = p y j v - δ • T y r.1 := by
            rw [ho, xX, xs]; funext i; simp [Fin.tail, up]
          rw [← e3, e2]; funext i; simp [Fin.tail, Finset.sum_apply]
        rw [e1]; exact InC.sum _ _ fun o _ => tl o
      have P := (C.fam j).pol y
      have mnn : ∀ F z, InC (p y j) z → 0 ≤ m y j F ⬝ᵥ z := fun F z hz => by
        obtain ⟨b, b0, rfl⟩ := hz
        rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (b0 v) (P.nn F v)
      obtain ⟨κ, hκ⟩ := P.kv v (T y r.1) fun F hF => by
        have q1 := mnn F _ I1
        have q2 := mnn F _ rI
        rw [dotProduct_sub, dotProduct_smul, hF, zero_sub, smul_eq_mul] at q1
        have : δ * (m y j F ⬝ᵥ T y r.1) ≤ 0 := by linarith
        exact le_antisymm (by by_contra k; push Not at k; exact absurd (mul_pos δ0 k) (not_lt.2 this)) q2
      refine uniq y j v r κ ?_ hκ
      have := φnn y j _ rI
      rwa [hκ, dotProduct_smul, C.one, smul_eq_mul, mul_one] at this
    have a1 : Zt (.inl j) w' := (w1' (.inl j)).2 (ZX j v)
    rcases w' with _ | r
    · exact a1.elim
    obtain ⟨s, s0, e⟩ := w2 y
    have e' : T y r.1 = s • p y j v := by
      rw [ho, xX, xs, up_smul] at e; exact (up_inj e).2
    rw [ho, ← uniq y j v r s s0.le e']; exact wA
  -- the facets stay
  have FB : ∀ j, ∃ f' ∈ B1, ∀ o, Zt f' o ↔ Zt (.inl j) o := fun j => fk (.inl j) fun y => by
    have sp : Submodule.span ℝ (Set.range (p y j)) = ⊤ := span_top (F := Φ j) (m := m y j) (fun z hz => ((C.fam j).pol y).comp z hz) (c j y) (C.inn y j)
    let Λ : EV 4 →ₗ[ℝ] EV 5 := { toFun := fun z => up (φ j y ⬝ᵥ z) z, map_add' := fun u v => by rw [up_add, dotProduct_add], map_smul' := fun s u => by rw [RingHom.id_apply, up_smul, dotProduct_smul, smul_eq_mul] }
    have inj : Function.Injective Λ := fun u v h => (up_inj h).2
    have le : LinearMap.range Λ ≤ Submodule.span ℝ (x y '' {w | Zt (.inl j) w}) := by
      rw [← Submodule.map_top, ← sp, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨some ⟨X j v, XR j v⟩, ZX j v, ?_⟩
      rw [xX]; show _ = up (φ j y ⬝ᵥ p y j v) (p y j v); rw [C.one]
    have := Submodule.finrank_mono le
    rwa [LinearMap.finrank_range_of_inj inj, finrank_fin_fun] at this
  choose F0 F0B F0Z using FB
  let F : J → {f // f ∈ B1} := fun j => ⟨F0 j, F0B j⟩
  have FM : ∀ j y, M y (F j).1 = up 1 (-φ j y) := fun j y => by
    obtain ⟨κ, hκ⟩ := (FF.pol y).kf (F j) (M y (.inl j)) fun o ho => (tabM y _ _).2 ((F0Z j o.1).1 ((tabM y _ _).1 ho))
    have h0 := congrFun hκ 0
    have a1 := M0 y (.inl j)
    have a2 := M0 y (F j).1
    rw [Pi.smul_apply, smul_eq_mul, a1, a2, mul_one] at h0
    rw [← h0, one_smul] at hκ
    rw [← hκ, Mj]
  have far : ∀ i j, i ≠ j → ∀ v, ¬ Zt (.inl i) (some ⟨X j v, XR j v⟩) := fun i j ij v h => by
    obtain ⟨y⟩ := neS
    have := (tabM y _ _).2 h
    rw [xX, Mu, Θj] at this
    have := C.lt y i j ij v; linarith
  have Une : ∀ j, Nonempty (U j) := fun j => by
    obtain ⟨y⟩ := neS
    obtain ⟨-, v, -⟩ := pol_inc ((C.fam j).pol y); exact ⟨v⟩
  have Finj : Function.Injective F := fun i j h => by
    by_contra ij
    obtain ⟨v⟩ := Une j
    have e : F0 i = F0 j := congrArg Subtype.val h
    exact far i j ij v ((F0Z i _).1 (by rw [e]; exact (F0Z j _).2 (ZX j v)))
  -- the vectors of the facet j are the vertices of the body j
  have on : ∀ j (o : {o // o ∈ A1}), Zt (.inl j) o.1 → ∃ v, o = ⟨some ⟨X j v, XR j v⟩, VA j v⟩ := fun j o h => by
    obtain ⟨y⟩ := neS
    obtain ⟨o, oA⟩ := o
    rcases o with _ | r
    · exact h.elim
    have rI := (Zj j r).1 h
    have rC := (RRp r.1 r.2).1
    obtain ⟨b, b0, hb⟩ := rI y
    have ex : x y (some r) = ∑ v, b v • x y (some ⟨X j v, XR j v⟩) := by
      have us : ∀ I : Finset (U j), ∑ v ∈ I, b v • x y (some ⟨X j v, XR j v⟩) = up (∑ v ∈ I, b v) (∑ v ∈ I, b v • p y j v) := fun I => by
        induction I using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [up]
        | insert v I hv ih => rw [Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv, ih, xX, up_smul, up_add, mul_one]
      rw [us, ← hb, xs, Hbod y j r.1 rC rI]
      congr 1
      rw [hb, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, C.one, smul_eq_mul, mul_one]
    obtain ⟨v, hv⟩ : ∃ v, b v ≠ 0 := by
      by_contra q; push Not at q
      have := Hpos y r.1 r.2
      rw [Hbod y j r.1 rC rI, hb] at this
      simp [q] at this
    refine ⟨v, ?_⟩
    obtain ⟨κ, hκ⟩ := (FF.pol y).kv ⟨some r, oA⟩ (x y (some ⟨X j v, XR j v⟩)) fun f hf => by
      have hf : M y f.1 ⬝ᵥ x y (some r) = 0 := hf
      rw [ex, dotProduct_sum] at hf
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (b0 v) (nnM y _ _)).1 hf v (Finset.mem_univ _)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hv
    exact ((FF.pol y).iv ⟨some r, oA⟩ ⟨some ⟨X j v, XR j v⟩, VA j v⟩ κ hκ).symm
  -- the factors a_j
  let σ : S → {f // f ∈ B1} → ℝ := fun y f => if h : ∃ j, F j = f then a h.choose y else 1
  have σj : ∀ y j, σ y (F j) = a j y := fun y j => by
    have h : ∃ i, F i = F j := ⟨j, rfl⟩
    show (if h : ∃ i, F i = F j then a h.choose y else 1) = _
    rw [dif_pos h, Finj h.choose_spec]
  have σ0 : ∀ y f, 0 < σ y f := fun y f => by
    show 0 < (if h : ∃ j, F j = f then a h.choose y else 1)
    split_ifs with h
    exacts [C.a0 y _, zero_lt_one]
  have σc : ∀ f, Continuous fun y => σ y f := fun f => by
    by_cases h : ∃ j, F j = f
    · obtain ⟨j, rfl⟩ := h; simp only [σj]; exact C.ac j
    · have : (fun y => σ y f) = fun _ => 1 := funext fun y => dif_neg h
      rw [this]; exact continuous_const
  refine ⟨{o // o ∈ A1}, {f // f ∈ B1}, inferInstance, inferInstance, fun y o => x y o.1, fun y f => σ y f • M y f.1, fun f o => Zt f.1 o.1, fun j v => ⟨some ⟨X j v, XR j v⟩, VA j v⟩, F, ⟨fun y => ?_, fun y f o => ?_, FF.xr, fun f i => ?_⟩, fun y j v => xX y j v, fun y j => ?_, fun j o => ⟨fun h => on j o ((F0Z j _).1 h), ?_⟩, fun j v v' h => ?_, fun i j ij o h h' => ?_⟩
  · have := pol_scale (FF.pol y) (k := fun _ => 1) (a := σ y) (fun _ => zero_lt_one) (σ0 y)
    simpa only [one_smul] using this
  · rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, tabM]
    exact ⟨fun h => h.resolve_left (σ0 y f).ne', .inr⟩
  · exact (σc f).mul (Mc f.1 i)
  · show σ y (F j) • M y (F j).1 = _
    rw [σj, FM]; rfl
  · rintro ⟨v, rfl⟩; exact (F0Z j _).2 (ZX j v)
  · obtain ⟨y⟩ := neS
    have e1 : X j v = X j v' := congrArg Subtype.val (Option.some.inj (congrArg Subtype.val h))
    exact C.inj y j (by rw [← XT, ← XT, e1])
  · obtain ⟨v, rfl⟩ := on j o ((F0Z j _).1 h')
    exact far i j ij v ((F0Z i _).1 h)

end PT4.Jq
