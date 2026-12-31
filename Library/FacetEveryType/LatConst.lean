/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostPol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
When the face lattice of a list of vectors of R^5 is locally constant.
`lc`: let x0 be a finite list that spans. For all lists x near x0: if the zero vectors of each extreme form of x0 still lie in a hyperplane at x, then x and x0 have the same faces, by names, in both directions. `li_const`: in a family of lists, continuous near a point, there are parameters as near as wanted at which the independent subsets do not change on a neighbourhood.

(lc) The unit forms are compact. A unit form that is 0 at the names A of an extreme form of x0 is a multiple of it, so near x0 a unit form that is 0 at A has one sign outside of A: the extreme forms persist, and with sums (`cone_ind`) all faces of x0. Conversely let z be extreme at x with zeros B. A limit gives a form z1 >= 0 on x0 with zeros A1 that contain B; A1 is a face of x also, given by a form that is 0 on B, so it is a multiple of z and A1 = B. (li_const) The set of independent subsets can only grow near a point; take a point near the given one where its number is greatest.

Notes on the statements. No genericity is assumed; no cited theorem.

=== STATEMENTS
* lc, li_const : Let x0 be a finite list of vectors that spans R^5. For all lists x near x0: if the zero vectors of each extreme non-negative form of x0 lie in a hyperplane also at x, then x and x0 have the same faces, by names (`lc`). In a continuous family of lists there are parameters, as near as one likes to a given one, near which the independent subsets do not change (`li_const`).
* cone_dot : The induction over sums of extreme forms, with vectors
-/

/-! # Facet every type: lat const

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Cls

namespace PT4.Pb

open PT4.Fv

def Extr {U : Type} (x : U → E5) (z : E5) : Prop :=
  z ≠ 0 ∧ (∀ u, 0 ≤ z ⬝ᵥ x u) ∧ ∀ D : E5, (∀ u, z ⬝ᵥ x u = 0 → D ⬝ᵥ x u = 0) → ∃ c : ℝ, D = c • z

theorem dot_cont {U : Type} (u : U) : Continuous fun q : (U → E5) × E5 => q.2 ⬝ᵥ q.1 u := by
  simp only [dotProduct]; fun_prop

abbrev Sph : Set E5 := Metric.sphere (0 : E5) 1

theorem sph_ne {z : E5} (h : z ∈ Sph) : z ≠ 0 := by
  rintro rfl; simp at h

theorem sph_scale {z : E5} (h : z ≠ 0) : ∃ c : ℝ, 0 < c ∧ c • z ∈ Sph := by
  have := norm_pos_iff.2 h
  refine ⟨‖z‖⁻¹, inv_pos.2 this, ?_⟩
  simp [norm_smul, this.ne']

theorem tube {U : Type} (x0 : U → E5) (P : (U → E5) → E5 → Prop) (h : ∀ z ∈ Sph, ∀ᶠ q in 𝓝 (x0, z), P q.1 q.2) : ∀ᶠ x in 𝓝 x0, ∀ z ∈ Sph, P x z :=
  (isCompact_sphere (0 : E5) 1).eventually_forall_of_forall_eventually h

/-- the induction over sums of extreme forms, with vectors -/
theorem cone_dot {U : Type} [Finite U] (x : U → E5) (hs : ∀ D : E5, (∀ u, D ⬝ᵥ x u = 0) → D = 0) (P : Set U → Prop) (h0 : P Set.univ) (hi : ∀ A B, P A → P B → P (A ∩ B))
    (he : ∀ z, Extr x z → P {u | z ⬝ᵥ x u = 0}) (z : E5) (hz : ∀ u, 0 ≤ z ⬝ᵥ x u) : P {u | z ⬝ᵥ x u = 0} := by
  have tov : ∀ φ : Dual ℝ (Fin 5 → ℝ), ∃ z : E5, ∀ y, φ y = z ⬝ᵥ y := fun φ => ⟨fun i => φ (Pi.single i 1), fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : E5) = y i • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]⟩
  let fr : E5 → Dual ℝ (Fin 5 → ℝ) := fun z => { toFun := fun y => z ⬝ᵥ y, map_add' := fun a b => dotProduct_add _ _ _, map_smul' := fun c a => by simp }
  have fe : ∀ z y, fr z y = z ⬝ᵥ y := fun _ _ => rfl
  have ex : ∀ z z' : E5, (∀ y, z ⬝ᵥ y = z' ⬝ᵥ y) → z = z' := fun z z' h => funext fun i => by have := h (Pi.single i 1); simpa using this
  refine cone_ind x ?_ P h0 hi ?_ (fr z) hz
  · intro D hD
    obtain ⟨d, hd⟩ := tov D
    have : d = 0 := hs d fun u => by rw [← hd]; exact hD u
    ext y; simp [hd, this]
  · intro φ n0 hp hr
    obtain ⟨d, hd⟩ := tov φ
    have := he d ⟨fun k => n0 (LinearMap.ext fun y => by rw [hd, k]; simp), fun u => by rw [← hd]; exact hp u, fun D hD => by
      obtain ⟨c, hc⟩ := hr (fr D) fun v hv => hD v (by rw [← hd]; exact hv)
      refine ⟨c, ex _ _ fun y => ?_⟩
      have := LinearMap.congr_fun hc y
      rw [fe, LinearMap.smul_apply, hd] at this
      rw [this, smul_dotProduct]⟩
    simpa only [hd] using this

/-- THE LATTICE IS LOCALLY CONSTANT if the extreme forms keep a hyperplane -/
theorem lc {U : Type} [Finite U] (x0 : U → E5) (hs : ∀ D : E5, (∀ u, D ⬝ᵥ x0 u = 0) → D = 0) :
    ∀ᶠ x in 𝓝 x0, (∀ z0, Extr x0 z0 → ∃ z : E5, z ≠ 0 ∧ ∀ u, z0 ⬝ᵥ x0 u = 0 → z ⬝ᵥ x u = 0) →
      (∀ z : E5, (∀ u, 0 ≤ z ⬝ᵥ x0 u) → ∃ z' : E5, ∀ u, 0 ≤ z' ⬝ᵥ x u ∧ (z' ⬝ᵥ x u = 0 ↔ z ⬝ᵥ x0 u = 0)) ∧
      ∀ z : E5, (∀ u, 0 ≤ z ⬝ᵥ x u) → ∃ z' : E5, ∀ u, 0 ≤ z' ⬝ᵥ x0 u ∧ (z' ⬝ᵥ x0 u = 0 ↔ z ⬝ᵥ x u = 0) := by
  classical
  have := Fintype.ofFinite U
  have E1 : ∀ᶠ x in 𝓝 x0, ∀ A : Set U, (∃ z0, Extr x0 z0 ∧ A = {u | z0 ⬝ᵥ x0 u = 0}) → ∀ z ∈ Sph, (∀ u ∈ A, z ⬝ᵥ x u = 0) → (∀ u, u ∉ A → 0 < z ⬝ᵥ x u) ∨ ∀ u, u ∉ A → z ⬝ᵥ x u < 0 := by
    refine eventually_all.2 fun A => ?_
    by_cases k : ∃ z0, Extr x0 z0 ∧ A = {u | z0 ⬝ᵥ x0 u = 0}
    swap; · exact Eventually.of_forall fun x h => absurd h k
    obtain ⟨z0, e0, hA⟩ := k
    refine (tube x0 (fun x z => (∀ u ∈ A, z ⬝ᵥ x u = 0) → (∀ u, u ∉ A → 0 < z ⬝ᵥ x u) ∨ ∀ u, u ∉ A → z ⬝ᵥ x u < 0) fun z hz => ?_).mono fun x h _ => h
    by_cases v : ∀ u ∈ A, z ⬝ᵥ x0 u = 0
    · obtain ⟨c, hc⟩ := e0.2.2 z fun u hu => v u (by rw [hA]; exact hu)
      have c0 : c ≠ 0 := by rintro rfl; exact sph_ne hz (by rw [hc, zero_smul])
      have pos : ∀ u, u ∉ A → 0 < z0 ⬝ᵥ x0 u := fun u hu => lt_of_le_of_ne (e0.2.1 u) fun q => hu (by rw [hA]; exact q.symm)
      rcases lt_or_gt_of_ne c0 with q | q
      · refine (eventually_all.2 fun u => ?_ : ∀ᶠ q in 𝓝 (x0, z), ∀ u, u ∉ A → q.2 ⬝ᵥ q.1 u < 0).mono fun q h _ => Or.inr h
        by_cases hu : u ∈ A
        · exact Eventually.of_forall fun _ h => absurd hu h
        · refine ((dot_cont u).tendsto (x0, z)).eventually (gt_mem_nhds ?_) |>.mono fun _ h _ => h
          show z ⬝ᵥ x0 u < 0
          rw [hc, smul_dotProduct]; exact mul_neg_of_neg_of_pos q (pos u hu)
      · refine (eventually_all.2 fun u => ?_ : ∀ᶠ q in 𝓝 (x0, z), ∀ u, u ∉ A → 0 < q.2 ⬝ᵥ q.1 u).mono fun q h _ => Or.inl h
        by_cases hu : u ∈ A
        · exact Eventually.of_forall fun _ h => absurd hu h
        · refine ((dot_cont u).tendsto (x0, z)).eventually (lt_mem_nhds ?_) |>.mono fun _ h _ => h
          show 0 < z ⬝ᵥ x0 u
          rw [hc, smul_dotProduct]; exact mul_pos q (pos u hu)
    · push Not at v
      obtain ⟨u, hu, ne⟩ := v
      exact (((dot_cont u).tendsto (x0, z)).eventually (isOpen_ne.mem_nhds ne)).mono fun q h k => absurd (k u hu) h
  have E2 : ∀ᶠ x in 𝓝 x0, ∀ B : Set U, (∃ z ∈ Sph, (∀ u, 0 ≤ z ⬝ᵥ x u) ∧ ∀ u ∈ B, z ⬝ᵥ x u = 0) → ∃ z ∈ Sph, (∀ u, 0 ≤ z ⬝ᵥ x0 u) ∧ ∀ u ∈ B, z ⬝ᵥ x0 u = 0 := by
    refine eventually_all.2 fun B => ?_
    by_cases k : ∃ z ∈ Sph, (∀ u, 0 ≤ z ⬝ᵥ x0 u) ∧ ∀ u ∈ B, z ⬝ᵥ x0 u = 0
    · exact Eventually.of_forall fun x _ => k
    refine (tube x0 (fun x z => ¬ ((∀ u, 0 ≤ z ⬝ᵥ x u) ∧ ∀ u ∈ B, z ⬝ᵥ x u = 0)) fun z hz => ?_).mono fun x h ⟨z, a, b⟩ => absurd b (h z a)
    have k2 : ¬ ((∀ u, 0 ≤ z ⬝ᵥ x0 u) ∧ ∀ u ∈ B, z ⬝ᵥ x0 u = 0) := fun q => k ⟨z, hz, q⟩
    by_cases v : ∀ u, 0 ≤ z ⬝ᵥ x0 u
    · have k3 : ¬ ∀ u ∈ B, z ⬝ᵥ x0 u = 0 := fun q => k2 ⟨v, q⟩
      push Not at k3
      obtain ⟨u, hu, ne⟩ := k3
      exact (((dot_cont u).tendsto (x0, z)).eventually (isOpen_ne.mem_nhds ne)).mono fun q h k => absurd (k.2 u hu) h
    · push Not at v
      obtain ⟨u, hu⟩ := v
      exact (((dot_cont u).tendsto (x0, z)).eventually (gt_mem_nhds hu)).mono fun q h k => absurd (k.1 u) (not_le.2 h)
  have E3 : ∀ᶠ x in 𝓝 x0, ∀ z ∈ Sph, ∃ u, z ⬝ᵥ x u ≠ 0 := tube x0 (fun x z => ∃ u, z ⬝ᵥ x u ≠ 0) fun z hz => by
    by_contra k
    have : ∃ u, z ⬝ᵥ x0 u ≠ 0 := by
      by_contra q; push Not at q; exact sph_ne hz (hs z q)
    obtain ⟨u, ne⟩ := this
    exact k ((((dot_cont u).tendsto (x0, z)).eventually (isOpen_ne.mem_nhds ne)).mono fun q h => ⟨u, h⟩)
  filter_upwards [E1, E2, E3] with x e1 e2 e3 hyp
  have fwd : ∀ z : E5, (∀ u, 0 ≤ z ⬝ᵥ x0 u) → ∃ z' : E5, ∀ u, 0 ≤ z' ⬝ᵥ x u ∧ (z' ⬝ᵥ x u = 0 ↔ z ⬝ᵥ x0 u = 0) := by
    intro z hz
    refine cone_dot x0 hs (fun A => ∃ z' : E5, ∀ u, 0 ≤ z' ⬝ᵥ x u ∧ (z' ⬝ᵥ x u = 0 ↔ u ∈ A)) ⟨0, fun u => by simp⟩ ?_ ?_ z hz
    · rintro A B ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a + b, fun u => ?_⟩
      rw [add_dotProduct, add_eq_zero_iff_of_nonneg (ha u).1 (hb u).1, (ha u).2, (hb u).2]
      exact ⟨add_nonneg (ha u).1 (hb u).1, Iff.rfl⟩
    · intro z0 h0
      obtain ⟨z1, n1, h1⟩ := hyp z0 h0
      obtain ⟨c, c0, hc⟩ := sph_scale n1
      have van : ∀ u, z0 ⬝ᵥ x0 u = 0 → (c • z1) ⬝ᵥ x u = 0 := fun u hu => by rw [smul_dotProduct, h1 u hu, smul_zero]
      rcases e1 _ ⟨z0, h0, rfl⟩ _ hc van with q | q
      · refine ⟨c • z1, fun u => ?_⟩
        by_cases hu : z0 ⬝ᵥ x0 u = 0
        · exact ⟨(van u hu).ge, fun _ => hu, fun _ => van u hu⟩
        · exact ⟨(q u hu).le, fun k => absurd k (q u hu).ne', fun k => absurd k hu⟩
      · refine ⟨-(c • z1), fun u => ?_⟩
        rw [neg_dotProduct]
        by_cases hu : z0 ⬝ᵥ x0 u = 0
        · rw [van u hu]; exact ⟨by simp, fun _ => hu, fun _ => by simp⟩
        · exact ⟨by linarith [q u hu], fun k => absurd (neg_eq_zero.1 k) (q u hu).ne, fun k => absurd k hu⟩
  refine ⟨fwd, fun z hz => ?_⟩
  have hsx : ∀ D : E5, (∀ u, D ⬝ᵥ x u = 0) → D = 0 := fun D hD => by
    by_contra n0
    obtain ⟨c, c0, hc⟩ := sph_scale n0
    obtain ⟨u, hu⟩ := e3 _ hc
    exact hu (by rw [smul_dotProduct, hD u, smul_zero])
  refine cone_dot x hsx (fun A => ∃ z' : E5, ∀ u, 0 ≤ z' ⬝ᵥ x0 u ∧ (z' ⬝ᵥ x0 u = 0 ↔ u ∈ A)) ⟨0, fun u => by simp⟩ ?_ ?_ z hz
  · rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun u => ?_⟩
    rw [add_dotProduct, add_eq_zero_iff_of_nonneg (ha u).1 (hb u).1, (ha u).2, (hb u).2]
    exact ⟨add_nonneg (ha u).1 (hb u).1, Iff.rfl⟩
  · intro z h
    obtain ⟨c, c0, hc⟩ := sph_scale h.1
    obtain ⟨z1, m1, p1, q1⟩ := e2 {u | z ⬝ᵥ x u = 0} ⟨c • z, hc, fun u => by rw [smul_dotProduct]; exact mul_nonneg c0.le (h.2.1 u), fun u hu => by rw [smul_dotProduct, show z ⬝ᵥ x u = 0 from hu, smul_zero]⟩
    obtain ⟨z2, h2⟩ := fwd z1 p1
    obtain ⟨d, hd⟩ := h.2.2 z2 fun u hu => (h2 u).2.2 (q1 u hu)
    have d0 : d ≠ 0 := by
      rintro rfl
      refine sph_ne m1 (hs z1 fun u => (h2 u).2.1 ?_)
      rw [hd, zero_smul, zero_dotProduct]
    refine ⟨z1, fun u => ⟨p1 u, ?_⟩⟩
    rw [← (h2 u).2, hd, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right d0]; rfl

/-- parameters near which the independent subsets are constant -/
theorem li_const {X U : Type} [TopologicalSpace X] [Finite U] (Φ : X → U → E5) (x0 : X) (hc : ∀ᶠ x in 𝓝 x0, ContinuousAt Φ x) (p : X → Prop) (hp : ∀ᶠ x in 𝓝 x0, p x) :
    ∃ x1, p x1 ∧ ∀ᶠ x in 𝓝 x1, ∀ A : Set U, LinearIndependent ℝ (fun a : A => Φ x a) ↔ LinearIndependent ℝ (fun a : A => Φ x1 a) := by
  classical
  have := Fintype.ofFinite U
  obtain ⟨N, hN, oN, xN⟩ := eventually_nhds_iff.1 (hc.and hp)
  let n : X → ℕ := fun x => (Finset.univ.filter fun A : Set U => LinearIndependent ℝ (fun a : A => Φ x a)).card
  have bd : ∀ x, n x ≤ Fintype.card (Set U) := fun x => Finset.card_le_univ _
  obtain ⟨x1, h1, h2⟩ : ∃ x1 ∈ N, ∀ x ∈ N, n x ≤ n x1 := by
    let P : ℕ → Prop := fun k => ∃ x ∈ N, n x = k
    have h0 : P (n x0) := ⟨x0, xN, rfl⟩
    obtain ⟨x1, a, b⟩ := Nat.findGreatest_spec (P := P) (bd x0) h0
    exact ⟨x1, a, fun x hx => by rw [b]; exact Nat.le_findGreatest (bd x) ⟨x, hx, rfl⟩⟩
  refine ⟨x1, (hN x1 h1).2, ?_⟩
  have up : ∀ᶠ x in 𝓝 x1, ∀ A : Set U, LinearIndependent ℝ (fun a : A => Φ x1 a) → LinearIndependent ℝ (fun a : A => Φ x a) := eventually_all.2 fun A => by
    by_cases k : LinearIndependent ℝ (fun a : A => Φ x1 a)
    · have c : ContinuousAt (fun x => fun a : A => Φ x a) x1 := by
        refine continuousAt_pi.2 fun a => ?_
        exact (continuousAt_pi.1 (hN x1 h1).1) a
      exact (c.eventually k.eventually).mono fun x h _ => h
    · exact Eventually.of_forall fun x h => absurd h k
  filter_upwards [up, oN.mem_nhds h1] with x hx xN A
  refine ⟨fun h => ?_, hx A⟩
  have sub : (Finset.univ.filter fun A : Set U => LinearIndependent ℝ (fun a : A => Φ x1 a)) ⊆ Finset.univ.filter fun A : Set U => LinearIndependent ℝ (fun a : A => Φ x a) := fun B hB => by
    rw [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, hx B hB.2⟩
  have e := Finset.eq_of_subset_of_card_le sub (h2 x xN)
  have : A ∈ Finset.univ.filter fun A : Set U => LinearIndependent ℝ (fun a : A => Φ x1 a) := by rw [e, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩
  exact (Finset.mem_filter.1 this).2

end PT4.Pb
