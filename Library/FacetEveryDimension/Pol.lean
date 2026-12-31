/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Defs
public import Library.FacetEveryType.HostPol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

As in the headers; no step uses the dimension.

Notes on the statements. No cited theorem.

=== STATEMENTS
* pol_of : Tools for cones in R^m, each m: a list in which each extreme zero set occurs once is a double description (`pol_of`); cones with one face lattice and a lock give a served list; served lists go to served lists under linear bijections and positive factors; an extreme form is a determinant with some of its zeros; one face lattice from local signs and after one more vector.
* carry : The extreme zero sets are the same in two members of one lattice
-/

/-! # Facet every dimension: pol

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Dm

open PT4.Cls

/-- the vector of a form, and the form of a vector -/
def dv {μ : ℕ} (φ : Dual ℝ (EV μ)) : EV μ := fun a => φ (Pi.single a 1)

theorem dv_dot {μ : ℕ} (φ : Dual ℝ (EV μ)) (x : EV μ) : dv φ ⬝ᵥ x = φ x := by
  conv_rhs => rw [show x = ∑ i, x i • (Pi.single i (1 : ℝ) : EV μ) by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, dv, mul_comm]

def vd {μ : ℕ} (z : EV μ) : Dual ℝ (EV μ) := dotProductBilin ℝ ℝ z

theorem vd_apply {μ : ℕ} (z x : EV μ) : vd z x = z ⬝ᵥ x := rfl

variable {μ : ℕ}

/-- Z is the zero set of an extreme form: a maximal zero set -/
def Ext {U : Type} (x : U → (EV μ)) (Z : Set U) : Prop :=
  (∃ φ : Dual ℝ (EV μ), (∀ u, 0 ≤ φ (x u)) ∧ Z = {u | φ (x u) = 0}) ∧ Z ≠ Set.univ ∧ ∀ ψ : Dual ℝ (EV μ), (∀ u, 0 ≤ ψ (x u)) → (∀ u ∈ Z, ψ (x u) = 0) → (∃ u, ψ (x u) ≠ 0) → ∀ u, ψ (x u) = 0 → u ∈ Z

section

variable {U : Type} [Finite U] {x : U → (EV μ)}

omit [Finite U] in
theorem spn_form (h : PU6.HPoly x) (D : Dual ℝ (EV μ)) (hD : ∀ u, D (x u) = 0) : D = 0 :=
  LinearMap.ext_on_range h.span fun u => by rw [hD, LinearMap.zero_apply]

omit [Finite U] in
theorem Ext.of_extreme (h : PU6.HPoly x) {φ : Dual ℝ (EV μ)} (h0 : φ ≠ 0) (h1 : ∀ u, 0 ≤ φ (x u)) (h2 : ∀ D : Dual ℝ (EV μ), (∀ u, φ (x u) = 0 → D (x u) = 0) → ∃ c : ℝ, D = c • φ) : Ext x {u | φ (x u) = 0} := by
  refine ⟨⟨φ, h1, rfl⟩, fun e => h0 (spn_form h φ fun u => (Set.eq_univ_iff_forall.1 e u)), fun ψ p1 p2 ⟨v, p3⟩ u p4 => ?_⟩
  obtain ⟨c, rfl⟩ := h2 ψ p2
  have c0 : c ≠ 0 := fun k => p3 (by rw [k, zero_smul, LinearMap.zero_apply])
  exact (mul_eq_zero.1 (show c * φ (x u) = 0 from p4)).resolve_left c0

theorem Ext.extreme (h : PU6.HPoly x) {φ : Dual ℝ (EV μ)} (h1 : ∀ u, 0 ≤ φ (x u)) (E : Ext x {u | φ (x u) = 0}) (D : Dual ℝ (EV μ)) (hD : ∀ u, φ (x u) = 0 → D (x u) = 0) : ∃ c : ℝ, D = c • φ := by
  obtain ⟨-, ne, mx⟩ := E
  by_contra hne; push Not at hne
  obtain ⟨v0, hv0⟩ : ∃ v, φ (x v) ≠ 0 := by
    by_contra k; push Not at k; exact ne (Set.eq_univ_iff_forall.2 k)
  -- a direction that is 0 at v0 and has a positive value
  let D' := D - (D (x v0) / φ (x v0)) • φ
  have e1 : ∀ v, φ (x v) = 0 → D' (x v) = 0 := by
    intro v k; simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD v k, k, mul_zero, sub_zero]
  have e2 : D' (x v0) = 0 := by
    simp only [D', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hv0, sub_self]
  obtain ⟨v, hv⟩ : ∃ v, D' (x v) ≠ 0 := by
    by_contra k; push Not at k
    exact hne _ (sub_eq_zero.1 (spn_form h _ k))
  have key : ∀ D'' : Dual ℝ (EV μ), (∀ v, φ (x v) = 0 → D'' (x v) = 0) → D'' (x v0) = 0 → (∃ v, 0 < D'' (x v)) → False := by
    intro D'' f1 f2 f3
    obtain ⟨t, t0, a1, v1, a2, a3⟩ := step x φ D'' h1 f1 f3
    exact a2 (mx _ a1 (fun u hu => by
      have hu : φ (x u) = 0 := hu
      rw [LinearMap.sub_apply, LinearMap.smul_apply, f1 u hu, hu, smul_zero, sub_zero]) ⟨v0, by rw [LinearMap.sub_apply, LinearMap.smul_apply, f2, smul_zero, sub_zero]; exact hv0⟩ v1 a3)
  rcases lt_or_gt_of_ne hv with k | k
  · exact key (-D') (fun v q => by rw [LinearMap.neg_apply, e1 v q, neg_zero]) (by rw [LinearMap.neg_apply, e2, neg_zero]) ⟨v, by rw [LinearMap.neg_apply]; linarith⟩
  · exact key D' e1 e2 ⟨v, k⟩

omit [Finite U] in
/-- the extreme zero sets are the same in two members of one lattice -/
theorem Ext.carry {x' : U → (EV μ)} (l1 : ∀ φ : Dual ℝ (EV μ), (∀ u, 0 ≤ φ (x u)) → ∃ φ' : Dual ℝ (EV μ), (∀ u, 0 ≤ φ' (x' u)) ∧ ∀ u, φ' (x' u) = 0 ↔ φ (x u) = 0)
    (l2 : ∀ φ : Dual ℝ (EV μ), (∀ u, 0 ≤ φ (x' u)) → ∃ φ' : Dual ℝ (EV μ), (∀ u, 0 ≤ φ' (x u)) ∧ ∀ u, φ' (x u) = 0 ↔ φ (x' u) = 0) {Z : Set U} (E : Ext x Z) : Ext x' Z := by
  obtain ⟨⟨φ, h1, rfl⟩, ne, mx⟩ := E
  obtain ⟨φ', a1, a2⟩ := l1 φ h1
  refine ⟨⟨φ', a1, Set.ext fun u => (a2 u).symm⟩, ne, fun ψ p1 p2 ⟨v, p3⟩ u p4 => ?_⟩
  obtain ⟨ψ', b1, b2⟩ := l2 ψ p1
  exact mx ψ' b1 (fun u hu => (b2 u).2 (p2 u hu)) ⟨v, fun k => p3 ((b2 v).1 k)⟩ u ((b2 u).2 p4)

end

/-- THE DOUBLE DESCRIPTION: a list of forms that has each extreme zero set one time -/
theorem pol_of {U φ : Type} [Fintype U] [Fintype φ] {x : U → (EV μ)} (h : PU6.HPoly x) (g : φ → (EV μ)) (Z : φ → Set U) (gn : ∀ f u, 0 ≤ g f ⬝ᵥ x u) (gz : ∀ f u, g f ⬝ᵥ x u = 0 ↔ u ∈ Z f)
    (E : ∀ f, Ext x (Z f)) (inj : Function.Injective Z) (all : ∀ T, Ext x T → ∃ f, Z f = T) : Pol x g := by
  have es : ∀ f, Z f = {u | vd (g f) (x u) = 0} := fun f => by ext u; exact (gz f u).symm
  have kf : ∀ f (D : Dual ℝ (EV μ)), (∀ u, g f ⬝ᵥ x u = 0 → D (x u) = 0) → ∃ c : ℝ, D = c • vd (g f) := fun f D hD => Ext.extreme h (gn f) (es f ▸ E f) D hD
  have nz : ∀ f, ∃ u, 0 < g f ⬝ᵥ x u := fun f => by
    by_contra k; push Not at k
    exact (E f).2.1 (Set.eq_univ_iff_forall.2 fun u => (gz f u).1 (le_antisymm (k u) (gn f u)))
  -- each form >= 0 has its values from the list
  have dec : ∀ (P : Dual ℝ (EV μ) → Prop), P 0 → (∀ φ ψ, P φ → P ψ → P (φ + ψ)) → (∀ (c : ℝ) φ, 0 < c → P φ → P (c • φ)) → (∀ f, P (vd (g f))) → ∀ ψ : Dual ℝ (EV μ), (∀ u, 0 ≤ ψ (x u)) → P ψ := by
    intro P h0 ha hm hf
    refine PT4.Pb.cone_add x (spn_form h) P h0 ha hm fun ψ p0 p1 p2 => ?_
    obtain ⟨f, hf'⟩ := all _ (Ext.of_extreme h p0 p1 p2)
    obtain ⟨c, hc⟩ := kf f ψ fun u hu => (Set.ext_iff.1 hf' u).1 ((gz f u).1 hu)
    obtain ⟨u, hu⟩ := nz f
    have c0 : c ≠ 0 := fun k => p0 (by rw [hc, k, zero_smul])
    have : 0 ≤ c * (g f ⬝ᵥ x u) := by have := p1 u; rw [hc] at this; exact this
    rw [hc]; exact hm c _ (lt_of_le_of_ne (nonneg_of_mul_nonneg_left this hu) c0.symm) (hf f)
  obtain ⟨l, hl⟩ := h.pos
  refine
    { nn := gn
      pos := ⟨dv l, fun u => by rw [dv_dot]; exact hl u⟩
      nz := nz
      kv := fun u y hy => ?_
      kf := fun f y hy => ?_
      iv := fun u u' c hc => ?_
      jf := fun f f' c hc => ?_
      comp := fun y hy => PT4.Du.farkas x (dv l) (fun u => by rw [dv_dot]; exact hl u) y fun z hz => ?_ }
  · -- a vector that is 0 at all facets through x u
    obtain ⟨H, H0, H1⟩ := h.vert u
    have H2 : ∀ v, 0 ≤ H (x v) := fun v => by
      by_cases k : v = u
      · rw [k, H0]
      · exact (H1 v k).le
    have dz : ∀ ψ : Dual ℝ (EV μ), (∀ v, 0 ≤ ψ (x v)) → ψ (x u) = 0 → ψ y = 0 := fun ψ p1 p2 => by
      refine (dec (fun ψ => 0 ≤ ψ (x u) ∧ (ψ (x u) = 0 → ψ y = 0)) ⟨le_rfl, fun _ => rfl⟩ (fun a b ha hb => ⟨add_nonneg ha.1 hb.1, fun k => ?_⟩) (fun c a c0 ha => ⟨mul_nonneg c0.le ha.1, fun k => ?_⟩) (fun f => ⟨gn f u, hy f⟩) ψ p1).2 p2
      · obtain ⟨k1, k2⟩ := (add_eq_zero_iff_of_nonneg ha.1 hb.1).1 k
        rw [LinearMap.add_apply, ha.2 k1, hb.2 k2, add_zero]
      · rw [LinearMap.smul_apply, ha.2 ((mul_eq_zero.1 k).resolve_left c0.ne'), smul_zero]
    by_contra hc; push Not at hc
    -- a form that is 0 at x u and not at y
    have : y ∉ Submodule.span ℝ {x u} := fun k => by
      obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 k; exact hc c e.symm
    obtain ⟨D, D1, D2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem this inferInstance
    have D0 : D (x u) = 0 := by
      have : D (x u) ∈ (Submodule.span ℝ {x u}).map D := ⟨_, Submodule.mem_span_singleton_self _, rfl⟩
      rw [D2] at this; exact this
    -- M H + D is >= 0 for a large M
    classical
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v, |D (x v)| ≤ M * H (x v) ∨ v = u := by
      refine ⟨∑ v, |D (x v)| / H (x v), fun v => ?_⟩
      by_cases k : v = u
      · exact Or.inr k
      · left
        have h1 : |D (x v)| / H (x v) ≤ ∑ v, |D (x v)| / H (x v) := Finset.single_le_sum (f := fun v => |D (x v)| / H (x v)) (fun v _ => div_nonneg (abs_nonneg _) (H2 v)) (Finset.mem_univ v)
        rwa [div_le_iff₀ (H1 v k)] at h1
    have q := dz (M • H + D) (fun v => by
      show 0 ≤ M * H (x v) + D (x v)
      rcases hM v with k | k
      · linarith [neg_abs_le (D (x v))]
      · rw [k, H0, D0]; simp) (by show M * H (x u) + D (x u) = 0; rw [H0, D0]; ring)
    have q' := dz H H2 H0
    have : M * H y + D y = 0 := q
    rw [q', mul_zero, zero_add] at this
    exact D1 this
  · obtain ⟨c, hc⟩ := kf f (vd y) fun u hu => hy u hu
    refine ⟨c, ?_⟩
    ext a
    have := LinearMap.congr_fun hc (Pi.single a 1)
    simpa [vd_apply, dotProduct_single] using this
  · by_contra k
    obtain ⟨H, H0, H1⟩ := h.vert u
    have := H1 u' k
    rw [hc, map_smul, H0, smul_zero] at this
    exact lt_irrefl _ this
  · obtain ⟨u, hu⟩ := nz f'
    have c0 : c ≠ 0 := by
      rintro rfl; rw [hc, zero_smul, zero_dotProduct] at hu; exact lt_irrefl _ hu
    refine inj (Set.ext fun u => ?_)
    rw [← gz, ← gz, hc, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right c0]
  · have := dec (fun ψ => 0 ≤ ψ y) le_rfl (fun a b ha hb => add_nonneg ha hb) (fun c a c0 ha => mul_nonneg c0.le ha) (fun f => hy f) (vd z) hz
    exact this

/-! ## Determinants -/
theorem cons_row {n : ℕ} (a : Fin n → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) : (Fin.cons v a : Fin (n + 1) → Fin (n + 1) → ℝ) = Matrix.updateRow (Fin.cons 0 a : Fin (n + 1) → Fin (n + 1) → ℝ) 0 v := by
  funext i; refine Fin.cases ?_ (fun k => ?_) i
  · exact (Matrix.updateRow_self (M := Matrix.of (Fin.cons 0 a : Fin (n + 1) → Fin (n + 1) → ℝ))).symm
  · exact (Matrix.updateRow_ne (M := Matrix.of (Fin.cons 0 a : Fin (n + 1) → Fin (n + 1) → ℝ)) (Fin.succ_ne_zero k)).symm

/-- v ↦ det (v, a 0, .., a (n-1)) -/
noncomputable def DD {n : ℕ} (a : Fin n → Fin (n + 1) → ℝ) : Dual ℝ (Fin (n + 1) → ℝ) where
  toFun v := Matrix.det (Fin.cons v a : Fin (n + 1) → Fin (n + 1) → ℝ)
  map_add' v w := by rw [cons_row, cons_row a v, cons_row a w]; exact Matrix.det_updateRow_add _ _ _ _
  map_smul' c v := by rw [cons_row, cons_row a v]; exact Matrix.det_updateRow_smul _ _ _ _

end PT4.Dm
