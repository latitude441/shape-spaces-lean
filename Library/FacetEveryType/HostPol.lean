/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef
public import Library.Classes.Cone
public import Library.Polar.SpaceDc
public import Library.FacetK.Conf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

From a family of cones with one lattice to `Served`.
The hidden facets are the zero sets of extreme forms at one member other than Z0, Ze e. Extreme = maximal zero set, so the lattice carries the list to each member. Each form >= 0 is a sum of extreme ones (`cone_add`), so the list has the double description (Farkas), and a form with a zero in the core is a sum of HIDDEN forms, because Z0 and Ze do not meet the core.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Ext, cone_add : Finitely many cones of R^5 with one face lattice, with a star whose forms are facet forms with constant zero sets, and with a set of core names that meets none of these zero sets and whose forms fix the cone, make the list of stars served. To be served does not change under linear bijections and positive factors. Each non-negative form on a finite list that spans is a sum of extreme ones (`cone_add`).
* carry : The extreme zero sets are the same in two members of one lattice
* pol_of : THE DOUBLE DESCRIPTION: a list of forms that has each extreme zero set one time
-/

/-! # Facet every type: host pol

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Pb

open PT4.Fv PT4.Pa PT4.Cls PT4.Fk

/-- a property that is closed under sums and positive factors and holds for extreme forms holds for all forms >= 0 -/
theorem cone_add {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] (x : V → E) (hs : ∀ D : Dual ℝ E, (∀ v, D (x v) = 0) → D = 0)
    (P : Dual ℝ E → Prop) (h0 : P 0) (ha : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) (hm : ∀ (c : ℝ) φ, 0 < c → P φ → P (c • φ))
    (hx : ∀ φ : Dual ℝ E, φ ≠ 0 → (∀ v, 0 ≤ φ (x v)) → (∀ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) → ∃ c : ℝ, D = c • φ) → P φ) :
    ∀ φ : Dual ℝ E, (∀ v, 0 ≤ φ (x v)) → P φ := by
  classical
  have := Fintype.ofFinite V
  suffices H : ∀ n : ℕ, ∀ φ : Dual ℝ E, (∀ v, 0 ≤ φ (x v)) → (Finset.univ.filter fun v => φ (x v) ≠ 0).card = n → P φ from
    fun φ h => H _ φ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ h hc
  by_cases hz : φ = 0
  · subst hz; exact h0
  by_cases hr : ∀ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) → ∃ c : ℝ, D = c • φ
  · exact hx φ hz h hr
  push Not at hr
  obtain ⟨D, hD, hne⟩ := hr
  obtain ⟨v0, hv0⟩ : ∃ v, φ (x v) ≠ 0 := by
    by_contra k; push Not at k; exact hz (hs φ k)
  have less : ∀ ψ : Dual ℝ E, (∀ v, 0 ≤ ψ (x v)) → (∀ v, φ (x v) = 0 → ψ (x v) = 0) → (∃ v, φ (x v) ≠ 0 ∧ ψ (x v) = 0) → P ψ := by
    intro ψ p1 p2 ⟨v, p3, p4⟩
    refine ih _ ?_ ψ p1 rfl
    rw [← hc]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp [p3], by simp [p4]⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun k => hu (p2 u k)
  obtain ⟨D, hD, hD0, hp⟩ : ∃ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) ∧ D (x v0) = 0 ∧ ∃ v, 0 < D (x v) := by
    have e1 : ∀ v, φ (x v) = 0 → (D - (D (x v0) / φ (x v0)) • φ) (x v) = 0 := by
      intro v k; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD v k, k, mul_zero, sub_zero]
    have e2 : (D - (D (x v0) / φ (x v0)) • φ) (x v0) = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hv0, sub_self]
    obtain ⟨v, hv⟩ : ∃ v, (D - (D (x v0) / φ (x v0)) • φ) (x v) ≠ 0 := by
      by_contra k; push Not at k
      exact hne _ (sub_eq_zero.1 (hs _ k))
    rcases lt_or_gt_of_ne hv with k | k
    · refine ⟨-(D - (D (x v0) / φ (x v0)) • φ), fun u hu => ?_, ?_, v, ?_⟩
      · rw [LinearMap.neg_apply, e1 u hu, neg_zero]
      · rw [LinearMap.neg_apply, e2, neg_zero]
      · rw [LinearMap.neg_apply]; linarith
    · exact ⟨_, e1, e2, v, k⟩
  obtain ⟨t, t0, a1, v1, a2, a3⟩ := step x φ D h hD hp
  have A := less (φ - t • D) a1 (fun v k => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD v k, k, mul_zero, sub_zero]) ⟨v1, a2, a3⟩
  by_cases hn : ∃ v, 0 < (-D) (x v)
  · obtain ⟨s, s0, b1, v2, b2, b3⟩ := step x φ (-D) h (fun v k => by rw [LinearMap.neg_apply, hD v k, neg_zero]) hn
    have B := less (φ - s • (-D)) b1 (fun v k => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, hD v k, k, neg_zero, mul_zero, sub_zero]) ⟨v2, b2, b3⟩
    have e := hm (s + t)⁻¹ _ (by positivity) (ha _ _ (hm s _ s0 A) (hm t _ t0 B))
    have : φ = (s + t)⁻¹ • (s • (φ - t • D) + t • (φ - s • (-D))) := by
      have st : s + t ≠ 0 := by positivity
      ext v
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, smul_eq_mul]
      field_simp; ring
    rw [this]; exact e
  · push Not at hn
    have nn : ∀ v, 0 ≤ D (x v) := fun v => by have := hn v; rw [LinearMap.neg_apply] at this; linarith
    have B := less D nn hD ⟨v0, hv0, hD0⟩
    have e := ha _ _ A (hm t _ t0 B)
    rwa [sub_add_cancel] at e

/-- Z is the zero set of an extreme form: a maximal zero set -/
def Ext {U : Type} (x : U → E5) (Z : Set U) : Prop :=
  (∃ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (x u)) ∧ Z = {u | φ (x u) = 0}) ∧ Z ≠ Set.univ ∧ ∀ ψ : Dual ℝ E5, (∀ u, 0 ≤ ψ (x u)) → (∀ u ∈ Z, ψ (x u) = 0) → (∃ u, ψ (x u) ≠ 0) → ∀ u, ψ (x u) = 0 → u ∈ Z

section

variable {U : Type} [Finite U] {x : U → E5}

omit [Finite U] in
theorem spn_form (h : PU6.HPoly x) (D : Dual ℝ E5) (hD : ∀ u, D (x u) = 0) : D = 0 :=
  LinearMap.ext_on_range h.span fun u => by rw [hD, LinearMap.zero_apply]

omit [Finite U] in
theorem Ext.of_extreme (h : PU6.HPoly x) {φ : Dual ℝ E5} (h0 : φ ≠ 0) (h1 : ∀ u, 0 ≤ φ (x u)) (h2 : ∀ D : Dual ℝ E5, (∀ u, φ (x u) = 0 → D (x u) = 0) → ∃ c : ℝ, D = c • φ) : Ext x {u | φ (x u) = 0} := by
  refine ⟨⟨φ, h1, rfl⟩, fun e => h0 (spn_form h φ fun u => (Set.eq_univ_iff_forall.1 e u)), fun ψ p1 p2 ⟨v, p3⟩ u p4 => ?_⟩
  obtain ⟨c, rfl⟩ := h2 ψ p2
  have c0 : c ≠ 0 := fun k => p3 (by rw [k, zero_smul, LinearMap.zero_apply])
  exact (mul_eq_zero.1 (show c * φ (x u) = 0 from p4)).resolve_left c0

theorem Ext.extreme (h : PU6.HPoly x) {φ : Dual ℝ E5} (h1 : ∀ u, 0 ≤ φ (x u)) (E : Ext x {u | φ (x u) = 0}) (D : Dual ℝ E5) (hD : ∀ u, φ (x u) = 0 → D (x u) = 0) : ∃ c : ℝ, D = c • φ := by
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
  have key : ∀ D'' : Dual ℝ E5, (∀ v, φ (x v) = 0 → D'' (x v) = 0) → D'' (x v0) = 0 → (∃ v, 0 < D'' (x v)) → False := by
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
theorem Ext.carry {x' : U → E5} (l1 : ∀ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (x u)) → ∃ φ' : Dual ℝ E5, (∀ u, 0 ≤ φ' (x' u)) ∧ ∀ u, φ' (x' u) = 0 ↔ φ (x u) = 0)
    (l2 : ∀ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (x' u)) → ∃ φ' : Dual ℝ E5, (∀ u, 0 ≤ φ' (x u)) ∧ ∀ u, φ' (x u) = 0 ↔ φ (x' u) = 0) {Z : Set U} (E : Ext x Z) : Ext x' Z := by
  obtain ⟨⟨φ, h1, rfl⟩, ne, mx⟩ := E
  obtain ⟨φ', a1, a2⟩ := l1 φ h1
  refine ⟨⟨φ', a1, Set.ext fun u => (a2 u).symm⟩, ne, fun ψ p1 p2 ⟨v, p3⟩ u p4 => ?_⟩
  obtain ⟨ψ', b1, b2⟩ := l2 ψ p1
  exact mx ψ' b1 (fun u hu => (b2 u).2 (p2 u hu)) ⟨v, fun k => p3 ((b2 v).1 k)⟩ u ((b2 u).2 p4)

end

/-- THE DOUBLE DESCRIPTION: a list of forms that has each extreme zero set one time -/
theorem pol_of {U φ : Type} [Fintype U] [Fintype φ] {x : U → E5} (h : PU6.HPoly x) (g : φ → E5) (Z : φ → Set U) (gn : ∀ f u, 0 ≤ g f ⬝ᵥ x u) (gz : ∀ f u, g f ⬝ᵥ x u = 0 ↔ u ∈ Z f)
    (E : ∀ f, Ext x (Z f)) (inj : Function.Injective Z) (all : ∀ T, Ext x T → ∃ f, Z f = T) : Pol x g := by
  have es : ∀ f, Z f = {u | vd (g f) (x u) = 0} := fun f => by ext u; exact (gz f u).symm
  have kf : ∀ f (D : Dual ℝ E5), (∀ u, g f ⬝ᵥ x u = 0 → D (x u) = 0) → ∃ c : ℝ, D = c • vd (g f) := fun f D hD => Ext.extreme h (gn f) (es f ▸ E f) D hD
  have nz : ∀ f, ∃ u, 0 < g f ⬝ᵥ x u := fun f => by
    by_contra k; push Not at k
    exact (E f).2.1 (Set.eq_univ_iff_forall.2 fun u => (gz f u).1 (le_antisymm (k u) (gn f u)))
  -- each form >= 0 has its values from the list
  have dec : ∀ (P : Dual ℝ E5 → Prop), P 0 → (∀ φ ψ, P φ → P ψ → P (φ + ψ)) → (∀ (c : ℝ) φ, 0 < c → P φ → P (c • φ)) → (∀ f, P (vd (g f))) → ∀ ψ : Dual ℝ E5, (∀ u, 0 ≤ ψ (x u)) → P ψ := by
    intro P h0 ha hm hf
    refine cone_add x (spn_form h) P h0 ha hm fun ψ p0 p1 p2 => ?_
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
    have dz : ∀ ψ : Dual ℝ E5, (∀ v, 0 ≤ ψ (x v)) → ψ (x u) = 0 → ψ y = 0 := fun ψ p1 p2 => by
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

end PT4.Pb
