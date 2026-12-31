/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Pol
public import Library.FacetEveryDimension.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`served_ofS`: from a set K of members with one lattice, of any size, to the clauses of `FServedR`, with a property `ov` of the member that the lock finds.
The number of members is not used.

Notes on the statements. K is any type with one element s0. No cited theorem.

=== STATEMENTS
* served_ofS : From a set K of members, of any size, with one lattice and a lock that finds a property of the member, to the clauses of a served family (`served_ofS`).
-/

/-! # Facet family dim: serve

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fdm

open PT4.Dm PT4.Cls

variable {μ : ℕ}

/-- FROM A FAMILY WITH ONE LATTICE TO HOSTS -/
theorem served_ofS {K : Type} (s0 : K) {ov : K → Subfield ℝ → Prop} {I U : Type} [Fintype I] [Fintype U] {h : K → (EV μ)} {p : K → I → (EV μ)} (x : K → U → (EV μ)) (core : Set U) (Z0 : Set U) (Ze : I → Set U)
    (hx : ∀ j, PU6.HPoly (x j))
    (lat : ∀ s s', ∀ φ : Dual ℝ (EV μ), (∀ u, 0 ≤ φ (x s u)) → ∃ φ' : Dual ℝ (EV μ), (∀ u, 0 ≤ φ' (x s' u)) ∧ ∀ u, φ' (x s' u) = 0 ↔ φ (x s u) = 0)
    (hh : ∀ j u, 0 ≤ (-h j) ⬝ᵥ x j u ∧ ((-h j) ⬝ᵥ x j u = 0 ↔ u ∈ Z0)) (h0 : ∀ j, Ext (x j) Z0)
    (pp : ∀ j e u, 0 ≤ p j e ⬝ᵥ x j u ∧ (p j e ⬝ᵥ x j u = 0 ↔ u ∈ Ze e)) (h1 : ∀ j e, Ext (x j) (Ze e))
    (inj : Function.Injective Ze) (ne : ∀ e, Z0 ≠ Ze e) (c0 : ∀ u ∈ Z0, u ∉ core) (c1 : ∀ e, ∀ u ∈ Ze e, u ∉ core)
    (one : ∀ u u', u ∈ Z0 → (∀ e, u ∈ Ze e → u' ∈ Ze e) → u' = u)
    (gen : ∀ j y, h j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p j e ⬝ᵥ y) → ∃ c : U → ℝ, (∀ u, 0 ≤ c u) ∧ (∀ u, u ∉ Z0 → c u = 0) ∧ y = ∑ u, c u • x j u)
    (lock : ∀ (s : K) (y : U → (EV μ)), (∀ φ : Dual ℝ (EV μ), (∀ u, 0 ≤ φ (x s u)) → (∃ u ∈ core, φ (x s u) = 0) → ∃ φ' : Dual ℝ (EV μ), ∀ u, 0 ≤ φ' (y u) ∧ (φ' (y u) = 0 ↔ φ (x s u) = 0)) →
      ∃ (j : K) (Ψ : (EV μ) ≃ₗ[ℝ] (EV μ)) (c : U → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L) :
    ∃ (S : Type) (_ : Fintype S) (f : K → S → EV μ) (Z : Option I ⊕ S → U → Prop), (∀ y, PT4.Dm.Pol (x y) (PT4.Dm.fct (h y) (p y) (f y))) ∧ (∀ y g u, PT4.Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
      (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧ (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
      ∀ (w : U → EV μ) (t : S → EV μ), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
        ∃ (y : K) (Ψ : EV μ ≃ₗ[ℝ] EV μ) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ov y L := by
  classical
  let S := {Z : Set U // Ext (x s0) Z ∧ Z ≠ Z0 ∧ ∀ e, Z ≠ Ze e}
  let _ : Fintype S := Fintype.ofFinite _
  have carry : ∀ j Z, Ext (x s0) Z ↔ Ext (x j) Z := fun j Z => ⟨Ext.carry (lat s0 j) (lat j s0), Ext.carry (lat j s0) (lat s0 j)⟩
  have ex : ∀ (j : K) (σ : S), ∃ z : (EV μ), ∀ u, 0 ≤ z ⬝ᵥ x j u ∧ (z ⬝ᵥ x j u = 0 ↔ u ∈ σ.1) := fun j σ => by
    obtain ⟨φ, h1, h2⟩ := ((carry j _).1 σ.2.1).1
    exact ⟨dv φ, fun u => by rw [dv_dot, h2]; exact ⟨h1 u, Iff.rfl⟩⟩
  choose sf hsf using ex
  let Z : Option I ⊕ S → Set U := fun
    | .inl none => Z0
    | .inl (some e) => Ze e
    | .inr σ => σ.1
  have val : ∀ j f u, 0 ≤ fct (h j) (p j) (sf j) f ⬝ᵥ x j u ∧ (fct (h j) (p j) (sf j) f ⬝ᵥ x j u = 0 ↔ u ∈ Z f) := by
    rintro j ((_ | e) | σ) u
    exacts [hh j u, pp j e u, hsf j σ u]
  have hid : ∀ T, Ext (x s0) T → (∃ u ∈ core, u ∈ T) → ∃ σ : S, σ.1 = T := fun T hT ⟨u, u1, u2⟩ => ⟨⟨T, hT, fun q => c0 u (q ▸ u2) u1, fun e q => c1 e u (q ▸ u2) u1⟩, rfl⟩
  refine ⟨S, inferInstance, sf, fun f u => u ∈ Z f, fun j => ?_, fun j f u => (val j f u).2, fun j y h2 h3 σ => ?_, fun u u' h2 h3 => one u u' h2 h3, fun y t ht => ?_⟩
  · refine pol_of (hx j) _ Z (fun f u => (val j f u).1) (fun f u => (val j f u).2) ?_ ?_ fun T hT => ?_
    · rintro ((_ | e) | σ)
      exacts [h0 j, h1 j e, (carry j _).1 σ.2.1]
    · rintro ((_ | e) | σ) ((_ | e') | σ') q
      · rfl
      · exact absurd q (ne e')
      · exact absurd q.symm σ'.2.2.1
      · exact absurd q.symm (ne e)
      · rw [inj q]
      · exact absurd q.symm (σ'.2.2.2 e)
      · exact absurd q σ.2.2.1
      · exact absurd q (σ.2.2.2 e')
      · rw [Subtype.ext q]
    · by_cases a : T = Z0
      · exact ⟨.inl none, a.symm⟩
      by_cases b : ∃ e, T = Ze e
      · obtain ⟨e, he⟩ := b; exact ⟨.inl (some e), he.symm⟩
      · push Not at b; exact ⟨.inr ⟨T, (carry j _).2 hT, a, b⟩, rfl⟩
  · obtain ⟨c, c1, -, rfl⟩ := gen j y h2 h3
    rw [dotProduct_sum]
    exact Finset.sum_nonneg fun u _ => by rw [dotProduct_smul]; exact mul_nonneg (c1 u) (hsf j σ u).1
  · refine lock s0 y fun φ hφ hc => ?_
    refine (PT4.Pb.cone_add (x s0) (spn_form (hx s0)) (fun φ => (∀ u, 0 ≤ φ (x s0 u)) ∧ ((∃ u ∈ core, φ (x s0 u) = 0) → ∃ φ' : Dual ℝ (EV μ), ∀ u, 0 ≤ φ' (y u) ∧ (φ' (y u) = 0 ↔ φ (x s0 u) = 0)))
      ⟨fun _ => le_rfl, fun _ => ⟨0, fun _ => ⟨le_rfl, Iff.rfl⟩⟩⟩ (fun a b ha hb => ⟨fun u => add_nonneg (ha.1 u) (hb.1 u), fun ⟨u, u1, u2⟩ => ?_⟩) (fun c a c0 ha => ⟨fun u => mul_nonneg c0.le (ha.1 u), fun ⟨u, u1, u2⟩ => ?_⟩)
      (fun ψ p0 p1 p2 => ⟨p1, fun ⟨u, u1, u2⟩ => ?_⟩) φ hφ).2 hc
    · obtain ⟨k1, k2⟩ := (add_eq_zero_iff_of_nonneg (ha.1 u) (hb.1 u)).1 u2
      obtain ⟨a', a1⟩ := ha.2 ⟨u, u1, k1⟩
      obtain ⟨b', b1⟩ := hb.2 ⟨u, u1, k2⟩
      refine ⟨a' + b', fun v => ⟨add_nonneg (a1 v).1 (b1 v).1, ?_⟩⟩
      rw [LinearMap.add_apply, LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v).1 (b1 v).1, add_eq_zero_iff_of_nonneg (ha.1 v) (hb.1 v), (a1 v).2, (b1 v).2]
    · obtain ⟨a', a1⟩ := ha.2 ⟨u, u1, (mul_eq_zero.1 u2).resolve_left c0.ne'⟩
      refine ⟨a', fun v => ⟨(a1 v).1, (a1 v).2.trans ?_⟩⟩
      rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right c0.ne']
    · obtain ⟨σ, hσ⟩ := hid _ (Ext.of_extreme (hx s0) p0 p1 p2) ⟨u, u1, u2⟩
      exact ⟨vd (t σ), fun v => ⟨(ht σ v).1, (ht σ v).2.trans (Set.ext_iff.1 hσ v)⟩⟩

end PT4.Fdm
