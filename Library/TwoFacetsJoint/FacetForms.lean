/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Defs
public import Library.TwoFacetsJoint.OnePoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Facet forms in a class of functions.
For a facet Z and a vertex d not in Z take the sum over all lists c of n + 1 vertices of Z of (a_c, x_d) a_c, with a_c = det(x_c0, .., x_cn, .). Each a_c is a multiple of the form of Z, so the sum is a multiple with a factor that is a sum of squares and not 0. Determinants are in F.

Notes on the statements. The facets are those of the face list: the faces that are not all and are maximal (`ext_ft`). No cited theorem.

=== STATEMENTS
* fam_of, ext_ft : Facet forms in a class of functions.
-/

/-! # Two facets joint: facet forms

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fdm

/-- the form of the facet Z, positive at x_d: a sum over all lists of n + 1 vertices of Z -/
noncomputable def nFm {n : ℕ} {V : Type} (x : V → EV (n + 2)) (Z : Set V) (d : V) : EV (n + 2) := ∑ᶠ c : Fin (n + 1) → Z, ((aF fun k => x (c k)) ⬝ᵥ x d) • (aF fun k => x (c k))

theorem nFm_val {n : ℕ} {V : Type} [Fintype V] {x : V → EV (n + 2)} (H : PU6.HPoly x) {Z : Set V} (hZ : Ext x Z) {d : V} (hd : d ∉ Z) (v : V) : 0 ≤ nFm x Z d ⬝ᵥ x v ∧ (nFm x Z d ⬝ᵥ x v = 0 ↔ v ∈ Z) := by
  obtain ⟨φ, p1, rfl⟩ := hZ.1
  have pd : 0 < φ (x d) := lt_of_le_of_ne (p1 d) fun k => hd k.symm
  obtain ⟨c, c0, hc⟩ := fc_sum (v := x) (f := dv φ) (Z := {u | φ (x u) = 0}) (fun b hb => by rw [dv_dot]; exact hb) (d := d) (by rw [dv_dot]; exact pd) fun z hz => by
    obtain ⟨c, hc⟩ := Ext.extreme H p1 hZ (vd z) fun u hu => hz u hu
    refine ⟨c, funext fun a => ?_⟩
    have := LinearMap.congr_fun hc (Pi.single a 1)
    rw [vd_apply, dotProduct_single, mul_one] at this
    exact this
  have val : nFm x {u | φ (x u) = 0} d ⬝ᵥ x v = c * φ (x v) := by
    unfold nFm; rw [hc, smul_dotProduct, dv_dot, smul_eq_mul]
  rw [val]
  exact ⟨mul_nonneg c0.le (p1 v), by rw [mul_eq_zero, or_iff_right c0.ne']; rfl⟩

section

variable {S : Type} {F : Set (S → ℝ)}

theorem CV.aF (hF : FunCls F) {n : ℕ} {v : S → Fin (n + 1) → EV (n + 2)} (h : ∀ k, CV F fun y => v y k) : CV F fun y => aF (v y) := fun i => by
  show (fun y => Matrix.det (fun i' j => (Fin.snoc (v y) (Pi.single i 1) : Fin (n + 2) → EV (n + 2)) i' j : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) ∈ F
  refine cls_det hF fun i' j => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i'
  · simp only [Fin.snoc_last]
    by_cases q : j = i
    · subst q; simpa using cls_one hF
    · simpa [Pi.single_apply, q] using cls_zero hF
  · simp only [Fin.snoc_castSucc]; exact h k j

theorem CV.nFm (hF : FunCls F) {n : ℕ} {V : Type} [Finite V] {x : S → V → EV (n + 2)} (h : ∀ v, CV F fun y => x y v) (Z : Set V) (d : V) : CV F fun y => nFm (x y) Z d := by
  have : Fintype (Fin (n + 1) → Z) := Fintype.ofFinite _
  have e : (fun y => Jl.nFm (x y) Z d) = fun y => ∑ c : Fin (n + 1) → Z, ((PT4.Fdm.aF fun k => x y (c k)) ⬝ᵥ x y d) • (PT4.Fdm.aF fun k => x y (c k)) := by
    funext y; unfold Jl.nFm; rw [finsum_eq_sum_of_fintype]
  rw [e]
  exact CV.sum hF fun c => CV.smul hF (CV.dot hF (CV.aF hF fun k => h _) (h d)) (CV.aF hF fun k => h _)

theorem fcs_iff {m : ℕ} {V : Type} {x : V → EV m} {Z : Set V} : Fc x Z ↔ ∃ φ : Dual ℝ (EV m), (∀ u, 0 ≤ φ (x u)) ∧ Z = {u | φ (x u) = 0} := by
  constructor
  · rintro ⟨q, h1, h2⟩
    refine ⟨vd q, fun u => ?_, ?_⟩
    · by_cases k : u ∈ Z; exacts [(h1 u k).ge, (h2 u k).le]
    · ext u; exact ⟨h1 u, fun k => by by_contra k'; exact (h2 u k').ne' k⟩
  · rintro ⟨φ, p1, rfl⟩
    exact ⟨dv φ, fun v hv => by rw [dv_dot]; exact hv, fun v hv => by rw [dv_dot]; exact lt_of_le_of_ne (p1 v) fun k => hv k.symm⟩

/-- facets by forms and facets of the face list -/
theorem ext_ft {m : ℕ} {V : Type} {L : Set (Set V)} {x : V → EV m} (h : ∀ Z, Fc x Z ↔ Z ∈ L) (Z : Set V) : Ext x Z ↔ Z ∈ L ∧ Z ≠ Set.univ ∧ ∀ Z' ∈ L, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(h Z).1 (fcs_iff.2 h1), h2, fun Z' hZ' n s => ?_⟩
    obtain ⟨ψ, p1, rfl⟩ := fcs_iff.1 ((h Z').2 hZ')
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 n
    exact Set.Subset.antisymm (fun v hv => h3 ψ p1 s ⟨u, hu⟩ v hv) s
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fcs_iff.1 ((h Z).2 h1), h2, fun ψ p1 p2 ⟨u, hu⟩ v hv => ?_⟩
    rw [← h3 _ ((h _).1 (fcs_iff.2 ⟨ψ, p1, rfl⟩)) (fun q => hu (Set.eq_univ_iff_forall.1 q u)) p2]; exact hv

instance {V : Type} [Finite V] (L : Set (Set V)) : Finite (Ft L) := Subtype.finite

/-- a family of vertex lists with one face list has facet forms in the class -/
theorem fam_of (hF : FunCls F) {n : ℕ} {V : Type} [Fintype V] {L : Set (Set V)} [Fintype (Ft L)] {x : S → V → EV (n + 2)} (xr : ∀ v, CV F fun y => x y v) (hp : ∀ y, PU6.HPoly (x y)) (hL : ∀ y Z, Fc (x y) Z ↔ Z ∈ L) :
    ∃ l : S → Ft L → EV (n + 2), Fam F x l fun f v => v ∈ f.1 := by
  have ex : ∀ f : Ft L, ∃ d, d ∉ f.1 := fun f => (Set.ne_univ_iff_exists_notMem _).1 f.2.2.1
  choose d hd using ex
  have E : ∀ y (f : Ft L), Ext (x y) f.1 := fun y f => (ext_ft (hL y) _).2 f.2
  have val := fun y (f : Ft L) v => nFm_val (hp y) (E y f) (hd f) v
  exact ⟨fun y f => nFm (x y) f.1 (d f), ⟨fun y => pol_of (hp y) _ (fun f => f.1) (fun f u => (val y f u).1) (fun f u => (val y f u).2) (E y) (fun f f' h => Subtype.ext h) fun T hT => ⟨⟨T, (ext_ft (hL y) _).1 hT⟩, rfl⟩,
    fun y f w => (val y f w).2, xr, fun f => CV.nFm hF xr _ _⟩⟩

end

end PT4.Jl
