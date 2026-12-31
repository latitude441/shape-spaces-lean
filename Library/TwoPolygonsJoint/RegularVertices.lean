/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Layerparts
public import Library.FacetEveryDimension.Pol
public import Library.FacetFamilyDim.Forms
public import Library.TwoPolygonsJoint.Table
public import Library.FacetLists.Two

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Regular facet forms, and regular vertices for a compact S.
The form of the facet Z is the sum over all c in Z^4 of (a_c, x_d) a_c, where a_c(z) = det(x_c1, .., x_c4, z) and d is a vertex not in Z: all a_c are multiples of the facet form, not all zero. This form N(x) is a polynomial in the vertices. If the vertices change to x', the form N(x') is 0 on x'(Z), because x'(Z) has rank at most 4: four vertices, or the marked polygon (rank 3, not changed) and one vertex. On the other vertices N(x') stays positive for x' near x, by compactness, and the vertices still have rank 5. So the table lemma (R1) gives a polytope with the same table. Last, take polynomials over Q near the continuous coordinates (Stone-Weierstrass).

Notes on the statements. No cited theorem (Stone-Weierstrass is in Mathlib).

=== STATEMENTS
* poly_near : Regular facet forms, and regular vertices for a compact S.
* nF_val : The form has the table of the facet
* nF_low : a list Z of rank at most 4: the form is 0 on it
-/

/-! # Two polygons joint: regular vertices

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Fdm

open PT4Fin (Eh)

/-! ## 1. The form of a facet, from its vertices -/
/-- the form of the facet Z, from the vertices; d is a vertex not in Z -/
noncomputable def nF {V : Type} (x : V → EV 5) (Z : Set V) (d : V) : EV 5 := ∑ᶠ c : Fin 4 → Z, ((aF fun k => x (c k)) ⬝ᵥ x d) • (aF fun k => x (c k))

theorem nF_dot {V : Type} [Finite V] (x : V → EV 5) (Z : Set V) (d : V) (z : EV 5) [Fintype (Fin 4 → Z)] : nF x Z d ⬝ᵥ z = ∑ c : Fin 4 → Z, ((aF fun k => x (c k)) ⬝ᵥ x d) * ((aF fun k => x (c k)) ⬝ᵥ z) := by
  unfold nF
  rw [finsum_eq_sum_of_fintype, sum_dotProduct]; exact Finset.sum_congr rfl fun c _ => by rw [smul_dotProduct, smul_eq_mul]

/-- faces in the vectors x -/
theorem face_x {V : Type} {w : V → Fin 4 → ℝ} {T : Eh 4 ≃ₗ[ℝ] EV 5} {c : V → ℝ} {x : V → EV 5} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) (A : Set V) :
    PU6.IsFace w A ↔ ∃ φ : Dual ℝ (EV 5), (∀ v ∈ A, φ (x v) = 0) ∧ ∀ v, v ∉ A → 0 < φ (x v) := by
  rw [PT4.GConv.isFace_vf]
  constructor
  · rintro ⟨f, f1, f2⟩
    have val : ∀ v, f (T.symm (x v)) = (c v)⁻¹ * f (PT4Fin.hom w v) := fun v => by
      have : x v = (c v)⁻¹ • T (PT4Fin.hom w v) := by rw [(h v).2, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]
      rw [this, map_smul, T.symm_apply_apply, map_smul, smul_eq_mul]
    exact ⟨f.comp T.symm.toLinearMap, fun v hv => (val v).trans (by rw [f1 v hv, mul_zero]), fun v hv => (mul_pos (inv_pos.2 (h v).1) (f2 v hv)).trans_eq (val v).symm⟩
  · rintro ⟨φ, p1, p2⟩
    have val : ∀ v, φ (T (PT4Fin.hom w v)) = c v * φ (x v) := fun v => by rw [(h v).2, map_smul, smul_eq_mul]
    exact ⟨φ.comp T.toLinearMap, fun v hv => (val v).trans (by rw [p1 v hv, mul_zero]), fun v hv => (mul_pos (h v).1 (p2 v hv)).trans_eq (val v).symm⟩

theorem hpoly_x {V : Type} [Fintype V] {w : V → Fin 4 → ℝ} (hw : PU6.IsPolytope w) {T : Eh 4 ≃ₗ[ℝ] EV 5} {c : V → ℝ} {x : V → EV 5} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) : PU6.HPoly x := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · have s := PT4Fin.span_of_affine w hw.1
    rw [eq_top_iff]
    rintro z -
    have hz : T.symm z ∈ Submodule.span ℝ (Set.range (PT4Fin.hom w)) := by rw [s]; trivial
    have : T (T.symm z) ∈ (Submodule.span ℝ (Set.range (PT4Fin.hom w))).map T.toLinearMap := ⟨_, hz, rfl⟩
    rw [T.apply_symm_apply, Submodule.map_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    show T (PT4Fin.hom w v) ∈ _
    rw [(h v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · obtain ⟨φ, -, p⟩ := (face_x h ∅).1 ((PT4.GConv.isFace_vf _ _).2 ⟨LinearMap.fst ℝ ℝ (Fin 4 → ℝ), by simp, fun v _ => by show (0 : ℝ) < 1; exact one_pos⟩)
    exact ⟨φ, fun v => p v (by simp)⟩
  · obtain ⟨φ, p1, p2⟩ := (face_x h {v}).1 (PT4Fin.face_vertex w hw.2 v)
    exact ⟨φ, p1 v rfl, fun j hj => p2 j hj⟩

theorem ext_x {V : Type} [Fintype V] {w : V → Fin 4 → ℝ} {T : Eh 4 ≃ₗ[ℝ] EV 5} {c : V → ℝ} {x : V → EV 5} (h : ∀ v, 0 < c v ∧ T (PT4Fin.hom w v) = c v • x v) (A : Set V) : PT4Fin.IsFacet w A ↔ Ext x A := by
  have fz : ∀ B, PU6.IsFace w B ↔ ∃ φ : Dual ℝ (EV 5), (∀ u, 0 ≤ φ (x u)) ∧ B = {u | φ (x u) = 0} := fun B => by
    rw [face_x h]
    constructor
    · rintro ⟨φ, p1, p2⟩
      refine ⟨φ, fun u => ?_, ?_⟩
      · by_cases q : u ∈ B; exacts [(p1 u q).ge, (p2 u q).le]
      · ext u; exact ⟨p1 u, fun k => by by_contra q; exact (p2 u q).ne' k⟩
    · rintro ⟨φ, p1, rfl⟩
      exact ⟨φ, fun v hv => hv, fun v hv => lt_of_le_of_ne (p1 v) fun k => hv k.symm⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(fz A).1 h1, h2, fun ψ p1 p2 ⟨v, hv⟩ u hu => ?_⟩
    rcases h3 _ ((fz _).2 ⟨ψ, p1, rfl⟩) p2 with k | k
    · rw [← k]; exact hu
    · exact absurd (Set.eq_univ_iff_forall.1 k v) hv
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(fz A).2 h1, h2, fun B hB s => ?_⟩
    obtain ⟨ψ, p1, rfl⟩ := (fz B).1 hB
    by_cases q : ∃ v, ψ (x v) ≠ 0
    · left; exact Set.Subset.antisymm (fun u hu => h3 ψ p1 s q u hu) s
    · right; push Not at q; exact Set.eq_univ_of_forall q

/-- the form has the table of the facet -/
theorem nF_val {V : Type} [Fintype V] {x : V → EV 5} (H : PU6.HPoly x) {Z : Set V} (hZ : Ext x Z) {d : V} (hd : d ∉ Z) (v : V) : 0 ≤ nF x Z d ⬝ᵥ x v ∧ (nF x Z d ⬝ᵥ x v = 0 ↔ v ∈ Z) := by
  obtain ⟨φ, p1, rfl⟩ := hZ.1
  have pd : 0 < φ (x d) := lt_of_le_of_ne (p1 d) fun k => hd k.symm
  obtain ⟨c, c0, hc⟩ := fc_sum (v := x) (f := dv φ) (Z := {u | φ (x u) = 0}) (fun b hb => by rw [dv_dot]; exact hb) (d := d) (by rw [dv_dot]; exact pd) fun z hz => by
    obtain ⟨c, hc⟩ := Ext.extreme H p1 hZ (vd z) fun u hu => hz u hu
    refine ⟨c, funext fun a => ?_⟩
    have := LinearMap.congr_fun hc (Pi.single a 1)
    rw [vd_apply, dotProduct_single, mul_one] at this
    exact this
  have val : nF x {u | φ (x u) = 0} d ⬝ᵥ x v = c * φ (x v) := by
    unfold nF; rw [hc, smul_dotProduct, dv_dot, smul_eq_mul]
  rw [val]
  exact ⟨mul_nonneg c0.le (p1 v), by rw [mul_eq_zero, or_iff_right c0.ne']; rfl⟩

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-! ## 3. Small changes of the vertices -/
theorem det_low {a : Fin 5 → EV 5} {A : Submodule ℝ (EV 5)} (h : ∀ i, a i ∈ A) (hA : finrank ℝ A ≤ 4) : Matrix.det (fun i j => a i j : Matrix (Fin 5) (Fin 5) ℝ) = 0 := by
  by_contra k
  have li : LinearIndependent ℝ a := Matrix.linearIndependent_rows_of_det_ne_zero (A := fun i j => a i j) k
  have h1 := finrank_span_eq_card li
  have h2 : finrank ℝ (Submodule.span ℝ (Set.range a)) ≤ finrank ℝ A := Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i))
  rw [h1, Fintype.card_fin] at h2; omega

/-- a list Z of rank at most 4: the form is 0 on it -/
theorem nF_low {V : Type} [Finite V] {x : V → EV 5} {Z : Set V} {A : Submodule ℝ (EV 5)} (h : ∀ v ∈ Z, x v ∈ A) (hA : finrank ℝ A ≤ 4) (d : V) {v : V} (hv : v ∈ Z) : nF x Z d ⬝ᵥ x v = 0 := by
  classical
  have : Fintype (Fin 4 → Z) := Fintype.ofFinite _
  rw [nF_dot]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : (aF fun k => x (c k)) ⬝ᵥ x v = 0 := (aF_dot _ _).trans <| det_low (A := A) (fun i => by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]; exact h v hv
    · rw [Fin.snoc_castSucc]; exact h _ (c k).2) hA
  rw [this, mul_zero]

theorem tm_eq {V : Type} [Fintype V] {x : V → EV 5} (h : Submodule.span ℝ (Set.range x) = ⊤) : ∃ b : Fin 5 → V, Matrix.det (fun i j => x (b i) j : Matrix (Fin 5) (Fin 5) ℝ) ≠ 0 := by
  have r5 : finrank ℝ (Submodule.span ℝ (Set.range x)) = 5 := by rw [h, finrank_top, finrank_fin_fun]
  obtain ⟨g, hg, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  let e := finCongr r5
  choose b hb using fun i : Fin 5 => hg (e.symm i)
  refine ⟨b, ?_⟩
  have li' : LinearIndependent ℝ fun i => x (b i) := by
    have : (fun i => x (b i)) = g ∘ e.symm := funext hb
    rw [this]; exact li.comp _ e.symm.injective
  have u : IsUnit (Matrix.of fun i j => x (b i) j) := Matrix.linearIndependent_rows_iff_isUnit.1 li'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 u).ne_zero

/-! ## 4. Polynomials over Q near a continuous function -/
theorem poly_near [Fintype s] (hS : IsCompact (Basic E H)) {f : Basic E H → ℝ} (hf : Continuous f) {δ : ℝ} (δ0 : 0 < δ) : ∃ p : MvPolynomial s ℚ, ∀ y : Basic E H, |ev y.1 p - f y| < δ := by
  have : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 hS
  let co : s → C(Basic E H, ℝ) := fun i => ⟨fun y => y.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let φ : MvPolynomial s ℚ →ₐ[ℚ] C(Basic E H, ℝ) := MvPolynomial.aeval co
  have φv : ∀ p (y : Basic E H), φ p y = ev y.1 p := fun p y => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [φ, ev, MvPolynomial.aeval_C, algebraMap_apply]
    | add p q hp hq => simp only [ev, map_add, ContinuousMap.add_apply] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [ev, map_mul, ContinuousMap.mul_apply] at hp ⊢; rw [hp]
      simp [φ, co]
  let K : Subring C(Basic E H, ℝ) := (φ : MvPolynomial s ℚ →+* C(Basic E H, ℝ)).range.topologicalClosure
  have le : ∀ p, φ p ∈ K := fun p => Subring.le_topologicalClosure _ ⟨p, rfl⟩
  let A : Subalgebra ℝ C(Basic E H, ℝ) := { K.toSubsemiring with
    algebraMap_mem' := fun r => by
      show algebraMap ℝ C(Basic E H, ℝ) r ∈ _root_.closure ((φ : MvPolynomial s ℚ →+* C(Basic E H, ℝ)).range : Set C(Basic E H, ℝ))
      rw [Metric.mem_closure_iff]
      intro ε ε0
      obtain ⟨q, hq⟩ := exists_rat_near r ε0
      refine ⟨φ (MvPolynomial.C q), ⟨_, rfl⟩, ?_⟩
      rw [ContinuousMap.dist_lt_iff ε0]
      intro y
      rw [φv, Real.dist_eq]
      simpa [ev, MvPolynomial.aeval_C] using hq }
  have sep : A.SeparatesPoints := fun y y' h => by
    have : ∃ i, y.1 i ≠ y'.1 i := by
      by_contra k; push Not at k; exact h (Subtype.ext (funext k))
    obtain ⟨i, hi⟩ := this
    refine ⟨co i, ⟨co i, ?_, rfl⟩, hi⟩
    have := le (MvPolynomial.X i)
    rwa [show φ (MvPolynomial.X i) = co i from MvPolynomial.aeval_X _ _] at this
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have mem : (⟨f, hf⟩ : C(Basic E H, ℝ)) ∈ _root_.closure (A : Set C(Basic E H, ℝ)) := by
    have : (⟨f, hf⟩ : C(Basic E H, ℝ)) ∈ A.topologicalClosure := by rw [top]; trivial
    exact this
  have cl : _root_.closure (A : Set C(Basic E H, ℝ)) = _root_.closure ((φ : MvPolynomial s ℚ →+* C(Basic E H, ℝ)).range : Set C(Basic E H, ℝ)) := closure_closure
  rw [cl, Metric.mem_closure_iff] at mem
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem δ δ0
  rw [ContinuousMap.dist_lt_iff δ0] at hp
  refine ⟨p, fun y => ?_⟩
  have := hp y
  rw [Real.dist_eq, abs_sub_comm] at this
  rw [← φv]; exact this

end PT4.Jc
