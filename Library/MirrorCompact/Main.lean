/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorCompact.Case

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the result that is used for "condition (1.1) is needed" in dimension 4. Written from the Lean proof.

Let w be a realization of the 4-polytope v with an affine mirror, and let the component of its class be compact. By the theorem on mirrors in every dimension, exactly one vertex is on the positive side, or the vertices of the closed positive side are the vertices of a facet. In the two cases apply the theorems on the matrix of the values of the facet forms at the vertices. There are three results. (1) The matrix has an escaping path. Then the component is not compact, a contradiction. (2) There are at most 6 facets or at most 6 vertices. Then v is projectively unique, and it has at most 9 vertices. (3) The matrix is unique. Two realizations of v have the matrix of w up to positive factors, so they differ by a linear bijection of R^5 and positive factors. So v is projectively unique. The number of the vertices and the list of the tables come from the same theorems.

=== STATEMENTS
* compact_four : Let v be a 4-polytope, w a realization of v and T an affine reflection of R^4, perhaps oblique, that takes each vertex of w to a vertex of w. If the connected component of the class of w in the space of the classes with names is compact, or if this whole space is compact, then v is projectively unique, there is only one class, v has at most 9 vertices, and v is in this list: 5 vertices; 6 facets with a signed table; 6 vertices with a signed table; or one of the explicit tables TA, the polar table of TA, and TB.
* compact_component_four : The same conclusion for a mirror that is given by a permutation of the names, an affine function and a direction, if the connected component of the class of w is compact.
-/

/-! # Mirror compact

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.M4

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

open PT4.G (Real Cls cl base)

open PT4.GConv (Fac Pos IsSlack Vf)

open PT4Fin (Eh hom)

open PT4.MirC (Mirror IsRefl)

section

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}

/-- one realization with a unique matrix: v is projectively unique -/
theorem pu_of_uniq (hv : IsPolytope v) (w : Real v) {y : Fac v → Dual ℝ (Eh d)} (C : Cfg (hom w.1) y) (hy : ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1) (h : Uniq (d + 1) (sl (hom w.1) y)) :
    ProjectivelyUnique v := by
  have key : ∀ w' : Real v, IsProjIso w.1 w'.1 (Equiv.refl V) := fun w' => by
    obtain ⟨y', C', hy'⟩ := cfg_of hv w'
    obtain ⟨a, b, a0, b0, hab⟩ := h (sl (hom w'.1) y') (Rk.of_dual (PT4Fin.finrank_Eh d) _ _) fun i Z =>
      ⟨fun e => (hy' i Z).2 ((hy i Z).1 e), fun e => lt_of_le_of_ne (C'.nn i Z) fun e' => e ((hy i Z).2 ((hy' i Z).1 e'.symm))⟩
    exact C.iso C' a b a0 b0 hab
  exact PT4.Dim3.pu_of_refl v fun w' hw' hc => PT4.G.proj_trans (PT4.G.proj_symm (key (base hv))) (key ⟨w', hw', hc⟩)

theorem card_fac (hv : IsPolytope v) : Nat.card (PT4Fin.Fct v) = Fintype.card (Fac v) := by
  let e : PT4Fin.Fct v ≃ Fac v := Equiv.subtypeEquivRight fun Z => (PT4Fin.isFacet_iff v hv Z).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

/-- a projectively unique polytope has one class -/
theorem one_class (h : ProjectivelyUnique v) : Subsingleton (Cls v) := by
  refine ⟨fun c c' => ?_⟩
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
  obtain ⟨w', rfl⟩ := PT4.G.cl_surj c'
  rw [PT4.G.cl_eq]
  exact PT4.G.proj_trans (PT4.G.proj_symm (h V w.1 w.2.1 _ w.2.2)) (h V w'.1 w'.2.1 _ w'.2.2)

/-- the vertices of v and the facets of v have the incidences of the table T: the vertex ρ a is on the facet e k if and only if k is not in T a -/
def HasTable (v : V → Fin d → ℝ) {n : ℕ} (T : Fin n → Finset (Fin 7)) : Prop :=
  ∃ (ρ : Fin n ≃ V) (e : Fin 7 ≃ Fac v), ∀ a k, ρ a ∈ (e k).1 ↔ k ∉ T a

/-- the polar table: the facet ρ a contains the vertex e k if and only if k is not in T a -/
def HasPolarTable (v : V → Fin d → ℝ) {n : ℕ} (T : Fin n → Finset (Fin 7)) : Prop :=
  ∃ (ρ : Fin n ≃ Fac v) (e : Fin 7 ≃ V), ∀ a k, e k ∈ (ρ a).1 ↔ k ∉ T a

/-- names from a table: the columns of T are separated by its rows, and its rows are different -/
theorem Tab.names {ι κ : Type} {n : ℕ} {S : ι → κ → ℝ} {T : Fin n → Finset (Fin 7)} (h : Tab S T) (h1 : ∀ k k', k ≠ k' → ∃ a, k ∈ T a ∧ k' ∉ T a) (h2 : Function.Injective T)
    (hS : ∀ i i', (∀ k, S i k = 0 → S i' k = 0) → i = i') : ∃ (ρ : Fin n ≃ ι) (e : Fin 7 ≃ κ), ∀ a k, S (ρ a) (e k) = 0 ↔ k ∉ T a := by
  obtain ⟨e, e1, e2, e3⟩ := h
  choose ρ hρ using e2
  have z : ∀ {i s}, Row S e i s → ∀ k, S i (e k) = 0 ↔ k ∉ s := fun hr k => ⟨fun q w => ((hr k).1 w).ne' q, (hr k).2⟩
  have ei : Function.Injective e := fun k k' q => by
    by_contra w
    obtain ⟨a, a1, a2⟩ := h1 k k' w
    have := (z (hρ a) k').2 a2
    exact ((hρ a k).1 a1).ne' (by rw [q]; exact this)
  have ri : Function.Injective ρ := fun a a' q => h2 (Finset.ext fun k => by
    have := (z (hρ a) k).symm
    rw [q] at this
    exact not_iff_not.1 (this.trans (z (hρ a') k)))
  have rs : Function.Surjective ρ := fun i => by
    obtain ⟨a, ha⟩ := e3 i
    refine ⟨a, hS _ _ fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := e1 k
    exact (z ha k).2 ((z (hρ a) k).1 hk)
  exact ⟨Equiv.ofBijective ρ ⟨ri, rs⟩, Equiv.ofBijective e ⟨ei, e1⟩, fun a k => z (hρ a) k⟩

/-- **The list of the types.** (1) the simplex; (2) six facets, with a signed table; (3) six vertices, with a signed table; (4) to (6) the two tables TA, TB and the polar table of TA. -/
def TypeList (v : V → Fin d → ℝ) : Prop :=
  Fintype.card V = d + 1 ∨ (∃ σ, Six (fun (i : V) (Z : Fac v) => i ∉ Z.1) σ ∧ Fintype.card (Fac v) = d + 2) ∨
    (∃ σ, Six (fun (Z : Fac v) (i : V) => i ∉ Z.1) σ ∧ Fintype.card V = d + 2) ∨ HasTable v TA ∨ HasPolarTable v TA ∨ HasTable v TB

theorem Six.congr {ι κ : Type} {N N' : ι → κ → Prop} {σ : κ → SignType} (h : Six N σ) (e : ∀ i k, N i k ↔ N' i k) : Six N' σ := by
  refine ⟨h.1, h.2.1, fun A => Iff.trans ?_ (h.2.2 A)⟩
  exact exists_congr fun i => forall_congr' fun k => by rw [e]

/-- the table TB is its own polar table -/
theorem polarB (v : V → Fin d → ℝ) (h : HasPolarTable v TB) : HasTable v TB := by
  obtain ⟨ρ, e, h⟩ := h
  let f : Fin 7 ≃ Fin 7 := ⟨![1, 2, 0, 5, 3, 6, 4], ![2, 0, 1, 4, 6, 3, 5], by decide, by decide⟩
  let g : Fin 7 ≃ Fin 7 := ⟨![2, 0, 1, 4, 6, 3, 5], ![1, 2, 0, 5, 3, 6, 4], by decide, by decide⟩
  have key : ∀ b l, f.symm b ∈ TB (g.symm l) ↔ l ∈ TB b := by decide
  exact ⟨f.symm.trans e, g.symm.trans ρ, fun b l => (h (g.symm l) (f.symm b)).trans (not_congr (key b l))⟩

variable {v : V → Fin 4 → ℝ}

theorem card_low (w : Real v) {y : Fac v → Dual ℝ (Eh 4)} (C : Cfg (hom w.1) y) : 5 ≤ Fintype.card V ∧ 5 ≤ Fintype.card (Fac v) := by
  constructor
  · have := finrank_range_le_card (R := ℝ) (hom w.1)
    rwa [Set.finrank, C.span, finrank_top, PT4Fin.finrank_Eh] at this
  · have := finrank_range_le_card (R := ℝ) y
    rwa [Set.finrank, C.spand, finrank_top, Subspace.dual_finrank_eq, PT4Fin.finrank_Eh] at this

theorem list_few_facets (w : Real v) {y : Fac v → Dual ℝ (Eh 4)} (C : Cfg (hom w.1) y) (hy : ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1) (h : Fintype.card (Fac v) ≤ 6) : TypeList v := by
  classical
  obtain ⟨l1, l2⟩ := card_low w C
  by_cases h5 : Fintype.card (Fac v) = 5
  · left
    have := C.swap.simplex (by rw [Subspace.dual_finrank_eq, PT4Fin.finrank_Eh]; omega)
    omega
  · right; left
    obtain ⟨σ, hσ⟩ := C.six (by rw [PT4Fin.finrank_Eh]; omega)
    exact ⟨σ, hσ.congr fun i Z => not_congr (hy i Z), by omega⟩

theorem list_few_vertices (w : Real v) {y : Fac v → Dual ℝ (Eh 4)} (C : Cfg (hom w.1) y) (hy : ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1) (h : Fintype.card V ≤ 6) : TypeList v := by
  classical
  obtain ⟨l1, l2⟩ := card_low w C
  by_cases h5 : Fintype.card V = 5
  · exact Or.inl h5
  · right; right; left
    obtain ⟨σ, hσ⟩ := C.swap.six (by rw [Subspace.dual_finrank_eq, PT4Fin.finrank_Eh]; omega)
    exact ⟨σ, hσ.congr fun Z i => not_congr (hy i Z), by omega⟩

theorem tabs_ok : ((∀ k k', k ≠ k' → ∃ a, k ∈ TA a ∧ k' ∉ TA a) ∧ Function.Injective TA) ∧ (∀ k k', k ≠ k' → ∃ a, k ∈ TB a ∧ k' ∉ TB a) ∧ Function.Injective TB := by decide

/-- **CASE (II)**: the closed side of the mirror is a facet. -/
theorem case_facet (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh 4)} {n : Fin 4 → ℝ} (M : Mirror w.1 s h n) (hF : PT4Fin.IsFacet w.1 {i | 0 ≤ h (1, w.1 i)})
    (hK : IsCompact (connectedComponent (cl w))) : ProjectivelyUnique v ∧ Fintype.card V ≤ 9 ∧ TypeList v := by
  obtain ⟨y, C, hy⟩ := cfg_of hv w
  obtain ⟨p1, p2⟩ := slack_cfg w C hy
  have hT : ∀ i, ∃ i', ∃ c : ℝ, 0 < c ∧ hom w.1 i - (2 * h (hom w.1 i)) • ((0 : ℝ), n) = c • hom w.1 i' := fun i =>
    ⟨s i, 1, one_pos, by rw [one_smul]; exact Prod.ext (by simp [hom]) (by show w.1 i - (2 * h (1, w.1 i)) • n = w.1 (s i); rw [M.map])⟩
  rcases C.refl_facet (PT4Fin.finrank_Eh 4) h (0, n) M.unit hT ⟨_, (PT4.GConv.fac_real w _).1 hF⟩ (fun i => hy i _) with H | H | H
  · exact absurd hK (not_compact hv w p1 p2 H)
  · exact ⟨PT4.Dim3.few_facets v hv (by rw [card_fac hv]; exact H), C.nine (PT4Fin.finrank_Eh 4) H, list_few_facets w C hy H⟩
  · refine ⟨pu_of_uniq hv w C hy H.1, H.2.2.1, ?_⟩
    have sep : ∀ i i', (∀ k, sl (hom w.1) y i k = 0 → sl (hom w.1) y i' k = 0) → i = i' := C.irrd
    rcases H.2.2.2 with t | t
    · obtain ⟨ρ, e, he⟩ := t.names tabs_ok.1.1 tabs_ok.1.2 sep
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, e, fun a k => (hy _ _).symm.trans (he a k)⟩)))
    · obtain ⟨ρ, e, he⟩ := t.names tabs_ok.2.1 tabs_ok.2.2 sep
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ρ, e, fun a k => (hy _ _).symm.trans (he a k)⟩))))

/-- **CASE (I)**: exactly one vertex on one side of the mirror. -/
theorem case_one (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh 4)} {n : Fin 4 → ℝ} (M : Mirror w.1 s h n) (hU : ∃! i, 0 < h (1, w.1 i))
    (hK : IsCompact (connectedComponent (cl w))) : ProjectivelyUnique v ∧ Fintype.card V ≤ 9 ∧ TypeList v := by
  obtain ⟨y, C, hy⟩ := cfg_of hv w
  obtain ⟨p1, p2⟩ := slack_cfg w C hy
  have hT : ∀ i, ∃ c : ℝ, 0 < c ∧ hom w.1 i - (2 * h (hom w.1 i)) • ((0 : ℝ), n) = c • hom w.1 (s i) := fun i =>
    ⟨1, one_pos, by rw [one_smul]; exact Prod.ext (by simp [hom]) (by show w.1 i - (2 * h (1, w.1 i)) • n = w.1 (s i); rw [M.map])⟩
  obtain ⟨i₀, h0, hu⟩ := hU
  rcases C.refl_one (PT4Fin.finrank_Eh 4) h (0, n) M.unit (fun i => ⟨s i, hT i⟩) i₀ (s i₀) h0 (hT i₀) hu with H | H | H
  · exact absurd hK (not_compact hv w p1 p2 H)
  · exact ⟨PT4.Dim3.few_vertices v hv H, by omega, list_few_vertices w C hy H⟩
  · refine ⟨pu_of_uniq hv w C hy H.1, by omega, ?_⟩
    have sep : ∀ Z Z', (∀ i, sl (hom w.1) y i Z = 0 → sl (hom w.1) y i Z' = 0) → Z = Z' := C.irr
    rcases H.2.2.2 with t | t
    · obtain ⟨ρ, e, he⟩ := t.names tabs_ok.1.1 tabs_ok.1.2 sep
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, e, fun a k => (hy _ _).symm.trans (he a k)⟩))))
    · obtain ⟨ρ, e, he⟩ := t.names tabs_ok.2.1 tabs_ok.2.2 sep
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (polarB v ⟨ρ, e, fun a k => (hy _ _).symm.trans (he a k)⟩)))))

/-- **THEOREM.** Let v be a 4-polytope and w a realization of v with a mirror. If the connected component of the class of w is compact, then v is projectively unique, it has at most 9 vertices, and its type is in the list. -/
theorem compact_component_four (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh 4)} {n : Fin 4 → ℝ} (M : Mirror w.1 s h n)
    (hK : IsCompact (connectedComponent (cl w))) : ProjectivelyUnique v ∧ Fintype.card V ≤ 9 ∧ TypeList v := by
  rcases PT4.MirC.compact_component hv w M hK with H | H
  · exact case_one hv w M H hK
  · exact case_facet hv w M H hK

/-- **THEOREM (affine maps).** Let v be a 4-polytope, w a realization of v and T an affine reflection that carries the vertex set of w to itself. If the connected component of the class of w is compact, in particular if the
space of all classes is compact, then this space is one point. -/
theorem compact_four (hv : IsPolytope v) (w : Real v) {T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)} {f : Dual ℝ (Eh 4)} (hT : IsRefl T f) (hs : ∀ i, ∃ j, T (w.1 i) = w.1 j)
    (hK : IsCompact (connectedComponent (cl w)) ∨ CompactSpace (Cls v)) : ProjectivelyUnique v ∧ Subsingleton (Cls v) ∧ Fintype.card V ≤ 9 ∧ TypeList v := by
  obtain ⟨s, n, M, -⟩ := PT4.MirC.mirror_of_map w.2.1 hT hs
  have hK' : IsCompact (connectedComponent (cl w)) := by
    rcases hK with h | h
    · exact h
    · exact isClosed_connectedComponent.isCompact
  obtain ⟨h1, h2⟩ := compact_component_four hv w M hK'
  exact ⟨h1, one_class h1, h2⟩

end

end PT4.M4

open Module
