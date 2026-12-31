/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Definitions
public import Library.FacesAnyDim.Block
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.Glue
public import Library.FaceExactDim.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`theoremA : TheoremA`, `theoremA_range : TheoremARange`, with no hypothesis.

Theorem A, finitely many separate marked faces in every dimension d >= 4.
(1) `pyr_up`: over a face of dimension r <= D take the (D - r)-fold pyramid; it is a regular family of D-polytopes of one type, and the face is a face of it. (2) `list_top`: the blocks of these families (`block`) are added one after the other (`sum_top`), beginning with the block of a constant simplex, which is not marked. The marked facets have no common vertex, since the vertices A of a sum are the two sets A side by side. (3) `glueAll` gives the polytopes Q_y. In a realization of the class y one linear bijection carries the vertices A to positive multiples of those of the open family; so the face j is projectively the D-polytope number j at y, and the face of this face is F_j(y). A facet of the open family that contains no vertex of G stays a face. (4) The converse is `down`. Range: for no marked face and S = two points a d-polytope with exactly two classes is needed, so d >= 4 (`k_occurs_iff`).

Notes on the statements. EVERY realization w of v is meant. J can be empty. S is any non-empty basic set. The marked faces are pairwise disjoint in (i) and arbitrary in (ii). No cited theorem, no hypothesis, no table.

=== STATEMENTS
* theoremA, theoremA_range : Theorem A, finitely many separate marked faces in every dimension d >= 4. `theoremA : TheoremA`, `theoremA_range : TheoremARange`, with no hypothesis.
* occurs_top : Finitely many families of D-polytopes as disjoint marked faces of one (D+1)-polytope
* faces_occur : (i) every finite list of regular families occurs
-/

/-! # Faces any dim: exact

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dma

open PT4.Dm PT4.Fp PT4.Jc PT4.G PT4.GConv PT4.Hd

open PT4Fin (Eh hom)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. The open family of a finite list -/
/-- there is an open family of (D+1)-polytopes with the marked facets F j, without common vertices -/
def Lst (D : ℕ) {s : Type} (E H : Finset (MvPolynomial s ℚ)) (J : Type) : Prop := ∀ (O : J → Type) [∀ j, Finite (O j)] (F : ∀ j, PT4.Ari.Basic E H → O j → Fin D → ℝ), (∀ j y, IsPolytope (F j y)) →
  (∀ j y y', IsCombIso (F j y) (F j y') (Equiv.refl (O j))) → (∀ j i k, PT4.Fp.Reg E H fun y => F j y i k) →
  ∃ (A G Φ : Type) (_ : Fintype A) (_ : Fintype G) (_ : Fintype Φ) (x : PT4.Ari.Basic E H → A ⊕ G → EV (D + 2)) (l : PT4.Ari.Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) (e : ∀ j, O j → A),
    TopFam E H x l Z ∧ P4 Z ∧ (∀ j, Mark x Z (F j) (e j)) ∧ Apart e

theorem list_top {D : ℕ} (hD : 2 ≤ D) {s : Type} {E H : Finset (MvPolynomial s ℚ)} (hne : (PT4.Ari.Basic E H).Nonempty) (J : Type) [Finite J] : Lst D E H J := by
  classical
  induction J using Finite.induction_empty_option with
  | of_equiv α h =>
    intro O _ F h1 h2 h3
    obtain ⟨A, G, Φ, _, _, _, x, l, Z, e, T, Q, m, d⟩ := h (fun a => O (α a)) (fun a => F (α a)) (fun a => h1 _) (fun a => h2 _) fun a => h3 _
    have key : ∀ b, ∃ e' : O b → A, Mark x Z (F b) e' ∧ ∃ a, α a = b ∧ Set.range e' = Set.range (e a) := fun b => by
      obtain ⟨a, rfl⟩ := α.surjective b; exact ⟨e a, m a, a, rfl, rfl⟩
    choose e' m' c c1 c2 using key
    refine ⟨A, G, Φ, inferInstance, inferInstance, inferInstance, x, l, Z, e', T, Q, m', fun i j hij => ?_⟩
    rw [c2, c2]; exact d _ _ fun q => hij (by rw [← c1 i, ← c1 j, q])
  | h_empty =>
    intro O _ F _ _ _
    obtain ⟨G, Φ, _, _, x, l, Z, T, Q, -⟩ := block hD hne (F := fun _ => PT4.Dim.splx D) (fun _ => PT4.Dim.splx_poly D) (fun _ _ => comb_refl _) fun o a => by
      rcases o with _ | i
      · simpa [PT4.Dim.splx] using PT4.Fa.Reg.zero (E0 := E) (H0 := H)
      · by_cases h : a = i
        · subst h; simpa [PT4.Dim.splx] using PT4.Fa.Reg.one (E0 := E) (H0 := H)
        · simpa [PT4.Dim.splx, h] using PT4.Fa.Reg.zero (E0 := E) (H0 := H)
    exact ⟨_, G, Φ, inferInstance, inferInstance, inferInstance, x, l, Z, fun j => j.elim, T, Q, fun j => j.elim, fun j => j.elim⟩
  | h_option h =>
    intro O _ F h1 h2 h3
    obtain ⟨A, G, Φ, _, _, _, x, l, Z, e, T, Q, m, d⟩ := h (fun a => O (some a)) (fun a => F (some a)) (fun a => h1 _) (fun a => h2 _) fun a => h3 _
    have := Fintype.ofFinite (O none)
    obtain ⟨G', Φ', _, _, x', l', Z', T', Q', m'⟩ := block hD hne (h1 none) (h2 none) (h3 none)
    obtain ⟨G2, Φ2, _, _, x2, l2, Z2, T2, Q2, k1, k2⟩ := sum_top (by omega) hne T Q T' Q'
    refine ⟨A ⊕ O none, G2, Φ2, inferInstance, inferInstance, inferInstance, x2, l2, Z2, fun j => match j with | none => Sum.inr ∘ id | some a => Sum.inl ∘ e a, T2, Q2, ?_, ?_⟩
    · rintro (_ | a)
      exacts [k2 _ _ _ m', k1 _ _ _ (m a)]
    · rintro (_ | a) (_ | b) hij
      · exact absurd rfl hij
      · refine Set.disjoint_left.2 ?_; rintro _ ⟨o, rfl⟩ ⟨o', q⟩; exact Sum.inl_ne_inr q
      · refine Set.disjoint_left.2 ?_; rintro _ ⟨o, rfl⟩ ⟨o', q⟩; exact Sum.inr_ne_inl q
      · refine Set.disjoint_left.2 ?_; rintro _ ⟨o, rfl⟩ ⟨o', q⟩
        exact Set.disjoint_left.1 (d a b fun k => hij (by rw [k])) ⟨o, rfl⟩ ⟨o', Sum.inl.inj q⟩

/-! ## 2. The glue: marked facets -/
/-- finitely many families of D-polytopes as disjoint marked faces of one (D+1)-polytope -/
theorem occurs_top {D : ℕ} (hD : 3 ≤ D) {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {g : ∀ j, I j → Fin D → ℝ} {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (F : ∀ j, S → Real (g j)) (hS : PT4.G.Basic S) (hne : S.Nonempty)
    (hF : ∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (D + 1) → ℝ) (e : ∀ j, I j → V) (Th : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ Apart e ∧ IsFacesMap F v e Th := by
  have := Fintype.ofFinite ν
  obtain ⟨E, P, hS⟩ := hS
  have hS : S = PT4.Ari.Basic E P := hS
  subst hS
  obtain ⟨A, G, Φ, _, _, _, x, l, Z, e, T, Q, m, d⟩ := list_top (D := D) (by omega) hne J I (fun j y => (F j y).1) (fun j y => (F j y).2.1) (fun j => (same (F j)).2) hF
  obtain ⟨V, fV, q, k, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := PT4.Dd.glueAll D hD ν E P hne A G Φ x l Z T N
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨Θ, b1, b2⟩ := a11 ⟨y0, hy0⟩
  refine ⟨V, fV, q ⟨y0, hy0⟩, fun j => k ∘ e j, Θ, a2, a3 _, fun i j hij => ?_, b1, b1.fields, fun w j => ?_⟩
  · refine Set.disjoint_left.2 ?_; rintro _ ⟨o, rfl⟩ ⟨o', h⟩
    exact Set.disjoint_left.1 (d i j hij) ⟨o, rfl⟩ ⟨o', a1 h⟩
  · have h := (b2 w _).1 rfl
    set y := Θ (cl w)
    obtain ⟨T0, c, t1, -⟩ := a7 y V w.1 (Equiv.refl V) h
    obtain ⟨φ, c', p1, p2⟩ := (m j).shp y
    obtain ⟨f, hf⟩ := (m j).fac
    refine ⟨a1.comp (m j).inj, ?_, T0.symm.toLinearMap ∘ₗ φ, fun o => c' o * (c (e j o))⁻¹, T0.symm.injective.comp p1, fun o => ⟨mul_pos (p2 o).1 (inv_pos.2 (t1 _).1), ?_⟩⟩
    · have r := a8 (Set.range (e j)) (fun v hv => by
        obtain ⟨o, rfl⟩ := (hf v).1 (hv f (by rintro _ ⟨o, rfl⟩; exact (hf _).2 ⟨o, rfl⟩))
        exact ⟨_, ⟨o, rfl⟩, rfl⟩) y
      have r := (proj_comb h _).1 r
      rwa [show (Equiv.refl V) '' (k '' Set.range (e j)) = Set.range (k ∘ e j) by rw [Set.range_comp]; simp] at r
    · have p := (p2 o).2
      have t := (t1 (e j o)).2
      have c0 := (t1 (e j o)).1.ne'
      show T0.symm (φ (hom (F j y).1 o)) = _
      rw [p, map_smul, mul_smul]; congr 1
      rw [LinearEquiv.symm_apply_eq, map_smul]
      change _ = _ • T0 (hom w.1 ((Equiv.refl V) (k (e j o))))
      rw [t, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem pyr_up {ν : Type} {S : Set (ν → ℝ)} (r : ℕ) {I : Type} [Finite I] {g : I → Fin r → ℝ} (hg : IsPolytope g) (F : S → Real g) (hF : ∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) (k : ℕ) :
    ∃ (I' : Type) (_ : Finite I') (g' : I' → Fin (r + k) → ℝ) (F' : S → Real g') (b : I → I'), IsPolytope g' ∧ (∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F' y).1 i a) ∧ ∀ y, FaceAs (F y).1 (F' y).1 b := by
  induction k with
  | zero => exact ⟨I, inferInstance, g, F, id, hg, hF, fun y => ⟨Function.injective_id, by rw [Set.range_id]; exact (isFace_vf _ _).2 (vf_univ _), LinearMap.id, fun _ => 1, Function.injective_id, fun i => ⟨one_pos, by rw [one_smul]; rfl⟩⟩⟩
  | succ k ih =>
    obtain ⟨I', _, g', F', b, a1, a2, a3⟩ := ih
    refine ⟨Option I', inferInstance, pyr g', fun y => pyrR (F' y), some ∘ b, poly_pyr a1, fun o a => ?_, fun y => PT4.Fd.FaceAs.trans (ε := b) (e := some) (a3 y) (faceAs_pyr _)⟩
    have c0 : PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => (0 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 0
    have c1 : PT4.G.Reg (Subtype.val : S → ν → ℝ) fun _ => (1 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 1
    rcases o with _ | i <;> refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa [pyrR, PT4.G.pyr] using c1
    · simpa [pyrR, PT4.G.pyr] using c0
    · simpa [pyrR, PT4.G.pyr] using c0
    · simpa [pyrR, PT4.G.pyr] using a2 i a

theorem pyr_to {ν : Type} {S : Set (ν → ℝ)} {r D : ℕ} (h : r ≤ D) {I : Type} [Finite I] {g : I → Fin r → ℝ} (hg : IsPolytope g) (F : S → Real g) (hF : ∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) :
    ∃ (I' : Type) (_ : Finite I') (g' : I' → Fin D → ℝ) (F' : S → Real g') (b : I → I'), IsPolytope g' ∧ (∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F' y).1 i a) ∧ ∀ y, FaceAs (F y).1 (F' y).1 b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact pyr_up r hg F hF k

/-! ## 4. The end -/
/-- (i) EVERY FINITE LIST OF REGULAR FAMILIES OCCURS -/
theorem faces_occur {d : ℕ} (hd : 4 ≤ d) : FacesOccur d := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  intro J _ I _ r g hr hg ν _ S F hS hne hF N
  choose I' fI g' F' b a1 a2 a3 using fun j => pyr_to (Nat.lt_succ_iff.1 (hr j)) (hg j) (F j) (hF j)
  obtain ⟨V, fV, v, e, Th, c1, c2, c3, c4, c5, c6⟩ := occurs_top (by omega) F' hS hne a2 N
  refine ⟨V, fV, v, fun j => e j ∘ b j, Th, c1, c2, fun i j hij => ?_, c4, c5, fun w j => PT4.Fd.FaceAs.trans (ε := b j) (e := e j) (a3 j _) (c6 w j)⟩
  exact Set.disjoint_of_subset (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _) (c3 i j hij)

/-- (ii) NOTHING ELSE OCCURS -/
theorem faces_only (d : ℕ) : FacesOnly d := by
  intro J _ I r g hg V _ v e hv h
  obtain ⟨ν, fν, S, F, Θ, a0, a1, a2, a3, a4⟩ := down hv (g := g) (e := e) h
  exact ⟨ν, fν, S, F, homeoOf Θ a3, a0, a1, a2, a3, a3.fields, a4⟩

/-- THEOREM A -/
theorem theoremA : TheoremA := fun d hd => ⟨faces_occur hd, faces_only d⟩

/-- the exact range of d -/
theorem theoremA_range : TheoremARange := fun d => ⟨fun h => by
  obtain ⟨V, fV, v, e, Th, -, b1, -, -⟩ := h Empty (fun _ => Empty) (fun _ => 0) (fun _ _ _ => 0) (fun j => j.elim) (fun j => j.elim) _ Two (fun j => j.elim) two_basic two_ne (fun j => j.elim) 0
  exact (k_occurs_iff d 2 le_rfl).1 ⟨V, fV, v, b1, (Nat.card_congr Th.toEquiv).trans two_card⟩, faces_occur⟩

end PT4.Dma
