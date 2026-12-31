/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.SimpleVertices
public import Library.TwoPolygonsJoint.RegularVertices

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The faces of X_y with an unmarked vertex.
A facet with four vertices has rank 4 (all forms that are 0 on it are multiples of its form), so its parts are cut out by forms. In a pyramid with apex q over the polygon B1: let a_C be the sum of the facet forms round C, C a vertex or an edge of B1. The form a_C - t a_B1, with t such that it is 0 at q, is 0 on C and q and positive on the rest of B1.

Notes on the statements. The rank condition is the condition of the text that F_1, F_2 are 2-faces. No cited theorem.

=== STATEMENTS
* facet_rk : The forms that are 0 on a facet are multiples of its form, so the rank of a facet is at least 4
* smp : a facet with four vertices is a simplex
-/

/-! # Two polygons joint: free faces

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

theorem vals4 {a : Fin 4 → EV 5} (li : LinearIndependent ℝ a) (t : Fin 4 → ℝ) : ∃ y : EV 5, ∀ i, y ⬝ᵥ a i = t i := by
  have rk : (Matrix.of a).rank = 4 := by
    have := LinearIndependent.rank_matrix (M := Matrix.of a) li
    simpa using this
  have top : LinearMap.range (Matrix.of a).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact rk)
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 top t
  exact ⟨y, fun i => by rw [dotProduct_comm]; exact congrFun hy i⟩

/-- the forms that are 0 on a facet are multiples of its form, so the rank of a facet is at least 4 -/
theorem facet_rk {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5} (P : Pol x l) (F : Φ) {A : Submodule ℝ (EV 5)} (h : ∀ v, l F ⬝ᵥ x v = 0 → x v ∈ A) : 4 ≤ finrank ℝ A := by
  by_contra k; push Not at k
  obtain ⟨n, b, hb⟩ : ∃ (n : ℕ) (b : Fin n → EV 5), n ≤ 3 ∧ Submodule.span ℝ (Set.range b) = A := by
    refine ⟨finrank ℝ A, fun i => (Module.finBasis ℝ A i : EV 5), by omega, ?_⟩
    have := (Module.finBasis ℝ A).span_eq
    have e : Set.range (fun i => (Module.finBasis ℝ A i : EV 5)) = A.subtype '' Set.range (Module.finBasis ℝ A) := by rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, this, Submodule.map_top, Submodule.range_subtype]
  let U : Submodule ℝ (EV 5) := LinearMap.ker (Matrix.of b).mulVecLin
  have r := (Matrix.of b).mulVecLin.finrank_range_add_finrank_ker
  have r1 := (LinearMap.range (Matrix.of b).mulVecLin).finrank_le
  rw [finrank_fin_fun] at r r1
  have le : U ≤ Submodule.span ℝ {l F} := fun y hy => by
    have yA : ∀ z ∈ A, y ⬝ᵥ z = 0 := fun z hz => by
      rw [← hb.2] at hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; rw [dotProduct_comm]; exact congrFun (LinearMap.mem_ker.1 hy) i
      | zero => exact dotProduct_zero _
      | add a b _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
      | smul c a _ h => rw [dotProduct_smul, h, smul_zero]
    obtain ⟨c, rfl⟩ := P.kf F y fun v hv => yA _ (h v hv)
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have r2 := (Submodule.finrank_mono le).trans (finrank_span_le_card ({l F} : Set (EV 5)))
  simp only [Set.toFinset_singleton, Finset.card_singleton] at r2
  have r' : finrank ℝ (LinearMap.range (Matrix.of b).mulVecLin) + finrank ℝ U = 5 := r
  have := hb.1
  omega

section

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5}

theorem li4 (P : Pol x l) {F : Φ} {q a b c : V} (h : {v | l F ⬝ᵥ x v = 0} = {q, a, b, c}) : LinearIndependent ℝ ![x q, x a, x b, x c] := by
  have r := facet_rk P F (A := Submodule.span ℝ (Set.range ![x q, x a, x b, x c])) fun v hv => by
    have : v ∈ ({q, a, b, c} : Set V) := h ▸ hv
    rcases this with rfl | rfl | rfl | rfl
    exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩, Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩]
  rw [linearIndependent_iff_card_eq_finrank_span]
  have := finrank_range_le_card (R := ℝ) ![x q, x a, x b, x c]
  rw [Fintype.card_fin] at this ⊢
  exact le_antisymm r this

/-- a facet with four vertices is a simplex -/
theorem smp (P : Pol x l) {F : Φ} {q a b c : V} (h : {v | l F ⬝ᵥ x v = 0} = {q, a, b, c}) : Clo (fun F v => l F ⬝ᵥ x v = 0) {q, a} ∧ Clo (fun F v => l F ⬝ᵥ x v = 0) {q, a, b} := by
  have li := li4 P h
  have m : ∀ w, l F ⬝ᵥ x w = 0 ↔ w ∈ ({q, a, b, c} : Set V) := fun w => by rw [← h]; rfl
  constructor
  · obtain ⟨y, hy⟩ := vals4 li ![0, 0, 1, 1]
    have y0 : y ⬝ᵥ x q = 0 := hy 0
    have y1 : y ⬝ᵥ x a = 0 := hy 1
    have y2 : y ⬝ᵥ x b = 1 := hy 2
    have y3 : y ⬝ᵥ x c = 1 := hy 3
    refine clo_of_form P (F := F) (fun w hw => (m w).2 (by rcases hw with rfl | rfl <;> simp)) y (fun w hw => by rcases hw with rfl | rfl; exacts [y0, y1]) fun w hw nw => ?_
    rcases (m w).1 hw with rfl | rfl | rfl | rfl
    exacts [absurd (.inl rfl) nw, absurd (.inr rfl) nw, y2 ▸ one_pos, y3 ▸ one_pos]
  · obtain ⟨y, hy⟩ := vals4 li ![0, 0, 0, 1]
    have y0 : y ⬝ᵥ x q = 0 := hy 0
    have y1 : y ⬝ᵥ x a = 0 := hy 1
    have y2 : y ⬝ᵥ x b = 0 := hy 2
    have y3 : y ⬝ᵥ x c = 1 := hy 3
    refine clo_of_form P (F := F) (fun w hw => (m w).2 (by rcases hw with rfl | rfl | rfl <;> simp)) y (fun w hw => by rcases hw with rfl | rfl | rfl; exacts [y0, y1, y2]) fun w hw nw => ?_
    rcases (m w).1 hw with rfl | rfl | rfl | rfl
    exacts [absurd (.inl rfl) nw, absurd (.inr (.inl rfl)) nw, absurd (.inr (.inr rfl)) nw, y3 ▸ one_pos]

end

theorem four {V : Type} [Finite V] {A : Set V} (h : A.ncard = 4) {q v : V} (hq : q ∈ A) (hv : v ∈ A) (n : v ≠ q) : ∃ b c, A = {q, v, b, c} ∧ b ≠ q ∧ b ≠ v ∧ c ≠ q ∧ c ≠ v ∧ b ≠ c := by
  have s : ({q, v} : Set V) ⊆ A := by rintro _ (rfl | rfl); exacts [hq, hv]
  have c2 := Set.ncard_sdiff s
  rw [h, Set.ncard_pair n.symm] at c2
  obtain ⟨b, c, bc, e⟩ := Set.ncard_eq_two.1 c2
  have hb : b ∈ A \ {q, v} := e ▸ .inl rfl
  have hc : c ∈ A \ {q, v} := e ▸ .inr rfl
  refine ⟨b, c, ?_, fun k => hb.2 (.inl k), fun k => hb.2 (.inr k), fun k => hc.2 (.inl k), fun k => hc.2 (.inr k), bc⟩
  rw [← Set.union_sdiff_cancel s, e]
  ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end PT4.Jc
