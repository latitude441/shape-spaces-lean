/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.LatConst

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
TOOLS IN R^μ FOR THE THIN FAMILY: ranks of lists with the same independent subsets (`rk_eq`), a form that is 0 on a list of rank < μ (`kill`), a form that is 0 on the common zeros of two forms (`span2`), continuity of dot products.

Linear algebra.

Notes on the statements. No cited theorem.

=== STATEMENTS
* rk_eq, kill, span2 : Tools in R^m: lists with the same independent subsets have the same rank (`rk_eq`); a list of rank < m has a common zero, not 0 (`kill`); a form that is 0 at the common zeros of two independent forms is a combination of them (`span2`).
-/

/-! # Facet every dimension: rank

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

variable {μ : ℕ}

theorem rk_le {U : Type} [Finite U] {y y' : U → EV μ} (h : ∀ A : Set U, LinearIndependent ℝ (fun a : A => y a) → LinearIndependent ℝ (fun a : A => y' a)) (A : Set U) :
    finrank ℝ (Submodule.span ℝ (y '' A)) ≤ finrank ℝ (Submodule.span ℝ (y' '' A)) := by
  classical
  obtain ⟨B, hB, sB, iB⟩ := exists_linearIndepOn_extension (K := ℝ) (v := y) (s := (∅ : Set U)) (t := A) (linearIndepOn_empty ℝ y) (Set.empty_subset _)
  have : Fintype B := Fintype.ofFinite _
  have sp : y '' A ⊆ Submodule.span ℝ (y '' B) := iB.1
  have iB : LinearIndependent ℝ (fun a : B => y a) := iB.2
  have e : Submodule.span ℝ (y '' A) = Submodule.span ℝ (y '' B) := le_antisymm (Submodule.span_le.2 sp) (Submodule.span_mono (Set.image_mono hB))
  have r1 : Set.range (fun a : B => y a) = y '' B := by ext v; simp
  have r2 : Set.range (fun a : B => y' a) = y' '' B := by ext v; simp
  rw [e, ← r1, finrank_span_eq_card iB, ← finrank_span_eq_card (h B iB), r2]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hB))

theorem rk_eq {U : Type} [Finite U] {y y' : U → EV μ} (h : ∀ A : Set U, LinearIndependent ℝ (fun a : A => y a) ↔ LinearIndependent ℝ (fun a : A => y' a)) (A : Set U) :
    finrank ℝ (Submodule.span ℝ (y '' A)) = finrank ℝ (Submodule.span ℝ (y' '' A)) := le_antisymm (rk_le (fun A => (h A).1) A) (rk_le (fun A => (h A).2) A)

theorem kill {U : Type} {y : U → EV μ} {A : Set U} (h : finrank ℝ (Submodule.span ℝ (y '' A)) < μ) : ∃ z : EV μ, z ≠ 0 ∧ ∀ a ∈ A, z ⬝ᵥ y a = 0 := by
  have lt : Submodule.span ℝ (y '' A) < ⊤ := lt_top_iff_ne_top.2 fun e => by
    rw [e, finrank_top] at h; simp at h
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  refine ⟨dv f, fun e => f0 (LinearMap.ext fun x => by rw [← dv_dot, e]; simp), fun a ha => ?_⟩
  rw [dv_dot]; exact hf (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem vd_ne {z : EV μ} (hz : z ≠ 0) : vd z ≠ 0 := fun e => hz (by
  ext i; have := LinearMap.congr_fun e (Pi.single i 1); simpa [vd_apply] using this)

theorem rk_of_kill {U : Type} {y : U → EV μ} {A : Set U} {z : EV μ} (hz : z ≠ 0) (h : ∀ a ∈ A, z ⬝ᵥ y a = 0) : finrank ℝ (Submodule.span ℝ (y '' A)) < μ := by
  have le : Submodule.span ℝ (y '' A) ≤ LinearMap.ker (vd z) := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  have ne : LinearMap.ker (vd z) ≠ ⊤ := fun e => vd_ne hz (LinearMap.ker_eq_top.1 e)
  have := (Submodule.finrank_mono le).trans_lt (Submodule.finrank_lt ne)
  simpa using this

theorem rk_insert {U : Type} (y : U → EV μ) (A : Set U) (a : U) : finrank ℝ (Submodule.span ℝ (y '' (insert a A))) ≤ finrank ℝ (Submodule.span ℝ (y '' A)) + 1 := by
  rw [Set.image_insert_eq, Submodule.span_insert]
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ y a) (Submodule.span ℝ (y '' A))
  have h2 : finrank ℝ (ℝ ∙ y a) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({y a} : Set (EV μ))
  omega

theorem span2 (D s t : EV μ) (h : ∀ y : EV μ, s ⬝ᵥ y = 0 → t ⬝ᵥ y = 0 → D ⬝ᵥ y = 0) : ∃ a b : ℝ, D = a • s + b • t := by
  have m : vd D ∈ Submodule.span ℝ (Set.range ![vd s, vd t]) := mem_span_of_iInf_ker_le_ker fun y hy => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    exact h y (hy 0) (hy 1)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at m
  obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 m
  refine ⟨a, b, ?_⟩
  ext i
  have := LinearMap.congr_fun e (Pi.single i 1)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, vd_apply, dotProduct_single, mul_one] at this
  exact this.symm

theorem span1 (D s : EV μ) (h : ∀ y : EV μ, s ⬝ᵥ y = 0 → D ⬝ᵥ y = 0) : ∃ a : ℝ, D = a • s := by
  obtain ⟨a, b, e⟩ := span2 D s s fun y hy _ => h y hy
  exact ⟨a + b, by rw [e, add_smul]⟩

theorem dot_at {X : Type} [TopologicalSpace X] {x0 : X} {a b : X → EV μ} (ha : ContinuousAt a x0) (hb : ContinuousAt b x0) : ContinuousAt (fun x => a x ⬝ᵥ b x) x0 := by
  have c : Continuous fun p : EV μ × EV μ => p.1 ⬝ᵥ p.2 := by unfold dotProduct; fun_prop
  exact c.continuousAt.comp (f := fun x => (a x, b x)) (ha.prodMk hb)

/-! ## The further vector of a form -/
/-- G moved along o to the hyperplane P = 0 -/
noncomputable def gA (o P G : EV μ) : EV μ := G - (P ⬝ᵥ G / P ⬝ᵥ o) • o

theorem gA_zero {o P : EV μ} (h : P ⬝ᵥ o ≠ 0) (G : EV μ) : P ⬝ᵥ gA o P G = 0 := by
  unfold gA; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

theorem gA_add (o P G D : EV μ) (t : ℝ) : gA o P (G + t • D) = gA o P G + t • gA o P D := by
  unfold gA
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, smul_sub, smul_smul, add_div, add_smul, mul_div_assoc]
  abel

theorem gA_ker {o P D : EV μ} (h : P ⬝ᵥ D = 0) : gA o P D = D := by unfold gA; rw [h, zero_div, zero_smul, sub_zero]

theorem gA_at {X : Type} [TopologicalSpace X] {x0 : X} {o : EV μ} {P G : X → EV μ} (hP : ContinuousAt P x0) (hG : ContinuousAt G x0) (h : P x0 ⬝ᵥ o ≠ 0) : ContinuousAt (fun x => gA o (P x) (G x)) x0 :=
  hG.sub (((dot_at hP hG).div (dot_at hP continuousAt_const) h).smul continuousAt_const)

end PT4.Dm.W
