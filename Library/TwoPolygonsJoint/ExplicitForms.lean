/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.PolygonPath

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

R6 (Lemma 8), EXPLICIT FORMS.
At each point there is such a form, because a marked face is a face. Let U be the plane orthogonal to the second face, v_i the projection of g_i to U; it is a rational function by the Gram matrix of three vertices. Take the v_i one after the other: z is positive on v_1, ..., v_(i-1); put w = v_i and z' = z + (t/|w|^2) w. We need t > L = -z.w and |w|^2 z.v_j > t B_j with B_j = -w.v_j. If L > 0 and B_j > 0, then P_j = |w|^2 z.v_j - L B_j > 0, because U is a plane and one form is positive on z, w, v_j. With Q_j = -(L + B_j) the function P + Q + sqrt(P^2 + Q^2) is positive, and at most 2 P for Q < 0 (`ee_pos`, `ee_le`). So an explicit e > 0 is small enough, and t = (L + sqrt(L^2 + 4 e^2))/2 serves.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: explicit forms

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.GConv PT4.Dm

open PT4Fin (Eh hom)

theorem cls_det {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {ι : Type} [Fintype ι] [DecidableEq ι] {M : S → Matrix ι ι ℝ} (h : ∀ i j, (fun y => M y i j) ∈ F) : (fun y => (M y).det) ∈ F := by
  simp only [Matrix.det_apply]
  refine cls_sum hF _ _ fun σ _ => ?_
  have a := cls_prod hF Finset.univ (fun i y => M y (σ i) i) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with q | q
  · exact mem_congr a fun y => by rw [q, one_smul]
  · exact mem_congr (cls_neg hF a) fun y => by rw [q]; simp

theorem cls_dot {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {ι : Type} [Fintype ι] {u v : S → ι → ℝ} (h : ∀ a, (fun y => u y a) ∈ F) (h' : ∀ a, (fun y => v y a) ∈ F) : (fun y => u y ⬝ᵥ v y) ∈ F :=
  cls_sum hF _ _ fun a _ => hF.mul _ (h a) _ (h' a)

theorem cls_adj {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {ι : Type} [Fintype ι] [DecidableEq ι] {M : S → Matrix ι ι ℝ} (h : ∀ i j, (fun y => M y i j) ∈ F) (i j) : (fun y => (M y).adjugate i j) ∈ F := by
  simp only [Matrix.adjugate_apply]
  refine cls_det hF fun a b => ?_
  by_cases q : a = j
  · subst q
    simp only [Matrix.updateRow_self]
    by_cases q' : b = i
    · exact mem_congr (hF.con 1 isAlgebraic_one) fun y => by rw [q', Pi.single_eq_same]
    · exact mem_congr (hF.con 0 isAlgebraic_zero) fun y => by rw [Pi.single_eq_of_ne q']
  · exact mem_congr (h a b) fun y => by rw [Matrix.updateRow_ne q]

end PT4.Jl
