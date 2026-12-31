/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.ExplicitFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Small steps are explicit steps; the theorem in the words of the text.
N = L D U with L, U products of three matrices 1 + c E_ij, and D the quotients of the leading minors; all entries are in the class. Then `sys_fac`, `sysIff`, `frame_ex`, `facetPair`.

Notes on the statements. A null-homotopy of M to a constant K that is cut into finitely many small steps has exactly the form K N_1 .. N_m; that such a cut exists over a set S that is not compact is NOT proved here. No cited theorem.

=== STATEMENTS
* eprod_lu : Small steps are explicit steps; the theorem in the words of the text.
-/

/-! # Two facets joint: step lists

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp

variable {S : Type} {F : Set (S → ℝ)}

theorem EProd.mul {M N : S → Matrix (Fin 3) (Fin 3) ℝ} (hM : EProd F M) (hN : EProd F N) : EProd F fun y => M y * N y := by
  induction hN with
  | one => simpa using hM
  | con K ka kd _ ih => simpa only [Matrix.mul_assoc] using ih.con K ka kd
  | dia t tr t0 _ ih => simpa only [Matrix.mul_assoc] using ih.dia t tr t0
  | ele i j ij f fr _ ih => simpa only [Matrix.mul_assoc] using ih.ele i j ij f fr

/-- the three leading minors are positive -/
def LMin (N : Matrix (Fin 3) (Fin 3) ℝ) : Prop := 0 < N 0 0 ∧ 0 < N 0 0 * N 1 1 - N 0 1 * N 1 0 ∧ 0 < N.det

/-- one step: a matrix in the class with positive leading minors (for example each matrix near 1) is a finite product of explicit steps -/
theorem eprod_lu (hF : FunCls F) {N : S → Matrix (Fin 3) (Fin 3) ℝ} (Nr : ∀ i j, (fun y => N y i j) ∈ F) (h : ∀ y, LMin (N y)) : EProd F N := by
  have m2 : ∀ (i j k l i' j' k' l' : Fin 3), (fun y => N y i j * N y k l - N y i' j' * N y k' l') ∈ F := fun i j k l i' j' k' l' => cls_sub hF (hF.mul _ (Nr i j) _ (Nr k l)) (hF.mul _ (Nr i' j') _ (Nr k' l'))
  have dv1 : ∀ {f : S → ℝ}, f ∈ F → (fun y => f y * (N y 0 0)⁻¹) ∈ F := fun hf => hF.mul _ hf _ (hF.inv _ (Nr 0 0) fun y => (h y).1.ne')
  have dv2 : ∀ {f : S → ℝ}, f ∈ F → (fun y => f y * (N y 0 0 * N y 1 1 - N y 0 1 * N y 1 0)⁻¹) ∈ F := fun hf => hF.mul _ hf _ (hF.inv _ (m2 0 0 1 1 0 1 1 0) fun y => (h y).2.1.ne')
  have P := ((((((EProd.one (F := F)).ele 1 0 (by decide) _ (dv1 (Nr 1 0))).ele 2 0 (by decide) _ (dv1 (Nr 2 0))).ele 2 1 (by decide) _ (dv2 (m2 0 0 2 1 0 1 2 0))).dia
    (fun y => ![N y 0 0, (N y 0 0 * N y 1 1 - N y 0 1 * N y 1 0) * (N y 0 0)⁻¹, (N y).det * (N y 0 0 * N y 1 1 - N y 0 1 * N y 1 0)⁻¹])
    (fun i => by fin_cases i; exacts [Nr 0 0, dv1 (m2 0 0 1 1 0 1 1 0), dv2 (cls_det hF Nr)])
    (fun y i => by fin_cases i; exacts [(h y).1, mul_pos (h y).2.1 (inv_pos.2 (h y).1), mul_pos (h y).2.2 (inv_pos.2 (h y).2.1)])).ele 1 2 (by decide) _ (dv2 (m2 0 0 1 2 0 2 1 0))).ele 0 2 (by decide) _ (dv1 (Nr 0 2)) |>.ele 0 1 (by decide) _ (dv1 (Nr 0 1))
  convert P using 1
  funext y
  obtain ⟨h1, h2, -⟩ := h y
  have h1 := h1.ne'; have h2 := h2.ne'
  have h3 := mul_inv_cancel₀ h2
  have T : ∀ (i j : Fin 3) (c : ℝ), transvection i j c = Matrix.of fun a b => (if a = b then 1 else 0) + if i = a ∧ j = b then c else 0 := fun i j c => by
    ext a b; simp [transvection, Matrix.single, Matrix.one_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.det_fin_three] <;> field_simp <;>
    first | done | ring1 | linear_combination (-(N y 1 2 * N y 0 0 - N y 1 0 * N y 0 2)) * h3

end PT4.Jl
