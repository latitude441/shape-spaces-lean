/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

nfrM_lin: put l' = l o T^-1; then sigma' o T = sigma, each normalized vertex goes to its image, so M_j' = T M_j and A_j is the same. nfr_two: for m = 2 the point p^ is the midpoint of c_1, c_2, so c_2 - p^ = -(c_1 - p^), and A_2 = diag(-1, M) with M the frame map. This gives "NFr implies NFrM". Conversely let u be the first column of A in W_2 and n = |u|; u is not a positive multiple of e_1, so n > u_0. The matrix r(A)_(ik) = A_(ik) - b_k u_i, b_k = (u.A_k - n A_(0k)) / (n (n - u_0)), i, k = 1, 2, 3, is the lower block after the rotation that takes u to -n e_1. If r(A) z = 0 and x = sum z_k A_k, b = sum b_k z_k, then x = b u, so A (-b, z) = 0 and z = 0. The relation of the frames stays true for r(A), because sum u_i frm_i = 0.

Notes on the statements. Nothing is changed. J = Bool, false = the first facet, j0 = false.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facets joint compact: case two

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Mf

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf unitInterval

open PT4Fin (Eh hom)

section

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {S : Type}

theorem cls_sum {F : Set (S → ℝ)} (hF : FunCls F) {ι : Type} (t : Finset ι) (f : ι → S → ℝ) (h : ∀ i, f i ∈ F) : (fun y => ∑ i ∈ t, f i y) ∈ F := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hF.con 0 isAlgebraic_zero
  | insert a t ha ih => simp only [Finset.sum_insert ha]; exact hF.add _ (h a) _ ih

theorem nfrM_lin {j0 : J} {F : Set (S → ℝ)} (hF : FunCls F) {G : Set (I × S → ℝ)} {L : ∀ j, Set (Set (V j))} {g g' : S → ∀ j, V j → EV 5} (P R : S → Matrix (Fin 5) (Fin 5) ℝ) (hR : ∀ i k, (fun y => R y i k) ∈ F)
    (RP : ∀ y, R y * P y = 1) (k : S → ∀ j, V j → ℝ) (k0 : ∀ y j v, 0 < k y j v) (e : ∀ y j v, g' y j v = k y j v • (P y *ᵥ g y j v)) (h : NFrM j0 F G L g) : NFrM j0 F G L g' := by
  obtain ⟨l, a, b, c, d, B, B', A, h1, h2, h3, h4, h5⟩ := h
  have dt : ∀ y (q z : EV 5), (q ᵥ* R y) ⬝ᵥ (P y *ᵥ z) = q ⬝ᵥ z := fun y q z => by rw [dotProduct_mulVec, vecMul_vecMul, RP, vecMul_one]
  have sg : ∀ y, sgm (fun j => l j y ᵥ* R y) = sgm (fun j => l j y) ᵥ* R y := fun y => by
    unfold sgm; ext i; simp only [Finset.sum_apply, vecMul, sum_dotProduct]
  have nn : ∀ y j v, nr (sgm fun j => l j y ᵥ* R y) (g' y j) v = P y *ᵥ nr (sgm fun j => l j y) (g y j) v := fun y j v => by
    unfold nr; rw [sg, e, dotProduct_smul, dt, mulVec_smul, smul_smul, smul_eq_mul, mul_inv, mul_comm (k y j v)⁻¹, mul_assoc, inv_mul_cancel₀ (k0 y j v).ne', mul_one]
  have cc : ∀ y j, ctr (fun j => l j y ᵥ* R y) (g' y) j = P y *ᵥ ctr (fun j => l j y) (g y) j := fun y j => by
    unfold ctr; simp only [nn, mulVec_smul, mulVec_sum]
  have pp : ∀ y, pM (fun j => l j y ᵥ* R y) (g' y) = P y *ᵥ pM (fun j => l j y) (g y) := fun y => by
    unfold pM; simp only [cc, mulVec_smul, mulVec_sum]
  have mm : ∀ y j n, mM (fun j => l j y ᵥ* R y) (g' y) a b c d j n = P y *ᵥ mM (fun j => l j y) (g y) a b c d j n := fun y j n => by
    refine Fin.cases ?_ (fun n => ?_) n
    · show ctr _ _ j - pM _ _ = P y *ᵥ (ctr _ _ j - pM _ _); rw [cc, pp, mulVec_sub]
    · show frm _ _ _ _ _ _ n = P y *ᵥ frm _ _ _ _ _ _ n
      fin_cases n <;> simp [Jl.frm, nn, mulVec_sub]
  refine ⟨fun j y => l j y ᵥ* R y, a, b, c, d, B, B', A, fun j i => ?_, fun y => ⟨fun j v => ?_, fun i j ij v => ?_⟩, h3, fun y j n => ?_, h5⟩
  · exact cls_sum hF Finset.univ (fun m y => l j y m * R y m i) fun m => hF.mul _ (h1 j m) _ (hR m i)
  · rw [e, dotProduct_smul, dt, (h2 y).z, smul_zero]
  · rw [e, dotProduct_smul, dt]; exact mul_pos (k0 y j v) ((h2 y).p i j ij v)
  · rw [mm, h4]; simp only [mm, mulVec_sum, mulVec_smul]

end

end PT4.Mf
