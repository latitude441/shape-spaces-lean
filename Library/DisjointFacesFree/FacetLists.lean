/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.TwoFacetsJointAnyDim.Definitions
import Library.TwoPolygonsJointAll.CompactSteps
import Library.TwoFacetsJointAnyDim.OnlyIf
import Library.TwoFacetsJoint.NullToSteps
import Library.TwoFacetsJoint.If
import Library.TwoFacetsJoint.Rigid
import Library.TwoPolygonsJointAll.SmallSteps
import Library.TwoPolygonsJointAll.Approximation
import Library.TwoPolygonsJointAll.Models
import Library.TwoFacetsJoint.FrameMapDefs
import Library.FacesAnyDim.FamilySum
import Library.FacesAnyDim.Block
import Library.FacesAnyDim.Glue
import Library.TwoPolygonsJointAll.OnlyIf
import Library.FacetsJointOnlyIf.Defs
import Library.FacetsJointOnlyIf.FrameNull
import Library.FacetsJointOnlyIf.Tokens
import Library.FacetsJointOnlyIf.WhichLists
import Library.TwoFacetsJoint.CornerChange
import Library.TwoFacetsJoint.FullTurn
import Library.FacetsJointOnlyIf.Sphere
import Library.FacetsJointCompact.AllChoices
import Library.TwoPolygonsJoint.RegularVertices
import Library.FacetsJointCompact.Exact
import Library.FacetsJointOnlyIf.Pairs
import Library.MarkedMixCompact.TwoPolygons

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

From a marked face to a marked facet, and from flags to corners.

Notes on the statements. No cited theorem.

=== STATEMENTS
* tri_li : From a marked face to a marked facet, and from flags to corners. DEFINITIONS: The added vertices have the names k in `Xt D a`, the numbers k <= D with k > a. `cx u`: the corner of the longer list: u_0, .., u_a, then the added vertices in their order. `Lx L`: a set of the longer list is a face exactly if its part in the old list is one. `tx t`: the flag t continued by the added vertices one by one. `Crn t u`: u_k is in t_k and in no earlier member.
-/

/-! # Disjoint faces free: facet lists

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Noc

open PT4.Ari PT4.Dm PT4.Dma.C1

variable {D a : ℕ}

/-! ## Vectors in the relative insides of the members of a flag -/
theorem tri_li {n m : ℕ} {x : Fin m → EV n} {q : Fin m → EV n} (h0 : ∀ i j, j < i → q i ⬝ᵥ x j = 0) (h1 : ∀ i, q i ⬝ᵥ x i ≠ 0) : LinearIndependent ℝ x := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have key : ∀ k : ℕ, ∀ i : Fin m, m ≤ i.1 + k → c i = 0 := fun k => by
    induction k with
    | zero => intro i hi; exact absurd i.2 (by omega)
    | succ k ih =>
      intro i hi
      have h := congrArg (q i ⬝ᵥ ·) hc
      simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h] at h
      · exact (mul_eq_zero.1 h).resolve_right (h1 i)
      · rcases lt_or_gt_of_ne hj with q | q
        · rw [h0 i j q, mul_zero]
        · rw [ih j (by have : i.1 < j.1 := q; omega), zero_mul]
  exact fun i => key m i (by omega)

end PT4.Noc
