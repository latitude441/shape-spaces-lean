/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoFacetsJointAnyDim.OnlyIf
public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.If
public import Library.TwoFacetsJoint.Rigid
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoFacetsJoint.FrameMapDefs
public import Library.FacesAnyDim.FamilySum
public import Library.FacesAnyDim.Block
public import Library.FacesAnyDim.Glue
public import Library.TwoPolygonsJointAll.OnlyIf
public import Library.FacetsJointOnlyIf.Defs
public import Library.FacetsJointOnlyIf.FrameNull
public import Library.FacetsJointOnlyIf.Tokens
public import Library.FacetsJointOnlyIf.WhichLists
public import Library.TwoFacetsJoint.CornerChange
public import Library.TwoFacetsJoint.FullTurn
public import Library.FacetsJointOnlyIf.Sphere
public import Library.FacetsJointCompact.AllChoices
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointOnlyIf.Pairs
public import Library.MarkedMixCompact.TwoPolygons

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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
