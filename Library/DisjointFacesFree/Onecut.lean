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
import Library.TwoFacetsJoint.GeneralCut

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A chain of cuts with constant signs.

Nu = 1 + la^2 + sum (1 + b^2) / (sum over T_i) over the vertices and marked vectors where the sum over T_i is not 0. So the sign of C_i at a vertex is + if the sum over T_i is > 0, and the sign of b_i else: constant in y. No vertex is on the hyperplane. If no vertex is on the negative side, nothing changes. Else `cut_pol`: the new vertices are the points of the edges with two signs; edges are read off from the table. A marked vector is in the cone and is >= 0, so there is a positive vertex. `St.fin` (by `fc_tab`): a form that is >= 0 on the cone is a sum of facet forms with factors >= 0, so its zero set is an intersection of facets. `sm_cut`: a new vertex on the edge (p, q) has the tight forms common to p and q and the new form h; a relation between them gives, at p, the factor 0 for h, as h(p) is not 0; the rest is a relation at p.

Notes on the statements. S any non-empty basic set. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Disjoint faces free: onecut

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Noc

open PT4.Ari PT4.Dm

open PT4.Jl (Eg eu cut_pol eu_dot eu_lam tb)

open PT4.Fp (Reg)

open PT4.Dma.C1 (Fc)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {I M : Type}

/-! ## The face list -/
theorem fc_tab {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m} (P : Pol x l) (Z : Set V) : Fc x Z ↔ ∃ F : Set Φ, Z = {v | ∀ f ∈ F, l f ⬝ᵥ x v = 0} := by
  classical
  constructor
  · rintro ⟨q, a, b⟩
    have nn : ∀ v, 0 ≤ x v ⬝ᵥ q := fun v => by
      rw [dotProduct_comm]
      by_cases h : v ∈ Z
      · exact (a v h).ge
      · exact (b v h).le
    obtain ⟨c, c0, hc⟩ := (PT4.Jl.Pol.sw P).comp q nn
    have e : ∀ v, q ⬝ᵥ x v = ∑ f, c f * (l f ⬝ᵥ x v) := fun v => by rw [hc, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]
    refine ⟨{f | c f ≠ 0}, Set.ext fun v => ⟨fun h f hf => ?_, fun h => ?_⟩⟩
    · have := a v h
      rw [e] at this
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (P.nn f v)).1 this f (Finset.mem_univ f))).resolve_left hf
    · by_contra q'
      refine (b v q').ne' ((e v).trans (Finset.sum_eq_zero fun f _ => ?_))
      by_cases k : c f = 0
      · rw [k, zero_mul]
      · rw [h f k, mul_zero]
  · rintro ⟨F, rfl⟩
    have e : ∀ v, (∑ f, if f ∈ F then l f else 0) ⬝ᵥ x v = ∑ f, if f ∈ F then l f ⬝ᵥ x v else 0 := fun v => by
      rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
    have nn : ∀ v, ∀ f ∈ Finset.univ, 0 ≤ if f ∈ F then l f ⬝ᵥ x v else 0 := fun v f _ => by split_ifs; exacts [P.nn f v, le_rfl]
    refine ⟨∑ f, if f ∈ F then l f else 0, fun v hv => (e v).trans (Finset.sum_eq_zero fun f _ => ?_), fun v hv => (e v).symm ▸ lt_of_le_of_ne (Finset.sum_nonneg (nn v)) fun h => hv fun f hf => ?_⟩
    · split_ifs with q; exacts [hv f q, rfl]
    · have := (Finset.sum_eq_zero_iff_of_nonneg (nn v)).1 h.symm f (Finset.mem_univ f)
      rwa [ite_eq_left hf] at this

end PT4.Noc
