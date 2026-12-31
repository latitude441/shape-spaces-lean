/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.LinkedCaps.Defs
public import Library.LinkedCaps.Planes
public import Library.LinkedCaps.Centre
public import Library.LinkedCaps.Levels
public import Library.LinkedCaps.Points
public import Library.Caps.Kernel
public import Library.Caps.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Let s be an automorphism of the face lattice. The model is projectively unique (`hpu`), so s is induced by a linear map g of R^5. The two planes of the polygons span the 3-dimensional subspaces x2 = x3 = 0 and x0 = x1 = 0. The image of the first one contains the n vectors s(v_i). Two independent forms A, B vanish on it. If both vanish on the first subspace, then the image is this subspace, and the only vertices in it are the v_i; the same for the second one. Otherwise at most two v_i, at most two u_j (three points of a circle are not on a line) and fewer than n - 4 caps lie in the image (`Few`): fewer than n vertices, a contradiction. So s permutes the polygon vertices and keeps or exchanges the two polygons (`frame`). A valid cell (i+1, r) gives a face with exactly two vertices v_i, v_(i+1) of the first polygon, so neighbours go to neighbours: a form A cos + B sin + C that is >= 0 at the n points of the circle and 0 at exactly two of them has neighbours as zeros (`adj`). So s acts on each polygon as i -> e i + c with e = 1 or -1. A form that is >= 0 at all vertices and whose zeros among the polygon vertices are the four vertices of the cell (t,r) is a positive multiple of the form T(t,r) (`form_unique`), which is negative at a cap over this cell. So (t,r) is valid exactly if such a form exists (`valid_iff`), and s carries valid cells to valid cells in both directions. If s fixes all polygon vertices, then it keeps the forms of the valid cells at a cap up to a factor, and these determine the cap (`rigid`).

Notes on the statements. `combAut v` is the group of ALL permutations s of the vertices with PU6.IsCombIso v v s, that is: Z is the vertex set of a face if and only if s(Z) is.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Group: aut

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

set_option linter.unusedSectionVars false

namespace PT4.Grp

open PT4.Cap hiding Side

open PT4.Lnk (Th pr)

open PT4.Cap.Ker (circle3 VE_sign UE_sign sin_half_ne)

/-! ## 1. The group of combinatorial automorphisms -/
/-- all automorphisms of the face lattice, as permutations of the vertices -/
def combAut {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | PU6.IsCombIso v v σ}
  one_mem' := fun Z => by simp
  mul_mem' := by
    intro a b ha hb Z
    have ha' : PU6.IsCombIso v v a := ha
    have hb' : PU6.IsCombIso v v b := hb
    have e : ((a * b : Equiv.Perm ι) : ι → ι) '' Z = a '' (b '' Z) := by rw [Equiv.Perm.coe_mul, Set.image_comp]
    rw [e]
    exact (hb' Z).trans (ha' _)
  inv_mem' := by
    intro a ha Z
    have ha' : PU6.IsCombIso v v a := ha
    have h := ha' ((a⁻¹ : Equiv.Perm ι) '' Z)
    have e : a '' ((a⁻¹ : Equiv.Perm ι) '' Z) = Z := by
      rw [← Set.image_comp, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Set.image_id]
    rw [e] at h
    exact h.symm

end PT4.Grp
