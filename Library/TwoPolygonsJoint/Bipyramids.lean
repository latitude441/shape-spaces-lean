/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Layerparts
public import Library.TwoPolygonsJoint.Defs
public import Library.Restrict.Main
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Chains of bipyramids in a class of functions.
`DF F f`: cosine and sine of f / 2^m are in the class F for all m; it is closed under sum, difference and halves. `LF F t`: cosine and sine of the angles are in F, and the gaps are DF; so the vertices of the polygon and the factor 1 / cos(gap/2) are in F. If all angles move in one direction by less than a gap (`Fw`), the lists have no common member and one cyclic order. The heights `ht` are products of the outer radii Rd >= 1 of the later polygons, so that p_i h_(i+1) < p_(i+1) h_i, and Lemma 10 applies.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: bipyramids

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology Real

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.GConv

section cls

variable {S : Type} {F : Set (S → ℝ)}

theorem mem_congr {f g : S → ℝ} (h : f ∈ F) (e : ∀ y, f y = g y) : g ∈ F := by rwa [← show f = g from funext e]

theorem cls_sum (h : FunCls F) {ι : Type} (s : Finset ι) (f : ι → S → ℝ) (hf : ∀ i ∈ s, f i ∈ F) : (fun y => ∑ i ∈ s, f i y) ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.con 0 isAlgebraic_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h.add _ (hf a (Finset.mem_insert_self _ _)) _ (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem cls_prod (h : FunCls F) {ι : Type} (s : Finset ι) (f : ι → S → ℝ) (hf : ∀ i ∈ s, f i ∈ F) : (fun y => ∏ i ∈ s, f i y) ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.con 1 isAlgebraic_one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact h.mul _ (hf a (Finset.mem_insert_self _ _)) _ (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem cls_neg (h : FunCls F) {f : S → ℝ} (hf : f ∈ F) : (fun y => - f y) ∈ F :=
  mem_congr (h.mul _ (h.con (-1) (isAlgebraic_one.neg)) _ hf) fun y => by ring

theorem cls_sub (h : FunCls F) {f g : S → ℝ} (hf : f ∈ F) (hg : g ∈ F) : (fun y => f y - g y) ∈ F :=
  mem_congr (h.add _ hf _ (cls_neg h hg)) fun y => by ring

end cls

end PT4.Jl
