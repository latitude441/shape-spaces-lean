/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryNoMirror.Defs
public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Library.Universal.Main
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp
public import Library.Restrict.Main
public import Library.RestrictNoNames.Wide
public import Library.RestrictNoNames.Same
public import Library.RestrictNoNames.Sym
public import Library.RestrictNoNames.Free

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The statement "universality with symmetry" for the trivial group, and the reduction of the finite case to the basic case.
(1) Let S be basic, and let the marks have basic coordinates p_j with further coordinates e_j. The set S' of all points (y, (e_j y, p_j y)_j) is basic: it is the set of the points whose part (y, e_j, p_j) is in the graph number j for each j, and whose part y is in S (finite intersections and changes of variables keep "basic"). S -> S' is a homeomorphism, and the polygons are coordinates on S', so they are regular. Apply the engine to S'. Aut(v) has one element by NoSym, so Aut(v) = G. The regular section W gives (d).
(2) A finite set is homeomorphic to the set of the points 0, .., k - 1 of the line, which is basic; so is the graph of each map of it to itself. An equivariant homeomorphism carries `SymPoly` over. So `Second -> First`.

Notes on the statements. `third_triv` is the statement `Third` with the hypothesis that G has one element (then the marks need no further condition). No reflection occurs then.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Symmetry no mirror: trivial

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial

namespace PT4.Equi

open PU6 (IsPolytope IsCombIso IsProjIso)

/-! ## 1. Basic sets -/
theorem Basic.pull {ν μ : Type} {S : Set (ν → ℝ)} (h : Basic S) (f : ν → μ) : Basic {x : μ → ℝ | (fun n => x (f n)) ∈ S} := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  have e : ∀ (x : μ → ℝ) (q : MvPolynomial ν ℚ), aeval x (rename f q) = aeval (fun n => x (f n)) q := fun x q => by rw [aeval_rename]; rfl
  refine ⟨E.image (rename f), P.image (rename f), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.forall_mem_image, e]

theorem Basic.inter {ν : Type} {S T : Set (ν → ℝ)} (h : Basic S) (h' : Basic T) : Basic (S ∩ T) := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  obtain ⟨E', P', rfl⟩ := h'
  refine ⟨E ∪ E', P ∪ P', ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

theorem Basic.iInter {ν J : Type} [Finite J] {S : J → Set (ν → ℝ)} (h : ∀ j, Basic (S j)) : Basic {x | ∀ j, x ∈ S j} := by
  classical
  have := Fintype.ofFinite J
  choose E P e using h
  refine ⟨Finset.univ.biUnion E, Finset.univ.biUnion P, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
  constructor
  · intro h
    have h' := fun j => (e j ▸ h j : x ∈ {x | _})
    exact ⟨fun f j hf => (h' j).1 f hf, fun f j hf => (h' j).2 f hf⟩
  · intro h j
    rw [e j]
    exact ⟨fun f hf => h.1 f j hf, fun f hf => h.2 f j hf⟩

end PT4.Equi
