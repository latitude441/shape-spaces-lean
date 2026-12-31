/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

WHAT FOLLOWS WHEN EQUIVALENT REALIZATIONS WITHOUT NAMES ARE EQUIVALENT WITH NAMES. `NamesFree v`: for all realizations w, w' of v, if ANY matching of the vertices is a projective equivalence of w and w', then w and w' are in one class with names. Then the classes with names and without names are the same space (`free0`, a homeomorphism that sends the class of w to the class of w), every automorphism of the face lattice acts trivially on the classes, and each polytope with this face lattice, with any names of its vertices and any isomorphism of the lattices, has one point.
The two equivalence relations on the realizations are equal, so the quotients are equal, also as spaces. If s is an automorphism of the face lattice and w a realization, then w' = w o s is a realization, and s^-1 is a matching that is a projective equivalence (the identity map) of w' and w. For other names, rename by an isomorphism of the lattices; two choices give realizations that are equivalent by a matching.

Notes on the statements. `Cls0` gets the quotient topology here, as `Cls` has it there.

=== STATEMENTS
* cl0, NamesFree, free0, of_noSym : The topology of the classes without names is defined here as the quotient topology of the space of realizations. A type v is called names free (`NamesFree`) if any two realizations of v that are projectively equivalent by some bijection of the vertices are in one class with names. If v is names free, then: there is a homeomorphism from the classes without names to the classes with names that carries the class of w to the class of w (`free0`); each automorphism of the face lattice carries each realization to one in the same class with names; for each polytope u whose face lattice is isomorphic to that of v there is exactly one class with names that has a member projectively equivalent to u by some bijection. If the face lattice of v has no automorphism besides the identity, then v is names free (`of_noSym`). All this holds in each dimension d.
-/

/-! # Restrict no names: free

An extract: this file holds only a part of the declarations of a larger file. -/

open PU6 (IsPolytope IsCombIso IsProjIso ProjEquiv CombEquiv)

namespace PT4.G

instance {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : TopologicalSpace (Cls0 v) := inferInstanceAs (TopologicalSpace (Quotient (setoid0 v)))

/-- the class without names -/
def cl0 {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : Cls0 v := Quotient.mk (setoid0 v) w

/-- equivalent by any matching of the vertices is equivalent with names -/
def NamesFree {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∀ w w' : Real v, ProjEquiv w.1 w'.1 → cl w = cl w'

section

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

theorem cl0_eq {w w' : Real v} : cl0 w = cl0 w' ↔ ProjEquiv w.1 w'.1 := Quotient.eq (r := setoid0 v)

/-- THE CLASSES WITH NAMES AND WITHOUT NAMES ARE THE SAME SPACE -/
theorem NamesFree.free0 (h : NamesFree v) : ∃ F : Cls0 v ≃ₜ Cls v, ∀ w, F (cl0 w) = cl w := by
  have e : setoid0 v = setoid v := by
    ext w w'
    exact ⟨fun q => cl_eq.1 (h w w' q), fun q => ⟨_, q⟩⟩
  let f : Cls0 v → Cls v := Quotient.lift (s := setoid0 v) (fun w => cl w) h
  let g : Cls v → Cls0 v := Quotient.lift (s := setoid v) (fun w => cl0 w) fun w w' q => cl0_eq.2 ⟨_, q⟩
  refine ⟨⟨⟨f, g, fun c => ?_, fun c => ?_⟩, ?_, ?_⟩, fun w => rfl⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c; rfl
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c; rfl
  · exact continuous_quot_lift _ continuous_quot_mk
  · exact continuous_quot_lift _ continuous_quot_mk

/-- a polytope type without symmetry is names free -/
theorem NamesFree.of_noSym (h : NoSym v) : NamesFree v := fun w w' ⟨σ, hσ⟩ => by
  have c : IsCombIso w.1 w'.1 σ := by
    obtain ⟨g, k, hg⟩ := hσ
    obtain ⟨g', k', hg'⟩ := proj_symm ⟨g, k, hg⟩
    have a : IsCombIso w.1 (fun x => w'.1 (σ x)) (Equiv.refl V) := proj_comb ⟨g, k, hg⟩
    intro Z
    rw [a Z, face_rename w'.1 σ]; simp
  have s := h σ (comb_trans (comb_trans w.2.2 c) (comb_symm w'.2.2))
  rw [s] at hσ
  exact cl_eq.2 hσ

end

end PT4.G
