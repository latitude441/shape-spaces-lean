/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorNoncompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Let a linear bijection take each (1, w_i) to a positive multiple of (1, w'_i). Then it takes (1, w_(s(i))) to a positive multiple of (1, w'_(s(i))). So the change of names by a permutation s respects the classes, and an automorphism acts on the space of the classes.

=== STATEMENTS
* proj_ren : If a projective map takes w to w' and keeps the names, then for each permutation s of the names it takes the list i -> w_(s(i)) to the list i -> w'_(s(i)) and keeps the names.
-/

/-! # Polytopes: two mirrors

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.W10

export PT4.G (Real)

end PT4.W10

open Module

open Module

open Module

open Module

namespace PT4.W10

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom IsFacet)

open PT4.G (Real Cls cl base)

open PT4.MirC (Mirror)

section

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- the realization w o s -/
def ren {s : V ≃ V} (hs : IsCombIso v v s) (w : Real v) : Real v :=
  ⟨fun i => w.1 (s i), PT4.G.poly_rename w.2.1 s, fun Z => by
    rw [hs Z, w.2.2 (s '' Z), PT4.G.face_rename]; simp⟩

theorem proj_ren {w w' : V → Fin d → ℝ} (s : V ≃ V) (h : IsProjIso w w' (Equiv.refl V)) : IsProjIso (fun i => w (s i)) (fun i => w' (s i)) (Equiv.refl V) := by
  obtain ⟨g, k, hg⟩ := h
  exact ⟨g, fun i => k (s i), fun i => hg (s i)⟩

/-- the action on the classes -/
def act {s : V ≃ V} (hs : IsCombIso v v s) : Cls v → Cls v := Quotient.lift (fun w => cl (ren hs w)) fun _ _ h => PT4.G.cl_eq.2 (proj_ren s h)

end

end PT4.W10
