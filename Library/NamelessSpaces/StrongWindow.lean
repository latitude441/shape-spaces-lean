/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockSteps
public import Library.FacetFamilyDim.Main
public import Library.FacetFamilyDim.Facts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The number of the linking cap with the name (p, e), p = 0, .., r - 1 and e one of two values, is 2p + 1 or 2p + 2. The quotient and the residue of the number minus 1 by 2 give back p and e.

=== STATEMENTS
* jn_bd : The number of a linking cap is at least 1 and at most 2r.
* jn_inj : Different linking caps have different numbers.
-/

/-! # Nameless spaces: strong window

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fdm.W.Big

open PT4.Dm PT4.Dm.W PT4.Fdm.W

open PT4.Dim (F5 FF Ix)

open PT4.Fm (IsRat)

variable {r : ℕ}

/-- the number j, 1 ≤ j ≤ 2 r, of a linking cap -/
def jn (p : Fin r × Bool) : ℕ := 2 * p.1 + (if p.2 then 2 else 1)

theorem jn_bd (p : Fin r × Bool) : 1 ≤ jn p ∧ jn p ≤ 2 * r := by have := p.1.2; unfold jn; split_ifs <;> omega

theorem jn_inj : Function.Injective (jn (r := r)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only [jn] at e
  have : b = b' := by cases b <;> cases b' <;> simp at e ⊢ <;> omega
  subst this
  have : (a : ℕ) = a' := by omega
  rw [Fin.ext this]

end PT4.Fdm.W.Big
