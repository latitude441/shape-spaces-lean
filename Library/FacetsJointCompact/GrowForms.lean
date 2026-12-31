/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.OneStepSlab
public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma (G) of the hand road.
`grow_of` for the class of the continuous functions. The linear map is (t, v) -> (phi(v), v) + (t/a) e_0, because `Grow` asks lam(N) = 1 with lam = a (1, -phi).

Notes on the statements. No cited theorem.

=== STATEMENTS
* growOf : Lemma (G) of the hand road.
-/

/-! # Facets joint compact: grow forms

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.JqT

/-- **LEMMA (G)**, word for word -/
theorem growOf : PT4.Jq.GrowOf := fun S _ _ _ _ _ _ _ h1 ha a0 e1 e2 H => PT4.Jp.grow_of (PT4.Jl.cont_cls S) h1 ha a0 e1 e2 H

end PT4.JqT
