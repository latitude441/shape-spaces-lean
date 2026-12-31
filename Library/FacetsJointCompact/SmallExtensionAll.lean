/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallExtension
public import Library.FacetsJointCompact.OneStepSlab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`growOf_layer : GrowOf`: the proposition from `grow_of`. `smallExt_all : SmallExt`.

`SmallExt` WITHOUT A HYPOTHESIS.
`SlabM` and `SlabP` for the continuous functions are the same words.

Notes on the statements. Both propositions are those with no change. No cited theorem.

=== STATEMENTS
* growOf_layer, smallExt_all : `SmallExt` WITHOUT A HYPOTHESIS. `growOf_layer : GrowOf`: the proposition from `grow_of`. `smallExt_all : SmallExt`.
-/

/-! # Facets joint compact: small extension all

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

theorem growOf_layer : GrowOf := fun S _ V V' φ a D D' hφ ha a0 h1 h2 H => grow_of (cnF S) hφ ha a0 h1 h2 H

/-- **`SmallExt` HOLDS** -/
theorem smallExt_all : SmallExt := smallExt growOf_layer

end PT4.Jq
