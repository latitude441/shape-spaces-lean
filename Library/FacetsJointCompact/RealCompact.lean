/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs
public import Library.FacetsJointCompact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

RealC IS PROVED, and the end proof with the seven lemmas that are left.
RealC is ExtRealK with the hypotheses in another order. Then ifC_of.

Notes on the statements. `realC` has the type RealC with no change. `ifC_of7` has the seven other lemmas as hypotheses; it does not prove IfC.

=== STATEMENTS
* realC : RealC IS PROVED, and the end proof with the seven lemmas that are left.
-/

/-! # Facets joint compact: real compact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jq

open PT4.Jp

theorem realC : RealC := fun s _ E H ne co J _ V _ L g l J2 gr fac X => extRealK s E H ne co J J2 V L g l gr fac X

end PT4.Jq
