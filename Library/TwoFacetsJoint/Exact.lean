/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FacetNull
public import Library.TwoFacetsJoint.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THEOREM 1 FOR TWO MARKED FACETS: `facetIffS` (every S), `facetIffC` (S compact).

`facetNull` is the hypothesis of the two reductions.
Its theorems on more than two facets are not in Lean here. The statement in Lean differs at one place: for a set S that is not compact the homotopy has entries with semialgebraic graphs; the text says only "homotopic to one constant map". The Lean proof follows the text in the large (small steps and slabs for the half "if", flags for the half "only if"), with own proofs of the steps: the number of small steps is bounded without a cell decomposition; three edges at a vertex take the place of a flag of the marked facet; all homotopies in the half "only if" are formulas in regular functions with sums, products, inverses and square roots.

Notes on the statements. All definitions are imported and not changed. No hypothesis and no cited theorem is left.

=== STATEMENTS
* facetIffS, facetIffC : THEOREM 1 FOR TWO MARKED FACETS: `facetIffS` (every S), `facetIffC` (S compact).
-/

/-! # Two facets joint: exact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jk

/-- **THEOREM 1 (TWO MARKED FACETS), EVERY S** -/
theorem facetIffS : PT4.Jf.FacetIffS := PT4.Jf.facetIffS_of facetNull

/-- **THEOREM 1 (TWO MARKED FACETS), S COMPACT, CONTINUOUS HOMOTOPIES** -/
theorem facetIffC : PT4.Jf.FacetIffC := PT4.Jf.facetIffC_of facetNull

end PT4.Jk
