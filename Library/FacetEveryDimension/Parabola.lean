/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Cap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE NUMBERS OF THE CAPS EXIST, and the order of the columns does not depend on the heights.
Two different columns are always in the same order (`cval_or`): an integer against a number in (u, u + 1/2); numbers of two pins with |u - u'| >= 3; two caps of one pin, because the root is <= rho/4; two columns of one cap, because the numbers under the roots differ by an integer /= 0 that does not depend on the height. So the enumeration in increasing order for one choice of heights serves all choices. The numbers B, rho, ka, M, hh are chosen in this order.

Notes on the statements. No cited theorem.

=== STATEMENTS
* enum : An injective function on a finite type is increasing in a suitable enumeration
-/

/-! # Facet every dimension: parabola

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

open PT4.Red (T)

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp slp_sum lnk)

/-- an injective function on a finite type is increasing in a suitable enumeration -/
theorem enum {X : Type} [Fintype X] (K : X → ℝ) (hK : Function.Injective K) : ∃ e : Fin (Fintype.card X) ≃ X, StrictMono fun t => K (e t) := by
  let _ : LinearOrder X := LinearOrder.lift' K hK
  let e : Fin (Fintype.card X) ≃o X := Fintype.orderIsoFinOfCardEq X rfl
  exact ⟨e.toEquiv, fun a b h => (e.strictMono h : e a < e b)⟩

end PT4.Dm.W
