/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.HostStrong

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: hosts of every large size with a large layout, (L2), in Section 4.1. This file contains one definition and no theorem.

A regular family of stars has hosts in the strong sense if there are one shape and one regular family of linear bijections such that, for all numbers N_1 and M_1 above a bound, the images of the list of the sides, the cube forms and the caps are vertex vectors of hosts for the family, with more than N_1 vertices, and such that a vertex on the facet h = 0 or on one of the facets p_e = 0 is a cap. The last clause is (L2). It is asked of all y.

=== STATEMENTS
* FServedO : The family of stars (h_y; p_(y,e)) over a basic set has hosts from the construction of the companion paper for all large sizes, with one shape, and only upper caps are on the facets given by h_y and by the p_(y,e).
-/

/-! # Nameless spaces: host own

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W.Big

open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls PT4.Fdm.W

open PT4.Dim (F5 FF Ix Base one)

open PT4.Arith (Ell)

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

open PT4.Pa (iv eqm iv_mul mul_iv box box1 box_nhds)

/-- `FServedS` WITH ONE MORE CLAUSE:
SOURCE. the facets of the host given by -h_v and by p in I_v belong to points at which all sides and all cube forms are positive.
FIDELITY. A vertex vector of the host is Γ_y w, w in the list `D.lst`; by (H1) they are then positive at the point of the facet. -/
def FServedO {r : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV (r + 5)) (p : Basic E H → I → EV (r + 5)) : Prop :=
  ∃ (KU : Type) (_ : Finite KU) (D : Shape r (Basic E H) KU) (Γ : Basic E H → FF r ≃ₗ[ℝ] EV (r + 5)), D.Ok ∧ RegMap E H Γ ∧
    ∀ N1 M1, D.L ≤ N1 → D.L ≤ M1 → ∃ _ : Fintype (Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU), N1 < Fintype.card (Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU) ∧
      (∀ y u, (h y ⬝ᵥ Γ y (D.lst N1 M1 y u) = 0 ∨ ∃ e, p y e ⬝ᵥ Γ y (D.lst N1 M1 y u) = 0) → ∃ k, u = .l k) ∧ Hosts E H h p fun y u => Γ y (D.lst N1 M1 y u)

end PT4.Fdm.W.Big
