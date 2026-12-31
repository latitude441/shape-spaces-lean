/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Inwin
public import Library.FacetEveryType.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Let x(P,G) be the vectors of the window for the star P and the numbers G of the further vectors. (1) `li_const`: arbitrarily near (P0, G0) there is (P1', G1) such that the matroid of x(P' + c(P') tau, G) is constant near (P1', G1), and all open conditions hold; G1 may be taken rational, and the same holds for all P' near P1' with this G1.
(2) At P1 = P1' + c(P1') tau, `thin` gives: each extreme zero set at P1 keeps rank <= 4 for ALL P near P1; so by `lc` the lattice of x(P, G1) is the lattice at P1 for all P near P1. (3) So a finite algebraic list near P1 has one lattice, and `host_served` serves it. (4) `apart`, needed for `thin`: let n >= 0 on the window be 0 at the further vectors g_e and g_e', e /= e'. Put g_e = h_e + t_e e0, h_e on tau = 0, t_e > 0, and A = -P_e h_e, B = P_e h_e', C = P_e' h_e, D = -P_e' h_e', all > 0, AD < BC. For s = A/B the vector h_e + s h_e' is in the cone of the facet, so n is >= 0 there; and n(e0) > 0, so n(g_e) + s n(g_e') > 0, a contradiction.

Notes on the statements. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: windense

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

section

variable {I V : Type} [Fintype I] [Fintype V] {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} {y : V → E5} {P : I → E5} {G : I → Fin 3 → ℝ} {inc : V → I → Prop}

theorem some_e (S : Star (-tauv) P) : Nonempty I := by
  by_contra k
  have : IsEmpty I := not_nonempty_iff.1 k
  have := S.pt (Pi.single 1 1) (by simp [tauv]) fun e => isEmptyElim e
  have := congrFun this 1
  simp at this

end

end PT4.Pb
