/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The frame lemma with any number of rows and depths that depend on the state.
WORDS. A state is a list q of numbers, one for each name in mu. Rows Fin 3 + mu: the row numbers `qr q` are 0, 1, 2 and the q_m. The cut r along an edge is E^r = sum_s a^r_s H_s - e (S + c qr_r t) (`EcR`); the depths e, c may differ between the two states.
Let T carry H_s to l_s H'_s and E^r (state q, depths e, c) to m_r E^r (state q', depths e', c'). At the ends v, w of the edge all H_s are 0, S = 1, t = 0, 1. Put A = (e'/e) S' o T, B = (e'/e) t' o T. At v: A(v) + c' q'_r B(v) = m_r; at w: A(w) + c' q'_r B(w) = m_r (1 + c q_r). The rows 0, 1, 2 give A(v) = A(w) = m_0, B(v) = 0, c' B(w) = c m_0; so all m_r = m_0, and the other rows give q'_m = q_m. If also e = e' and c = c', then E^0 - 2 E^1 + E^2 has no part in S, t, so all l_s = m_0, and T is m_0 on S and t.

Notes on the statements. The numbers a^r_s are free; only a^0_s - 2 a^1_s + a^2_s /= 0 is used, and only for the second half. No cited theorem, no table.

=== STATEMENTS
* qr : The frame lemma with a list q = (q_m) of numbers: along one edge stand three forms H_s and the cuts E^r = sum a^r_s H_s - e (S + c q_r t), where q_r is 0, 1, 2 for the first three rows and q_m for the others. A linear bijection that carries these forms for (q, e, c) to positive multiples of those for (q', e', c') forces q = q' and is a scalar on them (`frameR`). The depths e, c may differ between the two states.
-/

/-! # Facet family every type: frame

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fa

open PT4.Fv PT4.Pa

variable {μ : Type}

/-- the row numbers of a state -/
def qr (q : μ → ℝ) : Fin 3 ⊕ μ → ℝ
  | .inl i => ![0, 1, 2] i
  | .inr m => q m

end PT4.Fa
