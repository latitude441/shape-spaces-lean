/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.Definitions
public import Library.KeptFace.ParityFlag
public import Library.TwoFacetsJointAnyDim.FacetsOff

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The frames of all complete flags below one facet are equal up to constants.
SETTING. `CF x l T`: for each y in S a cone over a (D+1)-polytope in R^(D+2) with the vertices x_v(y) and the facet forms l_f(y), one table T of zeros, x and l continuous. `bt Z` = the sum of the forms of all facets that contain Z; it is 0 on Z and positive on the other vertices, if Z is a face. A form z(y) with values >= 0 and one set Zz of zeros at the vertices (`ZF`). A complete flag f_0 = {} < f_1 < .. < f_(D+1) = facet g < f_(D+2) = all. `Dr f Zz k`: k is the last place with f_k inside Zz. `fr f k`: the D forms bt(f_i), i = 0..D, i not k: "the place k is left out, z stands there".
Put z at the place k of the list bt(f_0), .., bt(f_(D+1)) and take vertices p_i in f_(i+1), not in f_i, with p_k not in Zz. The table of the forms at the p_i is triangular with a positive diagonal. So the determinants of the list and of (p_i) have the same sign. Let f, f' differ at the place j only. Take p_(j-1) in f_j and p_j in f'_j, both not in f_(j-1). Then the list p with these two exchanged serves for f'. So the two determinants have opposite signs at each y. The lists fr f k and fr f' k' differ in one vector (three cases: k = k'; k = j - 1, k' = j; k = j, k' = j - 1). `simQ_col` gives the step, and all flags below g are joined by such steps (`flag_conn`).

Notes on the statements. One finite table for all y; S any topological space; every D. 4.2: x is a ray of the flag); here z may enter the flag at any place. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two facets joint any dim: flag frames

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Coo

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Mk (Cov inter_face eq_of_rk)

open PT4.Au (Fl Adj flag_conn)

variable {D : ℕ}

variable {S : Type} [TopologicalSpace S] {V Φ : Type} [Fintype V] [Fintype Φ]

variable {x : S → V → EV (D + 2)} {l : S → Φ → EV (D + 2)} {T : Φ → V → Prop}

theorem vf_dot' {x : V → EV (D + 2)} {Z : Set V} (h : Vf x Z) : ∃ n : EV (D + 2), (∀ v ∈ Z, n ⬝ᵥ x v = 0) ∧ ∀ v, v ∉ Z → 0 < n ⬝ᵥ x v := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨dv φ, fun v hv => by rw [dv_dot]; exact a v hv, fun v hv => by rw [dv_dot]; exact b v hv⟩

theorem vf_of_dot {x : V → EV (D + 2)} {Z : Set V} {n : EV (D + 2)} (a : ∀ v ∈ Z, n ⬝ᵥ x v = 0) (b : ∀ v, v ∉ Z → 0 < n ⬝ᵥ x v) : Vf x Z := ⟨vd n, a, b⟩

end PT4.Coo
