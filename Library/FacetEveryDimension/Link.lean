/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Lay

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

D11, end: the linking caps of `Layers` give (C2) of the Host Lemma; a witness that the hypotheses of `layers` can be met; five points are needed in (5.5).

Notes on the statements. The base and the list L are any; the hypotheses `hl`, `hc` say how the linking caps and their cells sit in the base. The validity at a corner S is asked only if all caps are >= 0 there.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: link

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

open PT4.Dim.Flo (Pt ev ev_apply Inner Pin tag AlgPt)

theorem circ_ind {a a' b R R' : ℝ} (h : a ≠ a') : LinearIndependent ℝ ![Dim.one, circ a b R, circ a' b R'] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  simp [Dim.one, circ] at e0 e1 e2
  have c1 : c 1 = 0 := by
    have : c 1 * (a - a') = 0 := by linear_combination -(1 / 2) * e1 - a' * e2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h)
  have c2 : c 2 = 0 := by rw [c1] at e2; linarith
  have c0 : c 0 = 0 := by rw [c1, c2] at e0; linarith
  intro i; fin_cases i
  exacts [c0, c1, c2]

end PT4.Dim.Lay
