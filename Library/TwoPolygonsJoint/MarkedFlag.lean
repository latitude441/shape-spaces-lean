/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJoint.Layerparts
public import Library.TwoPolygonsJoint.Defs
public import Library.Restrict.Main
public import Library.FinitelyManyFacets.Main
public import Library.Mirror.FinFold
public import Mathlib
public import Library.Caps.Glue
public import Library.Caps.Levels
public import Library.Caps.Centre
public import Library.LinkedCaps.Points
public import Library.KeptFace.ParityFlag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The orientation of a marked face, and a flag at it.
(1) c = the sum. The edge form l of {g 0, g 1} is positive on c, so c, g 0, g 1 are independent; p, q, m the dual forms, so om p q (g 0) (g 1) = 1. Let a, b, d be three vertices in a row, om a b > 0. Then d = A c + B a + C b. The edge form of a b gives A > 0, that of b d gives 0 = A l(c) + B l(a), so B < 0. So om b d = B om b a = -B om a b > 0. (2) There are exactly two facets A, B over F1 and A meets B in F1. If F2 were in both, it would be in F1. The ranks 0 < 1 < 2 < 3 of the empty face, the vertex, the edge and F1 are forced. (3) The rank grows at each step, n steps, the last rank is <= n.

Notes on the statements. No cited theorem.

=== STATEMENTS
* fl_rank : The orientation of a marked face, and a flag at it.
-/

/-! # Two polygons joint: marked flag

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Module

namespace PT4.Jo

open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty rk_univ vf_empty isFace_vf)

open PT4.Mk (Cov inter_face)

open PT4.Au (Fl)

open PT4.Jc PT4.Jl PT4.Dm

open PT4Fin (Eh hom)

variable {V : Type} [Finite V]

/-- the ranks along a flag -/
theorem fl_rank {E E' : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] {x : V → E} {x' : V → E'} {n : ℕ} (hV : ∀ Z, Vf x' Z ↔ Vf x Z) (hn : rk x' Set.univ ≤ n) {f : ℕ → Set V} (h : Fl x n f) :
    ∀ i ≤ n, rk x' (f i) = i := by
  have st : ∀ i < n, rk x' (f i) < rk x' (f (i + 1)) := fun i hi => face_rk_lt ((hV _).2 (h.1 i hi).1) (h.1 i hi).2.1
  have lo : ∀ i ≤ n, i ≤ rk x' (f i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih => intro hi; have := ih (by omega); have := st i (by omega); omega
  have hi : ∀ k ≤ n, rk x' (f (n - k)) + k ≤ n := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, h.2 n le_rfl]; exact hn
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := st (n - (k + 1)) (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega] at this
      omega
  intro i q
  have a := lo i q
  have b := hi (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at b
  omega

end PT4.Jo
