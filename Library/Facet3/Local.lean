/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Facet3.Engine
public import Library.Facet3.Data
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE NUMBERS SATISFY THE HYPOTHESES OF THE ENGINE. For the numbers the caps D_i and the points y_j fulfil `Local`, and the form c is 0 at the y_j and > 0 at each cell where no D_i is negative.
Write u = w/N. The cap i is D_i(t,w) = N^2 [ (4B+g) t + (B+d) t^2 - K + (u-s)^2 ], K = 1 + rho n(s,d).v_j for a cap at the vertex j, K = 1 for the five further caps. The point of the vertex v_j is (t,T,u,U) = (-2 + rho v1, 6 + rho v2, rho v0, B (2 - rho (v2 + 4 v1))), so U + B (T + 4 t) = 0.
(1) `lin_cap`, `lin_sep`. The value of a cap at y_j is N^2 rho n(s,d).(v_j - v_j') if it is a cap at the vertex j', by g = (s^2-1)/2 + 3 d. So it is 0 for j = j' and > 0 for j /= j'. The five further caps have the values 1/2, 2, 2, 1, 1 (times N^2) up to an error less than 1/4.
(2) Own cells of D_i: rows N s_i + m, m = 0, 1, -1, 2, and t the positive root of (4B+g) t + (B+d) t^2 = K - m^2/N^2 (`root`). There D_j = N^2 [ (s_i-s_j)^2 + K_i - K_j + (g_j-g_i) t + (d_j-d_i) t^2 ] + 2 N m (s_i-s_j), and this is > 0 for j /= i by the choice of rho, B, N: t is at most 1/(2B).
(3) These four cells determine D_i: subtract a multiple of D_i, so that z^2 does not occur; the rows +1 and -1 have the same t, so z does not occur; and 1, t, t^2 are independent at three different t.
(4) Rank 4 at y_j. A form H that is 0 on the four caps at the vertex j gives a function a0 + a1 s + a2 s^2 + a3 d that is 0 for the four pairs (s,d). Three pairs have the same d and different s, the fourth has another d, so a0 = a1 = a2 = a3 = 0. These are the equations H = H(e0) T(y_j).
(5) The form c = U + B (T + 4 t) is > 0 at each cell where the five further caps are not negative: if u^2 + B (t^2 + 4 t) <= 0 then -4 <= t <= 0. For t in [-1,0] the cap (0,-3/4,0) is < 0, for t in [-4,-3] a cap (3,3,0), (-3,3,0) has the value c + 8 + 3 t - 6 |u| < 0, for t in (-3,-1) a cap (2,4,1), (-2,4,1) has the value c + (t+1)(t+3) - 4 |u| < 0.

Notes on the statements. Only `Data v` (numbers) and the algebraic coordinates of v are used. The finite table is the one of the five further caps; (5) is proved for all real cells, not by a list. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet 3: local

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Lock

open PT4.Red hiding val aff

open Module PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off Good

theorem rat_alg (q : ℚ) : (q : ℝ) ∈ algebraicClosure ℚ ℝ := by
  rw [← eq_ratCast (algebraMap ℚ ℝ) q]
  exact (algebraicClosure ℚ ℝ).algebraMap_mem q

end PT4.Lock
