/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.FlagFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

From the frame of a flag at a marked face to the frame of the text.
UA moves the columns 2 and 4 only: b(F) to c, b(P) to c + c'. The forms of f 0, .., f 4 are a triangular table at each time: the form of f 2 is positive on c, because c is a positive combination of the face; the form of f 4 is 0 on c and positive on c', because e' is not in f 4. UB moves the columns 0, 1, 3. The forms l, l', B_0, B_1, B_2 are a triangular table for the columns in the order 2, 4, 0, 1, 3: l c = 1; l' c = 0, l' (c + c') = 1; B_0 is 0 on c, c' and positive on x(e 0) and v_0; B_1 is 0 on these three and positive on x(e 0) + x(e 1) and v_1; B_2 is 0 on these four, and z = B_2 b(G) is not 0, because the frame at the end of UA is independent; a = z/|z|.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: end frames

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix Topology unitInterval Module

namespace PT4.Jo

open PT4.GConv (Vf)

open PT4.Dm

theorem conv_pos {a b : ℝ} (t : I) (ha : 0 < a) (hb : 0 < b) : 0 < (1 - (t : ℝ)) * a + t * b := by
  have h0 := t.2.1; have h1 := t.2.2
  rcases h0.eq_or_lt with q | q
  · rw [← q]; simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos q hb)

/-- the segment of two vectors -/
def seg (t : I) (u v : EV 5) : EV 5 := (1 - (t : ℝ)) • u + (t : ℝ) • v

theorem dot_seg (n : EV 5) (t : I) (u v : EV 5) : n ⬝ᵥ seg t u v = (1 - (t : ℝ)) * (n ⬝ᵥ u) + t * (n ⬝ᵥ v) := by
  rw [seg, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

theorem seg_zero (u v : EV 5) : seg 0 u v = u := by simp [seg]

theorem seg_one (u v : EV 5) : seg 1 u v = v := by simp [seg]

variable {S : Type} [TopologicalSpace S] {V : Type} [Fintype V] {x : S → V → EV 5}

end PT4.Jo
