/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.ExplicitForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

R6 WITH THE FRAMES.
(1) Orientation: with c in the relative interior of the face, det(c, g_i, g_(i+1)) has for each i the sign that it has for another inner point, because the edge {i, i+1} is a face. So the area form of one frame is positive at all i if it is positive at one. (2) The frame: x_0, x_1 are the projections of g_0, g_1 to X; u_1, u_2 come from them by Gram-Schmidt, u_3 is the normed vector of the products det(u_1, u_2, ., l_1, l_2). (3) Uniqueness: two frames with the same data have the same products, so the same rows up to the sign of the third one, and the determinant fixes it. (4) M is read from the inverse of the matrix (B_2; l_1; l_2). (5) Homotopy: join the forms and the inner points by segments; (2) and (4) for the continuous functions on [0,1] x S give a map to SO(3), and by (3) its two ends are the given and the new frame map.

Notes on the statements. The closedness of the basic set is a hypothesis of the statement; the proof does not use it. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two polygons joint: frames

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.GConv PT4.Dm

open PT4Fin (Eh hom)

theorem self_pos {ι : Type} [Fintype ι] {x : ι → ℝ} (h : x ≠ 0) : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun e => h (dotProduct_self_eq_zero.1 e.symm)

theorem cont_cls (X : Type) [TopologicalSpace X] : FunCls {f : X → ℝ | Continuous f} :=
  ⟨fun _ _ => continuous_const, fun _ h _ h' => Continuous.add h h', fun _ h _ h' => Continuous.mul h h', fun _ h h' => Continuous.inv₀ h h', fun _ h _ => Continuous.sqrt h⟩

theorem ent_cont {X : Type} [TopologicalSpace X] {M : X → SO3} (h : EntM {f : X → ℝ | Continuous f} M) : Continuous M :=
  Continuous.subtype_mk (continuous_matrix h) _

open unitInterval

theorem reg_cont {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f : PT4.Ari.Basic E H → ℝ} (h : PT4.Fp.Reg E H f) : Continuous f := by
  obtain ⟨p, q, k⟩ := h
  have c : ∀ p : MvPolynomial s ℚ, Continuous fun y : PT4.Ari.Basic E H => PT4.Ari.ev y.1 p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [PT4.Ari.ev_C] using continuous_const
    | add p q hp hq => simp only [PT4.Ari.ev_add]; exact hp.add hq
    | mul_X p i hp => simp only [PT4.Ari.ev_mul, PT4.Ari.ev_X]; exact hp.mul ((continuous_apply i).comp continuous_subtype_val)
  rw [show f = fun y => PT4.Ari.ev y.1 p / PT4.Ari.ev y.1 q from funext fun y => (k y).2]
  exact (c p).div (c q) fun y => (k y).1

theorem expl_cont {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f : PT4.Ari.Basic E H → ℝ} (h : Expl E H f) : Continuous f := by
  induction h with
  | reg h => exact reg_cont h
  | con _ => exact continuous_const
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h a => exact a.inv₀ h
  | sqrt _ _ a => exact a.sqrt

end PT4.Jl
