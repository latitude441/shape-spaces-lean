/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Alg
public import Library.FacetEveryDimension.Pol
public import Library.FacetEveryDimension.LimitStar
public import Library.FacetEveryDimension.Tables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

PART 6, GOOD TABLES AT ALL CORNERS AT ONCE, IN EVERY DIMENSION, from the dense form of the Host Lemma.
(one corner) Let t0 be algebraic tables near the start table and p0 the limit star. For p near p0 let Y = (p_0, .., p_D, (p_0 + .. + p_D - h0) / 40), a frame near the identity, and h0 = Y_0 + .. + Y_D - 40 Y_(D+1). For a cut e of the axis a let c_e(p) = - p_e(d_a), d = the dual frame; then g_e = p_e + c_e h0 has no part Y_a. Its part Y_(D+1) is near -1; divide by minus this number: this is the cut with the table t(p), and t(p) -> t0. `DenseHostA` at p0 (algebraic, c(p0) = 0) gives p near p0, rational, with the star (h0; g) good; the linear change Y and the positive factors carry this to the limit star with the table t(p), and t(p) is algebraic. (all corners) Go through the corners one after the other; each step starts at algebraic tables and ends at algebraic tables. Being good is open in the table, and the tables of the D edges at one corner can be moved freely (the D edges are different).

Notes on the statements. The only hypothesis is `DenseHostA (D + 2)`. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: good

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dm

export PT4.Pa (iv)

end PT4.Dm

open Module Matrix Filter Topology

namespace PT4.Dm.Ct

open PT4.Pa (RA raI ra_rat ra_dot ra_det ra_adj iv iv_mul mul_iv ra_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

variable {D : ℕ} {η : ℝ} {q : Fin D → Fin D → Fin (D + 1)}

theorem s5 {n : ℕ} {X : Type} [TopologicalSpace X] {f : Fin n → X → ℝ} {x : X} (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun x => ∑ i, f i x) x := by
  induction n with
  | zero => simpa using continuousAt_const
  | succ n ih => simp only [Fin.sum_univ_succ]; exact (h 0).add (ih fun i => h i.succ)

section

variable {G N L B : Type} (C : Comb D G N L B)

theorem _root_.PT4.Dm.Comb.qp (v : G) : QP (C.q v) := ⟨C.qi v, C.qa v⟩

theorem _root_.PT4.Dm.Comb.ed_inj (v : G) : Function.Injective (C.ed v) := by
  intro a a' h
  by_contra hne
  obtain ⟨i, hi⟩ := (C.qp v).other (a := a') (a' := a) hne
  have : C.q v a i = C.q v a' i := C.hv v (by rw [C.qt, C.qt, h])
  exact C.qa v a' i (by rw [← this, hi])

end

end PT4.Dm.Ct
