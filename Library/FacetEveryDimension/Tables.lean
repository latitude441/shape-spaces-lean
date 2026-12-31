/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.CutDefs
public import Library.FacetEveryType.Alg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Part 4, the cut vectors (2.1): an open set of tables for each D >= 2.
(dense) If A(x + t β) = A(x) + t 1, then det A(x + t β) is a monic polynomial in t, so det A /= 0 on a dense set; it is open. The finitely many conditions are: (I1) each square minor of the table, of size p <= 4, with β = 1 at the places (ρ_i, μ_i); (I2) for p + 1 rows ρ and p columns μ the matrix (a^(ρ_i)_(μ_j) - a^(ρ_0)_(μ_j)), i >= 1, with β = 1 at (ρ_i, μ_i), i >= 1; (dt) a^1_s - 2 a^2_s + a^3_s. The conditions a > 4/5 and (fac) are open and hold at the start table: with w_r = (2 t, 1, .., 1) the value a^(r').w_r is const + (t' - t)^2, least at r' = r only. So some table has all conditions, and by continuity also a neighbourhood has them, with b near 1 in the place of 1: B = b_(ρ_0) a^(ρ_i) - b_(ρ_i) a^(ρ_0). (four) Let more than D of the D + 4 equations z_s = 0, a^r.z = b_r hold. Let μ list the p columns with z_s /= 0; then p + 1 rows ρ are tight, and B z = 0, so z = 0 and b_(ρ_0) = 0, which is false. (gp) from (I1) by the rows. (col), (three) from (I2) with b = 1, p = 1, 2. (fac) scale w_r.

Notes on the statements. Uniform in D. No table of cases, no cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: tables

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Ct

theorem dns {n X : Type} [Fintype n] [DecidableEq n] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] (A : X → Matrix n n ℝ) (β : X)
    (h : ∀ x (t : ℝ), A (x + t • β) = A x + t • (1 : Matrix n n ℝ)) : Dense {x | (A x).det ≠ 0} := by
  intro x
  have ev : ∀ t : ℝ, (A (x + t • β)).det = ((-(A x)).charpoly).eval t := fun t => by
    rw [Matrix.eval_charpoly, h]; congr 1; rw [sub_neg_eq_add, add_comm, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have d : Dense {t : ℝ | ((-(A x)).charpoly).eval t ≠ 0} := by
    have f : {t : ℝ | ((-(A x)).charpoly).eval t = 0}.Finite := by
      refine ((-(A x)).charpoly.roots.toFinset.finite_toSet).subset fun t ht => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 ht
    exact f.countable.dense_compl ℝ
  have c : Continuous fun t : ℝ => x + t • β := by fun_prop
  have := map_mem_closure c (d 0) (t := {x | (A x).det ≠ 0}) fun t ht => by
    show (A (x + t • β)).det ≠ 0; rw [ev]; exact ht
  simpa using this

variable {D : ℕ}

end PT4.Dm.Ct
