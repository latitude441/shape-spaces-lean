/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Joint.Grid
public import Library.NumberFields.Unique
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A RIGID FAMILY JOINED WITH A RIGID WEAK SYSTEM. `Fam`: a family of systems with one set of places, one grid and equal signs, whose planar solutions are exactly the members of the family. `rigidJ`: the planar solutions of a join are the column lists of the joins. `join_family`: the polytopes of the joins have one face lattice, are pairwise not projectively equivalent with names, and each realization of the lattice is projectively equivalent to one of them.
As in the header: the first columns are a convex polygon with a closing side, their cells are valid in the join, so the rigidity of the family gives a member s'. The sheared columns of B satisfy (I4) of B. The other columns are integers. The columns from N1 on are the same for all members. Two equivalent models have equal columns, and two members of the family differ in one column.

Notes on the statements. `PU6.IsPolytope`, `PU6.IsCombIso`, `PU6.IsProjIso` are the definitions; "each realization" has no nearness condition. No cited theorem, no table.

=== STATEMENTS
* Fam : A cell is a pair (x,z), x in {0,..,N1} or in a finite set X of further columns (numbers between 0 and N1 that are no integers), z in {0,..,M1}; it stands for the point (x, x^2, z, z^2) of R^4. A cap is a function la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0; its hole is the set where it is negative. The host construction adds 100 columns, 100 rows and nine kinds of integer caps and gives a 4-polytope `pol`; its vertices are the sides of the two polygons with vertices on the parabola and all caps. A cell is valid if no cap is negative there.
-/

/-! # Joint: fam

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

open PT4.Cls (Sys0 VV EE Qc gv okc Same Grid XS Fr EE_cap good_XS card_XS col_code cd_eq code_surj vl okc_iff frs fr_ok SS SS_lt SS_od mem_SS CC Ic pj tv V1)

namespace PT4.Face.J

/-- A RIGID FAMILY OF SYSTEMS -/
structure Fam {J ι : Type} (N1 M1 : ℕ) (S : Finset ℕ) (fr : J → ℤ → ℝ) (A : J → ι → Ell) : Prop where
  fr1 : ∀ s, Fr (fr s)
  hS : ∀ p ∈ S, p < N1
  hO : ∀ p ∈ S, p % 12 = 3 ∨ p % 12 = 7
  sys : ∀ s, Sys0 N1 M1 (XS S (fr s)) (A s)
  grid : ∀ s, GA N1 M1 S (fr s) (A s)
  same : ∀ s s', Same (N1 + S.card + 100 + 1) (mm M1) (col N1 (XS S (fr s))) (fun k => (k : ℝ)) (col N1 (XS S (fr s'))) (fun k => (k : ℝ)) (EE N1 M1 S.card (XS S (fr s)) (A s)) (EE N1 M1 S.card (XS S (fr s')) (A s'))
  rig : ∀ s, ∀ a : ZMod (N1 + S.card + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 (XS S (fr s)) t.val = k → a t = pt (k : ℝ)) →
    (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 S.card (XS S (fr s)) (A s) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (A s i).F (col N1 (XS S (fr s)) t.val) (r.val : ℝ) = 0)) →
    ∃ s', ∀ t, a t = pt (col N1 (XS S (fr s')) t.val)
  small : ∀ s, ∀ t : ℕ, t ≤ 4 → col N1 (XS S (fr s)) t = t
  ne : ∀ s s', s ≠ s' → ∃ t, t < N1 + S.card + 100 + 1 ∧ col N1 (XS S (fr s)) t ≠ col N1 (XS S (fr s')) t

end PT4.Face.J
