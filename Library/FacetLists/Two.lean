/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetLists.Block
public import Library.Facet3.Main
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.PerClass.Core
public import Library.FacetLists.Reg
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.BasicSys.Defs
public import Library.KFields.Fin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A DIFFERENT PRESCRIBED FACET IN EACH CLASS, FOR THE TYPE WITH SIX VERTICES, TEN EDGES AND TWO QUADRILATERALS. `IsTq F`: F is a 3-polytope with the vertices 0..5 and the faces {0,1,3,4}, {0,1,2,5} (quadrilaterals), {2,3,4}, {2,3,5}, {1,2,4}, {0,3,5} (triangles). This type has one modulus: the number `kap F` > 1. `tq_shape`: F is projectively the list `ptq x` for each increasing list x with kap F · (x4-x3)(x1-x0) = (x4-x1)(x3-x0).
Write F4 = A4 F0 + B4 F1 + C4 F3 and F5 = A5 F0 + B5 F1 + E5 F2 (F0..F3 are affinely independent; the two quadrilaterals give the zero coefficients). The values of the forms of the six faces give A4 < 0 < B4, C4 and B5 < 0 < A5, E5 and kap = A5 B4 / (A4 B5) > 1. The vectors R, L of the block have the same form in the four sides, with the quotient (x4-x1)(x3-x0) / ((x4-x3)(x1-x0)); positive factors of the four sides do the rest. With q = 6 kap + 2 the numbers (kap-1, kap+3, 2kap+2, 3kap+1, 5kap+3)/q satisfy the relation; they are in (0,1), increasing and regular. Then as, with the block in the place of the pentagon.

Notes on the statements. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso, PT4.Lock.FacetProj are the definitions. The list e does not depend on the class. Compactness is a hypothesis of the family form only; a finite list needs none.

=== STATEMENTS
* cont : a regular function on a basic set is continuous
-/

/-! # Facet lists: two

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Ari PT4.Per

namespace PT4.Fp

/-- a regular function on a basic set is continuous -/
theorem Reg.cont {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f : Basic E H → ℝ} (hf : Reg E H f) : Continuous f := by
  obtain ⟨p, q, h⟩ := hf
  have m : ∀ p : MvPolynomial s ℚ, Continuous fun y : Basic E H => ev y.1 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa [ev] using (continuous_const : Continuous fun _ : Basic E H => (a : ℝ))
    | add p q hp hq => simp only [ev, map_add]; exact hp.add hq
    | mul_X p i hp => simp only [ev, map_mul, MvPolynomial.aeval_X]; exact hp.mul ((continuous_apply i).comp continuous_subtype_val)
  have e : f = fun y => ev y.1 p / ev y.1 q := funext fun y => (h y).2
  rw [e]
  exact (m p).div (m q) fun y => (h y).1

end PT4.Fp
