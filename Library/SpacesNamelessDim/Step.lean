/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.Restrict.Main
public import Library.Universal.Imp
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Restriction.Defs
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Lattice
public import Library.Universal.Main
public import Library.PerClass.Lay
public import Library.PerClass.Copy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

ONE MORE DIMENSION WITHOUT NEW CLASSES AND WITHOUT A SYMMETRY. Let p y (y in Y) be D-polytopes with one name set W and one face lattice, such that every realization is one p y' and different y are different classes, and let c = beta a - gamma b (beta, gamma > 0) be a CHORD: a combination of two vertices whose sign at the supporting hyperplanes is the same for all y. `stp` adds two vertices A, B in one more dimension with B = A - c up to positive factors. The conditions `Ch` on p go over to `stp p` with the chord beta a - A (`Ch.step`).
A form F on the space of the new polytope is a pair (f, t): its part f on the old space and its value t at the vector of A. Its values are f(v) at the old vertices, t at A and t - f(c) at B (positive factors left out). So F >= 0 means f >= 0, t >= 0, t >= f(c). (Lattice) Take (f, t) for y. There is f' for y' with the zeros of f and with the sign of f(c). If t = 0 take t' = 0. If t = f(c) > 0 take t' = f'(c). Else t > max(0, f(c)); the new chord has the value beta f(a) - t. If it is < 0 take t' = beta f'(a) + 1, if it is 0 take t' = beta f'(a); if it is > 0, then f(a) > 0 and f(b) > 0, so max(0, f'(c)) < beta f'(a) and t' is between them. So the zeros and the sign of the new chord are the same. (Realizations) Let w have the lattice of stp p. The old vertices are a face of w, of the lattice of p; so they are p y' up to a map phi. Let h be the form of this face, mu = h(B)/h(A). Then mu A - B = phi(e). The faces (f, 0) with f(c) = 0 contain A and B, those with f(c) < 0 contain A and not B; so e has the signs of c, and e = kappa c with kappa > 0 (`dir`). So w is stp (p y'). (`dir` goes over) Let e = d + delta A have the signs of the new chord. The form (0, 1) gives delta < 0. The forms (f, 0) with f(a) = 0 give f(d) = 0, so d = l a (`ray`). A form f with f(b) = 0 < f(a), with t = f(c), gives l = - delta beta. (`ray` goes over) The same with (f, 0) and (0, 1). (No symmetry) A form f /= 0 that is >= 0 is not 0 at three vertices, or at two vertices and at c (`wide`). This goes over; and then the old vertices are the only face that leaves out exactly two vertices, or (0,1) is the only such form. So an automorphism keeps the old vertices, is the identity there, and keeps A and B, because there is a face Z of p such that Z + A is a face and Z + B is not (`neg`).

Notes on the statements. `IsPolytope`, `IsFace`, `IsCombIso`, `IsProjIso` are those; `Ch` is a list of hypotheses; No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Spaces nameless dim: step

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Np

export PT4.G (Real)

end PT4.Np

open Module

namespace PT4.Np

open PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- the homogeneous space -/
abbrev E (D : ℕ) := ℝ × (Fin D → ℝ)

end PT4.Np
