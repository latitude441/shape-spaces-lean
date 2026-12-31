/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StrongWindow
public import Library.FacetFamilyDim.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the list of the vertices of a host of the companion paper, (L1), in Section 4.1. This file contains definitions and no theorem.

A shape contains all data of the hosts that do not depend on the sizes N_1 and M_1: the centre (k_0, b_0) and the half width of the window, a bound L, the names and values of the columns that are not integers, the caps of the arithmetic, and the caps that depend on the level, among them two linking caps for each i. The list of the vertex vectors for the sizes N_1 and M_1 has the sides of the two polygons, the cube forms, the caps of the arithmetic and the frame caps, and the caps that depend on the level.
The record Ok lists the properties that are used: the window is inside the bounds, there is a column that is not an integer, the table of the caps has the needed signs and the rigidity for all sizes of at least L, the caps of the arithmetic are positive in the window and at the border, and the linking caps have the centres k_0 + H' + 10 j.

=== STATEMENTS
* Shape : The data of the hosts of a family over S that do not depend on the sizes.
* Ok : The properties of a shape that are used, for all sizes of at least L.
-/

/-! # Nameless spaces: strong shape

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Fdm.W.Big

open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Fdm.W

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.Lay (slp lnk)

open PT4.Cls (Inc1 PG Grid)

open PT4.Arith (pt side Ell)

open PT4.Red (T)

open PT4.Fb (Emb th mv Etr)

open PT4.Fp

open PT4.Fm (IsRat)

open PT4.Per (XF)

/-- the linking cap (x - m)² + (z - b₀)² - 4 + 3 s_j as a vector: the coefficients of 1, x, x², z, z² and of s -/
noncomputable def lkP {r : ℕ} (m b0 : ℝ) (j : Fin r) : FF r := (![m ^ 2 + b0 ^ 2 - 4, -2 * m, 1, -2 * b0, 1], (3 : ℝ) • Pi.single j 1)

/-- THE DATA OF THE SHAPE of the hosts of a family over S: the numbers k₀, b₀, H', L; the names `Λ` of the columns that are not integers, with the places `pl` and the columns `ξ`; the caps `C` of the arithmetic, functions of (x, X, z, Z); s), among them the linking caps `lk` (two for each i) -/
structure Shape (r : ℕ) (S KU : Type) where
  k0 : ℕ
  b0 : ℕ
  H' : ℕ
  L : ℕ
  Λ : Type
  [fΛ : Fintype Λ]
  ι : Type
  [fι : Finite ι]
  pl : Λ → ℕ
  ξ : S → Λ → ℝ
  C : S → ι → Ell
  U : S → KU → FF r
  lk : Fin r × Bool → KU

attribute [instance] Shape.fΛ Shape.fι

namespace Shape

variable {r : ℕ} {S KU : Type} (D : Shape r S KU)

/-- the half width of the window: H = H' + 20 r + 20 -/
def H : ℕ := D.H' + 20 * r + 20

/-- the number of the columns: the integers 0, …, N₁ + 100 and the names Λ -/
def n (N1 : ℕ) : ℕ := N1 + Fintype.card D.Λ + 100 + 1

/-- the columns in increasing order -/
noncomputable def cl (N1 : ℕ) (y : S) (t : ℕ) : ℝ := PT4.Arith.col N1 (XF (D.ξ y)) t

/-- the names of the caps that are functions of (x, X, z, Z): the caps of the arithmetic and the frame caps (Table A.3) for N₁, M₁ -/
abbrev Cp (N1 M1 : ℕ) : Type := D.ι ⊕ {d : PT4.Arith.Ix0 // d.Ok N1 M1 (Fintype.card D.Λ)}

/-- these caps -/
noncomputable def cap (N1 M1 : ℕ) (y : S) : D.Cp N1 M1 → Ell := PT4.Cls.EE N1 M1 (Fintype.card D.Λ) (XF (D.ξ y)) (D.C y)

/-- THE LIST of the vertex vectors of the host for N₁, M₁: -/
noncomputable def lst (N1 M1 : ℕ) (y : S) : Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU → FF r :=
  (gbase (D.n N1) (PT4.Arith.mm M1) (D.cl N1 y) (fun c => (c : ℝ)) (D.cap N1 M1 y) fun _ _ => True).vec (D.U y)

/-- THE PROPERTIES OF THE SHAPE that the paper recalls from [MF, Appendix A]. FIDELITY. The numbers k₀, b₀, H', L, the names of the columns and of the caps, and the columns and the caps themselves do not depend on N₁, M₁; only the frame caps do. They are the caps `cap0 N1 M1` of Table A.3 (step st:frameok). `core` is the record `PT4.Per.Core`; -/
structure Ok : Prop where
  /-- there is a column that is not an integer -/
  ne : Nonempty D.Λ
  hk : D.H + 10 < D.k0
  hb : D.H < D.b0
  hL : D.k0 + D.H + 10 ≤ D.L ∧ D.b0 + D.H + 2 ≤ D.L ∧ ∀ a, D.pl a + 10 ≤ D.L
  /-- names and order of the columns, signs of the caps of the arithmetic at all cells, (S0), (S1), and the rigidity, for all N₁, M₁ ≥ L -/
  core : ∀ N1 M1, D.L ≤ N1 → D.L ≤ M1 → PT4.Per.Core N1 M1 D.pl D.ξ D.C
  /-- the caps of the arithmetic are positive at all points with z ≥ b₀ - H, so in the window -/
  win : ∀ y i (x z : ℝ), (D.b0 : ℝ) - D.H ≤ z → 0 < (D.C y i).F x z
  /-- the caps of the arithmetic are positive at all points with x < 10 or z ≤ 1 -/
  edge : ∀ y i (x z : ℝ), (x < 10 ∨ z ≤ 1) → 0 < (D.C y i).F x z
  /-- the linking caps, with the centres m = k₀ + H' + 10 j, 1 ≤ j ≤ 2 r -/
  link : ∀ y p, D.U y (D.lk p) = lkP ((D.k0 + D.H' + 10 * jn p : ℕ) : ℝ) D.b0 p.1
  lki : Function.Injective D.lk

  up : ∀ y u, (∀ p, u ≠ D.lk p) → ∀ (p q : ℝ × ℝ) (τ : Fin r → ℝ), p.1 ^ 2 ≤ p.2 → q.1 ^ 2 ≤ q.2 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → pnt p q τ (D.U y u) ≤ 0 →
    p.2 - 2 * D.k0 * p.1 + (D.k0 : ℝ) ^ 2 < (D.H' : ℝ) ^ 2 ∧ q.2 - 2 * D.b0 * q.1 + (D.b0 : ℝ) ^ 2 < (D.H' : ℝ) ^ 2

end Shape

end PT4.Fdm.W.Big
