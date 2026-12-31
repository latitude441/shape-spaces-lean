/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Def

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The statement of the flower and the first caps (D5, D6, D7), as one structure of data.

`ev_apply` and the rules of calculation are the definition written out.

(1.1) r = d - 4 >= 0. FF = the 5-dimensional space of the affine functions f(x,X) + g(z,Z) on R^2 x R^2. FF_r = FF + R s_1 + .. + R s_r = the affine functions on R^d with the coordinates (x,X,z,Z,s_1,..,s_r); dim FF_r = d + 1. T(y) = the form w -> w(y) on FF_r, for y in R^d. KK = {X >= x^2, Z >= z^2}, KK_r = KK x [0,1]^r. A FIBRE POINT is a point (x,x^2,z,z^2,s), s in [0,1]^r. Its CELL is sg = (x,z), its LEVEL is s. The levels eps in {0,1}^r are the CORNERS; e_1, .., e_r are the unit vectors. For w in FF_r put w(sg,s) = value at the fibre point. p_j = s_j, q_j = 1 - s_j.
(1.2) POLYGONS. A = conv{(x,x^2) : x in X^}, B = conv{(z,z^2) : z in Z^}, X^ and Z^ finite; the elements of X^ are the COLUMNS, those of Z^ the ROWS, in cyclic order. v_t and u_c are the side functions: v_t is 0 at the columns with the numbers t and t+1 and positive at the other vertices of A; the same for u_c and B. A cell of A x B is a pair (t,c) = (column, row). T(t,c) kills v_(t-1), v_t, u_(c-1), u_c (independent) and is positive at all other v, u.

Statement (`first_part` = the field `Parts.first`) Given `IsFlower r G phi h g`: G a (d-1)-polytope with algebraic vertices, phi an injective linear map onto the hyperplane h = 0, and for each facet R of G an algebraic form g_R that is 0 at R and > 0 at the other vertices. Then there are: an isomorphism J from R x R^d to FF r; inner points q0, q_R of KK_r; caps w'_R; such that.
- T(q0) o J is a positive multiple of h, and T(q_R) o J of g_R;
- w'_R is 1 at q0, 0 at q_R, and > 0 at q_R' for R' /= R;
- all c in LA = {J(phi(1,G_i))} + {w'_R} have positive coefficients at X and Z and algebraic coefficients;
- each c in LA has 4 + r = d algebraic pins, all of one type, with s in (0,1)^r; c is 0 there, all other elements of LA are > 0, and the common kernel of the d forms T(y) is R c;
- all pins of all caps have different tags (x for type 1, z for type 2), and each tag is rational. So the row of a pin of type 2 is rational.

Notes on the statements. `Pt r` = R^(4+r), a point (x,X,z,Z; s_1..s_r). `ev y` = the form T(y) of (1.1): w -> w(y). `Inner` = interior of KK_r. `Pin b y`: y is of type 1 (b = true: X = x^2, Z > z^2) or of type 2 (b = false: Z = z^2, X > x^2), with s in (0,1)^r. `tag b y` = x for type 1, z for type 2. `First r f h g` for the vectors f_i, the form h of their hyperplane and the forms g_R of the neighbours is the list of all that (4.1) to (4.4) give: J with T(q0) o J in R_{>0} h and T(q_R) o J in R_{>0} g_R; the second caps w'_R with the values 1 at q0, 0 at q_R, positive at the other q_R'; LA = {J(f_i)} + {w'_R}, positive coefficients at X and Z, algebraic; for each c in LA 4 + r = d pins, all of one type, algebraic, where c is 0 and all other elements of LA are > 0, whose forms T(y) have the common kernel R c; all pins of all c have different tags.

=== STATEMENTS
* ev, Inner, Pin, tag, Pins, First : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK. Definitions. `Inner y`: y is an interior point of KK_r. `Pin b y`: 0 < s_j < 1, and X = x^2, Z > z^2 (type 1, b true) or Z = z^2, X > x^2 (type 2, b false).
-/

/-! # Facet all dim: flo def

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim.Flo

open Module

/-- a point (x, X, z, Z; s) of ℝ^(4+r) -/
abbrev Pt (r : ℕ) : Type := (Fin 4 → ℝ) × (Fin r → ℝ)

/-- the form T(y) : w ↦ w(y) on FF r -/
noncomputable def ev {r : ℕ} (y : Pt r) : Dual ℝ (FF r) := (Lock.thL (1, y.1)).coprod (∑ j, y.2 j • LinearMap.proj j)

theorem ev_apply {r : ℕ} (y : Pt r) (w : FF r) :
    ev y w = w.1 0 + y.1 0 * w.1 1 + y.1 1 * w.1 2 + y.1 2 * w.1 3 + y.1 3 * w.1 4 + ∑ j, y.2 j * w.2 j := by
  simp [ev, Lock.thL_one]

/-- the interior of KK_r -/
def Inner {r : ℕ} (y : Pt r) : Prop := y.1 0 ^ 2 < y.1 1 ∧ y.1 2 ^ 2 < y.1 3 ∧ ∀ j, 0 < y.2 j ∧ y.2 j < 1

/-- type 1 (b = true) : X = x², Z > z²; type 2 (b = false) : Z = z², X > x²; both with s in the open cube -/
def Pin {r : ℕ} (b : Bool) (y : Pt r) : Prop :=
  (b = true → y.1 1 = y.1 0 ^ 2 ∧ y.1 2 ^ 2 < y.1 3) ∧ (b = false → y.1 3 = y.1 2 ^ 2 ∧ y.1 0 ^ 2 < y.1 1) ∧ ∀ j, 0 < y.2 j ∧ y.2 j < 1

/-- x for type 1, z for type 2 -/
def tag {r : ℕ} (b : Bool) (y : Pt r) : ℝ := if b then y.1 0 else y.1 2

/-- all coordinates are algebraic -/
def AlgPt {r : ℕ} (y : Pt r) : Prop := (∀ m, IsAlgebraic ℚ (y.1 m)) ∧ ∀ j, IsAlgebraic ℚ (y.2 j)

/-- all coefficients are algebraic -/
def AlgFF {r : ℕ} (w : FF r) : Prop := (∀ m, IsAlgebraic ℚ (w.1 m)) ∧ ∀ j, IsAlgebraic ℚ (w.2 j)

/-- THE PINS of a finite family LA of caps (4.4) -/
structure Pins {r : ℕ} {C : Type} (LA : C → FF r) where
  ty : C → Bool
  pin : C → Fin 4 ⊕ Fin r → Pt r
  on : ∀ c a, Pin (ty c) (pin c a)
  zero : ∀ c a, ev (pin c a) (LA c) = 0
  pos : ∀ c a c', c' ≠ c → 0 < ev (pin c a) (LA c')
  alg : ∀ c a, AlgPt (pin c a)
  rank : ∀ c (g : FF r), (∀ a, ev (pin c a) g = 0) → ∃ k : ℝ, g = k • LA c
  tags : Function.Injective fun p : C × (Fin 4 ⊕ Fin r) => tag (ty p.1) (pin p.1 p.2)

/-- THE FLOWER AND THE FIRST CAPS (4.1) to (4.4) -/
structure First (r : ℕ) {E I ρ : Type} [AddCommGroup E] [Module ℝ E] (f : I → E) (h : Dual ℝ E) (g : ρ → Dual ℝ E) where
  J : E ≃ₗ[ℝ] FF r
  q0 : Pt r
  q : ρ → Pt r
  /-- the second caps w'_R -/
  w' : ρ → FF r
  in0 : Inner q0
  in1 : ∀ R, Inner (q R)
  J0 : ∃ k : ℝ, 0 < k ∧ ∀ e, ev q0 (J e) = k * h e
  J1 : ∀ R, ∃ k : ℝ, 0 < k ∧ ∀ e, ev (q R) (J e) = k * g R e
  w0 : ∀ R, ev q0 (w' R) = 1
  w1 : ∀ R, ev (q R) (w' R) = 0
  w2 : ∀ R R', R' ≠ R → 0 < ev (q R) (w' R')
  /-- the coefficients at X and Z -/
  pos : ∀ c, 0 < (Sum.elim (fun i => J (f i)) w' c).1 2 ∧ 0 < (Sum.elim (fun i => J (f i)) w' c).1 4
  alg : ∀ c, AlgFF (Sum.elim (fun i => J (f i)) w' c)
  alg0 : AlgPt q0
  alg1 : ∀ R, AlgPt (q R)
  pins : Pins (Sum.elim (fun i => J (f i)) w')

end PT4.Dim.Flo
