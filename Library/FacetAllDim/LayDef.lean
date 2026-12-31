/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.FloDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Words for the layers of small caps (D8 to D11).
The definitions written out.

Words: KK_r = {X >= x^2, Z >= z^2} x [0,1]^r; a cell at a corner S is the fibre point (x,x^2,z,z^2;1_S).

6. LINKING CAPS ((5.8)). (x-m)^2 + z^2 - 4 + 3 s_j, two integers m for each j, 5 apart, all large. The four points at distance 2 (s_j = 0) and 1 (s_j = 1) in the directions of the axes suffice (`four`): integer cells. In the host b + N x, k + N z this gives (C2).

Notes on the statements. `fib x z S` = the fibre point over the cell (x,z) at the corner S (s_j = 1 for j in S, else 0). `cellF x z` = T(x,z) on FF. `RimKnown C k` = the cap k is the only common zero, up to factors, of the forms of finitely many cells at corners, each with an algebraic column and a RATIONAL row, at which the cap k is 0 and every other cap of the list is positive.

=== STATEMENTS
* RimKnown, lnk, Layers : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK. Definitions for the small caps. `RimKnown C k`: there are finitely many cells at corners, with an algebraic x and a rational z, at which the cap C_k is 0 and all other caps of the list C are > 0, and C_k is, up to factors, the only element of FF r that is 0 at all of them. `lnk m j` = the linking cap (x-m)^2 + z^2 - 4 + 3 s_j (X, Z for x^2, z^2). `Layers LA ty y g Y M`, for a list LA of caps, pins y_a of the types ty_a, inner points g, r + 2 caps Y(a,i) for each pin a and two integers M(j,.) for each j: the new caps have positive coefficients at X and Z and are > 0 at the inner points; Y(a,i) is 0 at y_a and > 0 at the other pins; the linking caps are > 0 at the pins; each new cap is `RimKnown` in the list of all caps; at the pin y_a the sides at its column (type 1) or row (type 2) and the Y(a,i) determine the form ev y_a up to a factor; the two integers of each j are different; and the linking caps are 0, and all other caps > 0, at the four cells at distance 2 (s_j = 0) and 1 (s_j = 1) from (M,0) in the directions of the axes, at each corner.
* ev_fib : The form of a fibre point at a corner is the form T(sg,eps) of the Host Lemma
-/

/-! # Facet all dim: lay def

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

open PT4.Dim.Flo (Pt ev ev_apply Inner Pin tag AlgPt)

/-- the fibre point over the cell (x,z) at the corner S -/
noncomputable def fib {r : ℕ} (x z : ℝ) (S : Finset (Fin r)) : Pt r := (![x, x ^ 2, z, z ^ 2], fun j => if j ∈ S then 1 else 0)

/-- the form T(x,z) of a cell, on FF -/
noncomputable def cellF (x z : ℝ) : Dual ℝ F5 :=
  LinearMap.proj 0 + x • LinearMap.proj 1 + x ^ 2 • LinearMap.proj 2 + z • LinearMap.proj 3 + z ^ 2 • LinearMap.proj 4

theorem cellF_apply (x z : ℝ) (e : F5) : cellF x z e = e 0 + x * e 1 + x ^ 2 * e 2 + z * e 3 + z ^ 2 * e 4 := by simp [cellF]

/-- the form of a fibre point at a corner is the form T(sg,eps) of the Host Lemma -/
theorem ev_fib {r : ℕ} (x z : ℝ) (S : Finset (Fin r)) : ev (fib x z S) = TL (cellF x z) S := by
  refine LinearMap.ext fun w => ?_
  rw [ev_apply, TL_apply, cellF_apply]
  simp [fib]

/-- the cap C k is known from finitely many cells at corners, with algebraic columns and rational rows, at which all other caps are positive -/
def RimKnown {r : ℕ} {Λ : Type} (C : Λ → FF r) (k : Λ) : Prop :=
  ∃ (ν : Type) (_ : Finite ν) (x z : ν → ℝ) (S : ν → Finset (Fin r)), (∀ p, IsAlgebraic ℚ (x p) ∧ (∃ q : ℚ, z p = q) ∧ ev (fib (x p) (z p) (S p)) (C k) = 0 ∧
    ∀ k', k' ≠ k → 0 < ev (fib (x p) (z p) (S p)) (C k')) ∧ ∀ w : FF r, (∀ p, ev (fib (x p) (z p) (S p)) w = 0) → ∃ l : ℝ, w = l • C k

/-- the four points of the circle with the centre (a,b) and the radius R in the directions of the axes -/
def sq (a b R : ℝ) : Fin 4 → ℝ × ℝ := ![(a + R, b), (a - R, b), (a, b + R), (a, b - R)]

/-- (5.8): the linking cap (x-m)^2 + z^2 - 4 + 3 s_j -/
noncomputable def lnk {r : ℕ} (m : ℝ) (j : Fin r) : FF r := (![m ^ 2 - 4, -2 * m, 1, 0, 1], (3 : ℝ) • Pi.single j 1)

/-- all caps: LA, the steep caps (r + 2 for each pin), the linking caps (two for each segment) -/
noncomputable def allC {r : ℕ} {ι Pn : Type} (LA : ι → FF r) (Y : Pn × Fin (r + 2) → FF r) (M : Fin r × Bool → ℤ) : ι ⊕ (Pn × Fin (r + 2)) ⊕ (Fin r × Bool) → FF r :=
  Sum.elim LA (Sum.elim Y fun p => lnk (M p) p.1)

/-- THE LAYERS (a statement): for a finite list LA of caps, a finite list of pins and finitely many inner points (q0 and the q_R) there are the steep caps Y and the linking caps -/
def Layers {r : ℕ} {ι Pn Γ : Type} (LA : ι → FF r) (ty : Pn → Bool) (y : Pn → Pt r) (g : Γ → Pt r) (Y : Pn × Fin (r + 2) → FF r) (M : Fin r × Bool → ℤ) : Prop :=
  -- all have positive coefficients at X and Z, and they are positive at the inner points
  (∀ k, 0 < (allC LA Y M (.inr k)).1 2 ∧ 0 < (allC LA Y M (.inr k)).1 4) ∧ (∀ c k, 0 < ev (g c) (allC LA Y M (.inr k))) ∧
  -- at a pin its own steep caps are 0, all others are positive
  (∀ a i, ev (y a) (Y (a, i)) = 0) ∧ (∀ a b i, a ≠ b → 0 < ev (y a) (Y (b, i))) ∧ (∀ a p, 0 < ev (y a) (lnk (M p) p.1)) ∧
  -- each steep cap and each linking cap is known from cells at corners
  (∀ k, RimKnown (allC LA Y M) (.inr k)) ∧
  -- a pin of type 1 (type 2) is known from the column (row) and its steep caps
  (∀ a (H : Dual ℝ (FF r)), (∀ e : F5, (if ty a then e 3 = 0 ∧ e 4 = 0 else e 1 = 0 ∧ e 2 = 0) → ev (y a) (e, 0) = 0 → H (e, 0) = 0) → (∀ i, H (Y (a, i)) = 0) →
    ∃ l : ℝ, H = l • ev (y a)) ∧
  -- the cells for (C2)
  (∀ j, M (j, false) ≠ M (j, true)) ∧
  ∀ p S i, ev (fib (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).1 (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).2 S) (lnk (M p) p.1) = 0 ∧
    ∀ k, k ≠ .inr (.inr p) → 0 < ev (fib (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).1 (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).2 S) (allC LA Y M k)

end PT4.Dim.Lay
