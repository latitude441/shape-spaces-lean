/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetEveryDimension.LatConst
public import Library.FacetEveryDimension.Star
public import Library.FacetAllDim.Steep
public import Library.FacetAllDim.Lay

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Definitions only.
WORDS. FF r = the affine functions w(x,X,z,Z,s) on R^(4+r) by coefficients; `pnt p q τ` = the value at the point (p,q;τ). m = r + 5; the star (h0;P) and all vectors of the facet stay in EV m; `θ : FF r ≃ EV m` is the frame. In the frame the form n of EV m is `pf θ n = n . θ( )`. `Pins`: pins j, each with INTEGERS u j, v j and a level point s j in the open cube; the pin at the height Z is the point (u, u^2, v, Z; s). Two pins have |u - u'| >= 3. q j = the vector c of the facet (a vertex f, or the further vector g_e of the second facet e) that the pin j serves. `gen`: the pins of one c have the rank d. `hgt u v s w`: the height Z at which w is 0 at the pin; it is a function of the one vector w = g (q j) (13.2b).
`ycap`: the r + 2 caps of a pin, in the coordinates xi = ka (x - u), Xi = ka^2 (X - 2 u x + u^2), zeta = z - v, Zeta = Z - 2 v z + v^2, D = height - v^2, C = i + 1: Xi - 2 rho C xi + Zeta - rho (C^2 - 1) zeta - D + slp i . (s - s j). It is 0 at the pin, and it depends on D only. In the row v - rho + e, e = k + 1 (k <= 4), at the level 0, and for k = 5 in the row v - rho + 1 at a level S with slp i . 1_S = 1, the cap i is 0 at this column. All of them lie in (u, u + 1); for all D in (0, Δ) they are pairwise different and have the same order. `cval`: all columns of the window: the integers -hh..hh and the moving columns; `Dat.e`: their enumeration in increasing order, the same for all D. `wl`: THE WINDOW LIST: sides of the columns and of the rows -hh..hh with their closing chords, s_i, 1 - s_i, the caps ycap, the linking caps of `Layers` (lnk), and the vectors g c of the facet. It is `wlist` for one member. `geo`: the further vector: G moved along the constant function to the hyperplane P e = 0; G is free in EV m (more parameters than (13.2); this does no harm).
`Bd W w`: finitely many strict inequalities that give w > 0 at all points of the region with X >= W^2 or Z >= W^2.
`InnP W φ`: φ is a positive multiple of a point with X - x^2 > 1, Z - z^2 > 1, X, Z < W^2, s in the open cube.
`OC`: the strict conditions of (13.2) on (y,P,G), y f = the vertices of the facet;

=== STATEMENTS
* OC : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Definitions of the window: pins with integer places, caps, moving columns, the window list `wl`, the further vectors, the strict conditions `OC`, the numerical conditions `Par`, and the five statements `ParEx`, `WinFacts`, `OneWin`, `HostList`, `EndE`. Nothing is proved.
-/

/-! # Facet every dimension: win defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp lnk)

/-! ## 1. Pins, caps, columns -/
/-- the discrete data of the pins -/
structure Pd (r : ℕ) (J : Type) where
  u : J → ℤ
  v : J → ℤ
  s : J → Fin r → ℝ

/-- the pin j at the height Z -/
noncomputable def Pd.pin {r : ℕ} {J : Type} (d : Pd r J) (j : J) (Z : ℝ) : Dual ℝ (FF r) := pnt ((d.u j : ℝ), (d.u j : ℝ) ^ 2) ((d.v j : ℝ), Z) (d.s j)

/-- the height at which w is 0 at the pin j -/
noncomputable def Pd.hgt {r : ℕ} {J : Type} (d : Pd r J) (j : J) (w : FF r) : ℝ := -(d.pin j 0 w) / w.1 4

/-- all pins are of type 1, with rational places, far from each other; q j = the vector that j serves -/
structure Pins {r : ℕ} {J C : Type} (d : Pd r J) (q : J → C) : Prop where
  sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|
  s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1
  alg : ∀ j i, IsAlgebraic ℚ (d.s j i)
  sur : ∀ c, ∃ j, q j = c
  gen : ∀ c (w : FF r), w.1 4 = 0 → (∀ j, q j = c → d.pin j 0 w = 0) → w = 0

/-- the numbers of the caps and of the box, and the order of the columns -/
structure Dat (r : ℕ) (J : Type) (nb : ℕ) where
  ka : ℕ
  ρ : ℕ
  M : Fin r × Bool → ℤ
  hh : ℕ
  e : Fin nb ≃ Fin (2 * hh + 1) ⊕ (J × Fin (r + 2) × Fin 6)

section

variable {r nb : ℕ} {J C : Type}

/-- the rows -/
noncomputable def gw (A : Dat r J nb) (c : ℕ) : ℝ := (c : ℝ) - A.hh

/-- the names of the caps: r + 2 for each pin, two linking caps for each segment -/
abbrev Kp (r : ℕ) (J : Type) : Type := (J × Fin (r + 2)) ⊕ (Fin r × Bool)

/-- D j for the vectors g -/
noncomputable def dg (d : Pd r J) (q : J → C) (g : C → FF r) (j : J) : ℝ := d.hgt j (g (q j)) - (d.v j : ℝ) ^ 2

end

/-! ## 2. The frame and the strict conditions -/
/-- the form n of EV m in the frame -/
noncomputable def pf {r : ℕ} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (n : EV (r + 5)) : Dual ℝ (FF r) := (vd n).comp θ.toLinearMap

/-- w > 0 far away -/
def Bd {r : ℕ} (W : ℝ) (w : FF r) : Prop :=
  0 < w.1 2 ∧ 0 < w.1 4 ∧ |w.1 0| + |w.1 1| + |w.1 3| + ∑ j, |w.2 j| < W * w.1 2 ∧ |w.1 0| + |w.1 1| + |w.1 3| + ∑ j, |w.2 j| < W * w.1 4

/-- φ is a positive multiple of the point (x, X, z, Z; s), well inside -/
def InnP {r : ℕ} (W : ℝ) (φ : Dual ℝ (FF r)) : Prop :=
  0 < φ (one, 0) ∧ ∃ (p q : ℝ × ℝ) (τ : Fin r → ℝ), φ = φ (one, 0) • pnt p q τ ∧ p.1 ^ 2 + 1 < p.2 ∧ q.1 ^ 2 + 1 < q.2 ∧ p.2 < W ^ 2 ∧ q.2 < W ^ 2 ∧ ∀ j, 0 < τ j ∧ τ j < 1

/-- the further vector of the form P: G moved along the constant function to P = 0 -/
noncomputable def geo {r : ℕ} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (P G : EV (r + 5)) : EV (r + 5) := G - (P ⬝ᵥ G / P ⬝ᵥ θ (one, 0)) • θ (one, 0)

/-- the vectors of the facet: its vertices y f and one further vector for each second facet -/
noncomputable def cfg {r : ℕ} {I V : Type} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (y : V → EV (r + 5)) (P G : I → EV (r + 5)) : V ⊕ I → EV (r + 5) := Sum.elim y fun e => geo θ (P e) (G e)

/-- the same vectors in the frame -/
noncomputable def cf {r : ℕ} {I V : Type} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (y : V → EV (r + 5)) (P G : I → EV (r + 5)) (c : V ⊕ I) : FF r := θ.symm (cfg θ y P G c)

/-- t e = the value of g_e at q0, times a number > 0 that does not depend on e -/
noncomputable def lift {r : ℕ} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 g : EV (r + 5)) : ℝ := h0 ⬝ᵥ g / h0 ⬝ᵥ θ (one, 0)

/-- the value of P at the part h of g = h + t 1, h . h0 = 0 -/
noncomputable def ab {r : ℕ} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 P g : EV (r + 5)) : ℝ := P ⬝ᵥ g - lift θ h0 g * P ⬝ᵥ θ (one, 0)

/-- THE STRICT CONDITIONS of (13.2) -/
structure OC {r : ℕ} {I V J : Type} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 : EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (W Δ : ℝ) (y : V → EV (r + 5)) (P G : I → EV (r + 5)) : Prop where
  bd : ∀ c, Bd W (cf θ y P G c)
  ht : ∀ j, 0 < dg d q (cf θ y P G) j ∧ dg d q (cf θ y P G) j < Δ
  pin : ∀ j c, c ≠ q j → 0 < d.pin j (d.hgt j (cf θ y P G (q j))) (cf θ y P G c)
  inn : ∀ e, InnP W (pf θ (P e))
  up : ∀ e, 0 < lift θ h0 (geo θ (P e) (G e))
  s2 : ∀ e e', e' ≠ e → 0 < ab θ h0 (P e) (geo θ (P e') (G e'))
  s3 : ∀ e e', e' ≠ e → ab θ h0 (P e) (geo θ (P e) (G e)) * ab θ h0 (P e') (geo θ (P e') (G e')) < ab θ h0 (P e) (geo θ (P e') (G e')) * ab θ h0 (P e') (geo θ (P e) (G e))

/-- the vertices x of the facet h0 = 0 of the star P, with their table -/
structure Verts {m : ℕ} {I V : Type} [Fintype V] (h0 : EV m) (P : I → EV m) (x : V → EV m) (inc : V → I → Prop) : Prop where
  ne : ∀ f, x f ≠ 0
  h : ∀ f, h0 ⬝ᵥ x f = 0
  tab : ∀ e f, 0 ≤ P e ⬝ᵥ x f ∧ (P e ⬝ᵥ x f = 0 ↔ inc f e)
  gen : ∀ y, h0 ⬝ᵥ y = 0 → (∀ e, 0 ≤ P e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • x f

/-- the table has no double name, two second facets at each vertex, and a vertex on each second facet -/
structure Inc {I V : Type} (inc : V → I → Prop) : Prop where
  inj : ∀ f f', (∀ e, inc f e → inc f' e) → f = f'
  two : ∀ f, ∃ e e', e ≠ e' ∧ inc f e ∧ inc f e'
  ex : ∀ e, ∃ f, inc f e

/-! ## 3. The facts on the window that hold for all vectors with the strict conditions -/
/-- the heights in use -/
def Hts {J : Type} (Δ : ℝ) (D : J → ℝ) : Prop := ∀ j, 0 < D j ∧ D j < Δ

/-- the zeros of the pin j on the window list: the two sides at the column u j, its own caps, its own vector -/
def Tab {r nb : ℕ} {J C : Type} (d : Pd r J) (q : J → C) (A : Dat r J nb) (j : J) : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C) → Prop
  | .v t => ∃ (t' : Fin nb) (i : Fin (2 * A.hh + 1)), A.e t' = .inl i ∧ ((i : ℕ) : ℤ) = d.u j + A.hh ∧ (t.val = t' ∨ t.val + 1 = t')
  | .u _ => False
  | .cap k => k.elim
  | .p _ => False
  | .q _ => False
  | .l (.inl (.inl p)) => p.1 = j
  | .l (.inl (.inr _)) => False
  | .l (.inr c) => c = q j

/-- the same zero sets of forms >= 0, by names -/
def SameL {U E : Type} [AddCommGroup E] [Module ℝ E] (x x' : U → E) : Prop :=
  (∀ φ : Dual ℝ E, (∀ i, 0 ≤ φ (x i)) → ∃ φ' : Dual ℝ E, (∀ i, 0 ≤ φ' (x' i)) ∧ ∀ i, φ' (x' i) = 0 ↔ φ (x i) = 0) ∧
    ∀ φ : Dual ℝ E, (∀ i, 0 ≤ φ (x' i)) → ∃ φ' : Dual ℝ E, (∀ i, 0 ≤ φ' (x i)) ∧ ∀ i, φ' (x i) = 0 ↔ φ (x' i) = 0

/-- a member of the thin family -/
def thn {m : ℕ} {I : Type} (h0 : EV m) (c : (I → EV m) → I → ℝ) (P : I → EV m) : I → EV m := fun e => P e + c P e • h0

end PT4.Dm.W
