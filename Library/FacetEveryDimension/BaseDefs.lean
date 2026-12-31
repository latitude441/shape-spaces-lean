/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetKAllDim.Win
public import Library.FacetGeneric.Family

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

This file has definitions only.

Notes on the statements. `gbase n m f g E ok`: the base of the columns f 0 < .. < f (n-1), the rows g 0 < .. < g (m-1) and the caps E: sides of the two polygons, the forms T(f t, g c) at the cells, the set ok of cells. `MovFam`: the family of bases B s, s in S, of (4.1), after an affine change of the columns and rows such that the window is round (0,0): k0 = b0 = 0. The columns f s move with s, the rows g and the set ok do not. The numbers x s a and all integers j with |j| <= 2q+3 are columns with a fixed index, and there are no other columns in the range |.| <= 2q+3; the same for the integers and the rows. The caps are > 0 at all cells of the range 2q+3 (B1); no cell of ok lies in the range q (`av`). `good`, `dist` = (B2). `rig` = the lock (B3): the forms at the cells of ok alone give one s' and one linear isomorphism. `ne`: different members are not equivalent. The far columns are not integers after the change; nothing is said about them. n > N gives more than N vertices. `FamilyBase`: S = Basic E H is ANY non-empty basic set over Q, the numbers x are regular over Q, each lies between two neighbouring integers that do not depend on s, and their order and coincidences do not depend on s. `FamilyList`: a finite list s = 1..k of algebraic numbers. `KnS`: the order of recovery `Base.Kn`, with a set ZZ of zero sets that are not used in the place of one marked facet. `LockSet`: the system y is asked for the forms T only whose zero set is not in ZZ. `Whole`: the list L s : Lam -> FF r depends on s. The window list is the list `vec` of the base of the columns and rows from -h to h (closing chords included) without caps, with s_i, 1-s_i and L s. If the window lists have one lattice (`OneLat`: the same zero sets of forms >= 0, by names), then the whole lists have one lattice.

=== STATEMENTS
* LockSet, Whole : Definitions for the base of a host with columns that move, over m members: the order of recovery `KnS`, the statement `LockSet` of the lock, the family of bases `MovFam` with the statements `FamilyBase` and `FamilyList`, one face lattice of two lists `OneLat`, the point `pnt`, the place of a window in a base `Place`, the box `Box`, the whole list `wlist`, and the statement `Whole`. Nothing is proved.
-/

/-! # Facet every dimension: base defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dm

export PT4.Red (T)

end PT4.Dm

open Module

namespace PT4.Dm

open PT4.Dim (Base F5 FF Ix Vtx)

open PT4.Dim.K (GoodK RigFor bv)

open PT4.Cls (Grid Same gvec PG)

open PT4.Arith (Ell pt)

open PT4.Red (T)

open PT4.Ari (Basic)

open PT4.Fp (Reg)

section

variable {n m r : ℕ} {κ Λ : Type}

/-- the order in which the vectors and the points are recovered; ZZ = the zero sets of the points that are not used -/
inductive KnS (B : Base n m κ) (L : Λ → FF r) (ZZ : Set (Set (Ix n m κ r Λ))) : Ix n m κ r Λ ⊕ Dual ℝ (FF r) → Prop
  | base (i : Ix n m κ r Λ) (h : ∀ a, i ≠ .l a) : KnS B L ZZ (.inl i)
  | cell (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) (h : B.valid L t c S) : KnS B L ZZ (.inr (PT4.Dim.TL (B.A t c) S))
  | vec (a : Λ) (P : Set (Dual ℝ (FF r))) (h : ∀ T ∈ P, KnS B L ZZ (.inr T)) (h' : ∀ T ∈ P, T (L a) = 0)
      (det : ∀ e : FF r, (∀ T ∈ P, T e = 0) → ∃ l : ℝ, e = l • L a) : KnS B L ZZ (.inl (.l a))
  | pin (T : Dual ℝ (FF r)) (P : Set (Ix n m κ r Λ)) (h0 : ∀ i, 0 ≤ T (B.vec L i)) (hT : T ≠ 0) (hZ : {i | T (B.vec L i) = 0} ∉ ZZ)
      (h : ∀ i ∈ P, KnS B L ZZ (.inl i)) (h' : ∀ i ∈ P, T (B.vec L i) = 0) (det : ∀ H : Dual ℝ (FF r), (∀ i ∈ P, H (B.vec L i) = 0) → ∃ l : ℝ, H = l • T) :
      KnS B L ZZ (.inr T)

end

/-- PART 9 (a statement) -/
def LockSet : Prop :=
  ∀ (n m r : ℕ) (κ Λ : Type) (B : Base n m κ) (L : Λ → FF r) (ZZ : Set (Set (Ix n m κ r Λ))), GoodK B → B.C1 L → B.C2 L → (∀ Z ∈ ZZ, ∀ i ∈ Z, ∃ a, i = .l a) → (∀ a, KnS B L ZZ (.inl (.l a))) →
    ∀ (E' : Type) [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'], finrank ℝ E' = 5 + r → ∀ (y : Ix n m κ r Λ → E') (F : Dual ℝ (FF r) → Dual ℝ E'),
      (∀ T, Vtx (B.vec L) T → {i | T (B.vec L i) = 0} ∉ ZZ → ∀ i, 0 ≤ F T (y i) ∧ (F T (y i) = 0 ↔ T (B.vec L i) = 0)) →
      (RigFor B y fun t c S => F (PT4.Dim.TL (B.A t c) S)) →
      ∃ Φ : FF r ≃ₗ[ℝ] E', ∀ i, ∃ l : ℝ, 0 < l ∧ Φ (B.vec L i) = l • y i

/-! ## Part 7: the base with a moving window -/
/-- the base of the columns f, the rows g and the caps E -/
noncomputable def gbase {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) : Base n m κ where
  v i := gvec n m f g E (.inl i)
  u i := gvec n m f g E (.inr (.inl i))
  cap k := (E k).vec
  A t c := PT4.Arith.TL (pt (f t.val)) (pt (g c.val))
  ok := ok

/-- a family of bases with one window round (0,0) whose columns x s a move with s -/
structure MovFam {S α κ : Type} (n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (E : S → κ → Ell) (ok : ZMod n → ZMod m → Prop) (x : S → α → ℝ) (q : ℕ) : Prop where
  grid : ∀ s, Grid n m (f s) g (E s)
  same : ∀ s s', Same n m (f s) g (f s') g (E s) (E s')
  good : ∀ s, GoodK (gbase n m (f s) g (E s) ok)
  dist : ∀ s, (gbase n m (f s) g (E s) ok).Dist
  /-- the lock (B3) -/
  rig : ∀ s (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = 5 → ∀ (y : ZMod n ⊕ ZMod m ⊕ κ → V) (F : ZMod n → ZMod m → Dual ℝ V),
    (∀ t c, ok t c → ∀ i, 0 ≤ F t c (y i) ∧ (F t c (y i) = 0 ↔ (gbase n m (f s) g (E s) ok).A t c (bv (gbase n m (f s) g (E s) ok) i) = 0)) →
      ∃ s', ∃ Ψ : F5 ≃ₗ[ℝ] V, ∀ t c, ok t c → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c (Ψ e) = k * (gbase n m (f s') g (E s') ok).A t c e
  ne : ∀ s s', s ≠ s' → ∀ (Φ : F5 →ₗ[ℝ] F5) (l : ZMod n ⊕ ZMod m ⊕ κ → ℝ), (∀ i, 0 < l i) → ¬ ∀ i, Φ (bv (gbase n m (f s) g (E s) ok) i) = l i • bv (gbase n m (f s') g (E s') ok) i
  /-- no cell of ok in the window -/
  av : ∀ s t c, ok t c → (q : ℝ) < |f s t.val| ∨ (q : ℝ) < |g c.val|
  /-- the caps are > 0 in the window and round it -/
  caps : ∀ s k t c, t < n → c < m → |f s t| ≤ 2 * q + 3 → |g c| ≤ 2 * q + 3 → 0 < (E s k).F (f s t) (g c)
  int : ∀ j : ℤ, |j| ≤ 2 * q + 3 → ∃ t, t < n ∧ ∀ s, f s t = j
  mov : ∀ a, ∃ t, t < n ∧ ∀ s, f s t = x s a
  row : ∀ j : ℤ, |j| ≤ 2 * q + 3 → ∃ c, c < m ∧ g c = j
  onlyc : ∀ s t, t < n → |f s t| ≤ 2 * q + 3 → (∃ j : ℤ, ∀ s', f s' t = j) ∨ ∃ a, ∀ s', f s' t = x s' a
  onlyr : ∀ c, c < m → |g c| ≤ 2 * q + 3 → ∃ j : ℤ, g c = j
  bdc : ∀ s, f s 0 < -(2 * q + 3) ∧ 2 * q + 3 < f s (n - 1)
  bdr : g 0 < -(2 * q + 3) ∧ 2 * q + 3 < g (m - 1)

/-- PART 7 (a statement), for each non-empty basic set over Q -/
def FamilyBase : Prop :=
  ∀ (s : Type) [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)), (Basic E0 H0).Nonempty → ∀ (α : Type) [Finite α] (x : Basic E0 H0 → α → ℝ), (∀ a, Reg E0 H0 fun y => x y a) →
    ∀ z : α → ℤ, (∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1) → (∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') → ∀ q N : ℕ, (∀ y a, |x y a| < 2 * q + 3) →
      ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (f : Basic E0 H0 → ℕ → ℝ) (g : ℕ → ℝ) (E : Basic E0 H0 → κ → Ell) (ok : ZMod n → ZMod m → Prop), N < n ∧ MovFam n m f g E ok x q

/-! ## Part 8: one lattice of the whole list -/
/-- the lists x s have one lattice: the zero sets of the forms that are >= 0 on x s do not depend on s -/
def OneLat {S ι V : Type} [AddCommGroup V] [Module ℝ V] (x : S → ι → V) : Prop :=
  ∀ s s' (φ : Dual ℝ V), (∀ i, 0 ≤ φ (x s i)) → ∃ φ' : Dual ℝ V, (∀ i, 0 ≤ φ' (x s' i)) ∧ ∀ i, φ' (x s' i) = 0 ↔ φ (x s i) = 0

/-- the value at the point (p, q; τ) -/
noncomputable def pnt {r : ℕ} (p q : ℝ × ℝ) (τ : Fin r → ℝ) : Dual ℝ (FF r) := (PT4.Arith.TL p q).coprod (∑ j, τ j • LinearMap.proj j)

/-- PLACE (5.10) (i): where an element of L s is <= 0, the point is strictly under the chords of the columns and rows -h, h -/
def Place {S κ Λ : Type} {r : ℕ} (n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (E : S → κ → Ell) (L : S → Λ → FF r) (h : ℝ) : Prop :=
  ∀ s (p q : ℝ × ℝ) (τ : Fin r → ℝ), PG n (f s) p → PG m g q → (∀ k, 0 ≤ T p q (E s k).vec) → (∀ j, 0 ≤ τ j ∧ τ j ≤ 1) → ∀ i, pnt p q τ (L s i) ≤ 0 → p.2 < h ^ 2 ∧ q.2 < h ^ 2

/-- the columns t0, .., t0+nb-1 are those from -h to h, for each s; the same for the rows -/
structure Box {S : Type} (n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (h : ℝ) (t0 nb r0 mb : ℕ) : Prop where
  hn : 3 ≤ nb
  hm : 3 ≤ mb
  tn : t0 + nb ≤ n
  rm : r0 + mb ≤ m
  c : ∀ s, f s t0 = -h ∧ f s (t0 + (nb - 1)) = h
  r : g r0 = -h ∧ g (r0 + (mb - 1)) = h

/-- the window list: sides of the box, its two closing chords, s_i, 1 - s_i, L s -/
noncomputable def wlist {S Λ : Type} {r : ℕ} (f : S → ℕ → ℝ) (g : ℕ → ℝ) (t0 nb r0 mb : ℕ) (L : S → Λ → FF r) (s : S) : Ix nb mb Empty r Λ → FF r :=
  (gbase nb mb (fun t => f s (t0 + t)) (fun c => g (r0 + c)) (fun e : Empty => e.elim) fun _ _ => True).vec (L s)

/-- PART 8 (a statement) -/
def Whole : Prop :=
  ∀ (S α κ Λ : Type) [Finite κ] [Finite Λ] (n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (E : S → κ → Ell) (ok : ZMod n → ZMod m → Prop) (x : S → α → ℝ) (q : ℕ), MovFam n m f g E ok x q →
    ∀ (h : ℝ), 0 < h → h ≤ 2 * q + 3 → ∀ t0 nb r0 mb : ℕ, Box n m f g h t0 nb r0 mb → ∀ (r : ℕ) (L : S → Λ → FF r), Place n m f g E L h →
      OneLat (wlist f g t0 nb r0 mb L) → OneLat fun s => (gbase n m (f s) g (E s) ok).vec (L s)

end PT4.Dm
