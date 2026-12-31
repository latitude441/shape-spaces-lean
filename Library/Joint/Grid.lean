/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Joint.Sys
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Joint.Lattice
public import Library.Classes.Grid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

ALL JOINS HAVE ONE FACE LATTICE. Two systems A, A' with the same further places (codes) and the same signs, joined with one shifted weak system B, give polytopes with the same face lattice by the identity of the vertex set.
Let n0 = N1 + |S| + 51, so the column n0-1 is the integer N1+50.
Left part (columns < n0): the caps of B are > 0; two caps of A by the grid condition of A; a hole of A has x < N1 and z < M1, a hole of a host cap has x > T1+NB or z > T2+MB; two host caps by `sep1`, because these columns are integers or lie at places 3, 7 mod 12. Right part (columns >= n0-2): the columns are the same numbers. The caps of A are > 0 there. The caps of B and the host caps with constant columns are the same ellipses; a host cap on the columns u-1, u, u+1 is the same if u-1 >= N1+|S|, and else it is > 0 at the columns >= n0-2 > u+1.

Notes on the statements. `PU6.IsCombIso` is the definition. No cited theorem, no table.

=== STATEMENTS
* GA, sameJ : A cell is a pair (x,z), x in {0,..,N1} or in a finite set X of further columns (numbers between 0 and N1 that are no integers), z in {0,..,M1}; it stands for the point (x, x^2, z, z^2) of R^4. A cap is a function la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0; its hole is the set where it is negative. The host construction adds 100 columns, 100 rows and nine kinds of integer caps and gives a 4-polytope `pol`; its vertices are the sides of the two polygons with vertices on the parabola and all caps. A cell is valid if no cap is negative there.
* posB : The caps of B are positive at the first columns
-/

/-! # Joint: grid

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

open PT4.Cls (Sys0 VV EE Qc gv Same Grid XS Fr Od Nb Rf Cd Inc1 EE_cap good_XS card_XS col_code cd_od cd_eq next_code first_code rf_of sep1 bord c0_same iC vl_even)

open PT4.Cls.J (GridL lattice_loc)

namespace PT4.Face.J

section

variable {ι β : Type} {N1 M1 NB MB T1 T2 c : ℕ} {S : Finset ℕ} {fr fr' : ℤ → ℝ} {XB : Finset ℝ} {A A' : ι → Ell} {B : β → Ell}

/-- the grid of a system A -/
abbrev GA (N1 M1 : ℕ) (S : Finset ℕ) (fr : ℤ → ℝ) (A : ι → Ell) : Prop :=
  Grid (N1 + S.card + 100 + 1) (mm M1) (col N1 (XS S fr)) (fun k => (k : ℝ)) (EE N1 M1 S.card (XS S fr) A)

/-- the caps of B are positive at the first columns -/
theorem posB (h : Fr fr) (hS : ∀ p ∈ S, p < N1) (hB : Good NB XB) (hT : Big N1 M1 T1 T2 B) (j : β) {t : ℕ} (ht : t < N1 + S.card + 51) (r : ℝ) :
    0 < (sh T1 T2 (B j)).F (col (T1 + NB) (XJ T1 (XS S fr) XB) t) r := by
  have := col_le (good_XS h hS) hB hT.h1 (t := t) (q := 50) (by omega) (by rw [card_XS h]; omega)
  exact hT.far j _ _ (Or.inl (by push_cast at this ⊢; linarith))

/-- THE SIGNS of two joins are equal at all cells -/
theorem sameJ (h : Fr fr) (h' : Fr fr') (hS : ∀ p ∈ S, p < N1) (hA : Sys0 N1 M1 (XS S fr) A) (hA' : Sys0 N1 M1 (XS S fr') A')
    (SA : Same (N1 + S.card + 100 + 1) (mm M1) (col N1 (XS S fr)) (fun k => (k : ℝ)) (col N1 (XS S fr')) (fun k => (k : ℝ)) (EE N1 M1 S.card (XS S fr) A) (EE N1 M1 S.card (XS S fr') A'))
    (hB : SysJ NB MB XB B) (hT : Big N1 M1 T1 T2 B) (hc : (XJ T1 (XS S fr) XB).card = c) :
    Same (T1 + NB + c + 100 + 1) (mm (T2 + MB)) (col (T1 + NB) (XJ T1 (XS S fr) XB)) (fun k => (k : ℝ)) (col (T1 + NB) (XJ T1 (XS S fr') XB)) (fun k => (k : ℝ))
      (EE (T1 + NB) (T2 + MB) c (XJ T1 (XS S fr) XB) (CJ T1 T2 A B)) (EE (T1 + NB) (T2 + MB) c (XJ T1 (XS S fr') XB) (CJ T1 T2 A' B)) := by
  subst hc
  have hX := good_XS h hS
  have hX' := good_XS h' hS
  have cX := card_XS h S
  have cX' := card_XS h' S
  have cc : (XS S fr').card = (XS S fr).card := by rw [cX, cX']
  have t1 := hT.h1
  have cJ := card_XJ hX hB.hX (by omega : N1 ≤ T1)
  have cJ' := card_XJ hX' hB.hX (by omega : N1 ≤ T1)
  intro κ t r ht hr
  have ht1 : t < nn (T1 + NB) (XJ T1 (XS S fr) XB) := ht
  have ht1' : t < nn (T1 + NB) (XJ T1 (XS S fr') XB) := by simp only [nn, cJ', cc, ← cJ]; exact ht
  have pp : ∀ {a b : ℝ}, 0 < a → 0 < b → (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) := fun a b =>
    ⟨⟨fun k => absurd k (not_lt.2 a.le), fun k => absurd k (not_lt.2 b.le)⟩, ⟨fun k => absurd k a.ne', fun k => absurd k b.ne'⟩⟩
  rcases κ with (i | j) | d
  · show ((A i).F (col (T1 + NB) (XJ T1 (XS S fr) XB) t) r < 0 ↔ (A' i).F (col (T1 + NB) (XJ T1 (XS S fr') XB) t) r < 0) ∧ ((A i).F (col (T1 + NB) (XJ T1 (XS S fr) XB) t) r = 0 ↔ (A' i).F (col (T1 + NB) (XJ T1 (XS S fr') XB) t) r = 0)
    by_cases q : t < N1 + S.card ∧ r < M1
    · rw [col_left hX hB.hX t1 (by simp only [nn]; omega), col_left hX' hB.hX t1 (by simp only [nn]; omega)]
      exact SA (.inl i) t r (by omega) (by simp only [mm]; omega)
    · have q' : N1 + S.card ≤ t ∨ M1 ≤ r := by omega
      refine pp (hA.I1 i _ _ ?_) (hA'.I1 i _ _ ?_)
      · exact q'.imp (fun q => col_ge hX hB.hX t1 (by omega) ht1) (fun q => by exact_mod_cast q)
      · exact q'.imp (fun q => col_ge hX' hB.hX t1 (by omega) ht1') (fun q => by exact_mod_cast q)
  · show ((sh T1 T2 (B j)).F (col (T1 + NB) (XJ T1 (XS S fr) XB) t) r < 0 ↔ (sh T1 T2 (B j)).F (col (T1 + NB) (XJ T1 (XS S fr') XB) t) r < 0) ∧ ((sh T1 T2 (B j)).F (col (T1 + NB) (XJ T1 (XS S fr) XB) t) r = 0 ↔ (sh T1 T2 (B j)).F (col (T1 + NB) (XJ T1 (XS S fr') XB) t) r = 0)
    rcases Nat.lt_or_ge t (N1 + S.card) with q | q
    · exact pp (posB h hS hB.hX hT j (by omega) _) (posB h' hS hB.hX hT j (by omega) _)
    · rw [col_right hX hX' hB.hX t1 cc (by omega) ht1]; exact ⟨Iff.rfl, Iff.rfl⟩
  · exact c0_same (good_XJ hX hB.hX (by omega)) (good_XJ hX' hB.hX (by omega)) (by rw [cJ, cJ', cc]) ht1
      (xi_J hX hX' hB.hX t1 cc (fun t ht => cd_eq h h' hS (by simp only [nn] at ht; omega)) ht1) d.2 r

end

end PT4.Face.J
