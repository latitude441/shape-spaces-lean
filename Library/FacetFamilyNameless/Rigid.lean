/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyNameless.Sym
public import Library.FacetGeneric.Family
public import Library.RestrictNoNames.Same
public import Library.Classes.Model
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Main
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A HOST WITH A WINDOW, WIDE AGAINST ITS ROWS AND CAPS AND AGAINST A NUMBER OF FURTHER VERTICES, HAS NO LINEAR MAP TO ITSELF OR TO ANOTHER HOST OF ITS FAMILY BESIDES THE FACTORS. `Host.rig`: let P_y, P_y' contain the hosts of the points y, y' of the family and further vertices z, z' (as many as W'). If a linear injective map sends each vertex ray of P_y to a vertex ray of P_y' by ANY bijection of the vertices, then y = y' and the map is a positive factor.
The vectors W of the window are caps with mu > 0, so all vertices of the host are the vectors of ONE system with the caps C, D, W. The cells of the last row (row M1 + 100) and of the last column, and those of the first and last row at the columns N1, N1 + 1, are valid: no cap of the system has a hole there by (I1), and no filler cap by `PT4.Cls.bord`. Each such cell form is >= 0 on the host and 0 at a side vector of its column. So it is > 0 on the further vertices (hypothesis `pz`: they are on none of the facets of the host). With `not_plane` they are not in the plane of the column sides; now `same_lin` gives X = X' or the reflection of X in X'. The reflection is not possible, as X and X' are in the left half and not empty. So all columns are equal, hence y = y' (`Host.dist`), and `sym_lin` gives the factor.

Notes on the statements. `pz` and `qz` say: a further vertex is on no facet of the host that has a vertex of the core, and it is no convex combination of the host. No cited theorem.

=== STATEMENTS
* okB : The cells of the last row, of the last column, and of the first row at the columns >= N1 are valid
-/

/-! # Facet family nameless: rigid

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fw

export PT4.Red (T)

end PT4.Fw

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per PT4.Nls PT4.Ng

open PT4.Cls (VV EE gv gvec okc Incc Inc1 T_A PG sv sv_pt)

open PT4.Face.J (SysJ)

namespace PT4.Fw

open PT4.Fv (E5)

open PT4.Fb (Host)

section

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- the cells of the last row, of the last column, and of the first row at the columns >= N1 are valid -/
theorem okB (hA : SysJ N1 M1 X C) (h : X.card = c) {t r : ℕ} (ht : t < N1 + c + 100 + 1) (hr : r ≤ M1 + 100) (k : r = M1 + 100 ∨ (N1 + c ≤ t ∧ (t = N1 + c + 100 ∨ r = 0))) :
    okc N1 M1 c X C (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) := by
  subst h
  have hg : PT4.Arith.Good N1 X := hA.hX
  have vt : (t : ZMod (N1 + X.card + 100 + 1)).val = t := ZMod.val_cast_of_lt ht
  have vr : (r : ZMod (mm M1)).val = r := ZMod.val_cast_of_lt (by simp only [mm]; omega)
  intro κ
  rw [vt, vr]
  rcases κ with i | d
  · refine (hA.I1 i _ _ ?_).le
    rcases k with k | k
    · right; rw [k]; push_cast; linarith
    · left
      obtain ⟨j, rfl⟩ : ∃ j, t = N1 + X.card + j := ⟨t - (N1 + X.card), by omega⟩
      rw [col_big hg j (by omega)]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  · obtain ⟨d, od⟩ := d
    show 0 ≤ (cap0 N1 M1 X d).F _ _
    by_contra q
    have ht' : t < nn N1 X := by simp only [nn]; omega
    have b := PT4.Cls.bord (cell hg ht') (fun e => by
      have z : t = 0 := by omega
      have w := xi_int 0
      have z0 : col N1 X t = 0 := by
        rw [z]; exact (colu_c (C := fun e : Empty => e.elim) (⟨hg, fun e => e.elim⟩ : Wk N1 X _) rfl).zero
      rw [z0]
      simpa using w.le) ((c0_signs hg od ht' r).1 (not_le.1 q)) od

    omega

end

end PT4.Fw
