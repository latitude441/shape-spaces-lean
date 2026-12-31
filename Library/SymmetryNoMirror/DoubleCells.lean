/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryNoMirror.Defs
public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Library.Universal.Main
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp
public import Library.Restrict.Main
public import Library.RestrictNoNames.Wide
public import Library.RestrictNoNames.Same
public import Library.RestrictNoNames.Sym
public import Library.RestrictNoNames.Free

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE VALID CELLS OF THE DOUBLE HOST. Integer columns, zero cells of the named caps, three valid rows in each column, three valid columns in each row, the kernel of each vertex vector, distinct vectors, a chart that commutes with the half-turn.
A zero cell of a cap is valid (`Grid.nb0`). The caps of the right half are > 0 on the column -L, those of the left half on L, the free caps on both. A form that vanishes on the valid cells of two neighbouring columns (three rows in each) is a multiple of the side.

Notes on the statements. No polytope here.

=== STATEMENTS
* sideZ : Only six lemmas of the module are used and kept: `eC_zero` (zero cells of a cap between three columns), `quad3` (a quadratic with three roots is 0), `side_ker`, `side2`, `sideZ`, `side_ray` (the vector of a side of a polygon: from two values, its last coordinate, its zero cells, when two sides are parallel). The structure Fr2 and the double host are NOT in this file. Integer columns, zero cells of the named caps, three valid rows in each column, three valid columns in each row, the kernel of each vertex vector, distinct vectors, a chart that commutes with the half-turn.
-/

/-! # Symmetry no mirror: double cells

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Equi

export PT4.Red (T)

end PT4.Equi

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Equi

section

variable {Y κ φ : Type} {nR M N L : ℕ} {f : Y → ℕ → ℝ} {E : Y → κ → Ell} {idx : ℕ → ℕ} {σ : Y → Y} {w0 w1 : ℕ} {Z : Y → φ → Ell} {s' : φ → φ} {D ta tb : φ → ℕ}

/-- the zero cells of a side -/
theorem sideZ {n : ℕ} [NeZero n] {g : ℕ → ℝ} (hg : Inc1 n g) (hn : 3 ≤ n) (i t : ZMod n) : sv n g i.val (pt (g t.val)) = 0 ↔ t = i ∨ t = i + 1 := by
  rw [(sv_pt hg hn (ZMod.val_lt i) (ZMod.val_lt t)).2]
  have hi := ZMod.val_lt i
  have ei : i = ((i.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val i).symm
  have et : t = ((t.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val t).symm
  constructor
  · rintro (q | q | ⟨q, q'⟩)
    · exact Or.inl (ZMod.val_injective n q)
    · right; rw [et, q]; push_cast; rw [← ei]
    · right
      rw [et, q]
      have : ((i.val + 1 : ℕ) : ZMod n) = 0 := by rw [q']; exact ZMod.natCast_self n
      push_cast at this; rw [← ei] at this; rw [this]; simp
  · rintro (q | q)
    · exact Or.inl (by rw [q])
    · right
      by_cases a : i.val + 1 < n
      · left; rw [q, ei, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt a, ← ei]
      · right
        have a : i.val + 1 = n := by omega
        refine ⟨?_, a⟩
        rw [q, ei, ← Nat.cast_one, ← Nat.cast_add, a, ZMod.natCast_self, ZMod.val_zero]

end

end PT4.Equi
