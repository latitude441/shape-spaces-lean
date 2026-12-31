/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

WORDS. D = d - 1 >= 2. For an edge l with the D forms H_(tri l i) and the parameter t_l (0 and 1 at its two ends) the cuts are E^r_l = sum_i a^r_i H_(tri l i) - e (s + k_r t_l), r = 1..4, k = c (0, 1, 2, q), q the number of the state (`Ecut`, `kap`). The cap of a corner is h_v = sum_m H_(Hv v m) - 40 e s (`hcap`); the number 40 serves for each D. `rr C v` = the names of the forms at the corner v: its D + 1 forms and the four cuts of each of its D edges. `cutA` = all forms of the capped cone, `zf` = their zeros at the bottom vertices, `adj` = joined by an edge. `hz D` = y_0 + .. + y_D - 40 y_(D+1), `LS q τ` = the forms y_m and sum_i τ^a_(r i) y_(q a i) - y_(D+1): the limit star of a corner.

Notes on the statements. Definitions only.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: cut defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Dm

namespace Ct

variable {D : ℕ} {G N L B : Type}

/-- the cap of a corner -/
def hcap (C : Comb D G N L B) (H : N → EV (D + 2)) (s : EV (D + 2)) (e : ℝ) (v : G) : EV (D + 2) := ∑ m, H (C.Hv v m) - (40 * e) • s

/-- the ends of an edge -/
def adj (C : Comb D G N L B) (v w : G) : Prop := ∃ l, (v = C.e0 l ∧ w = C.e1 l) ∨ (v = C.e1 l ∧ w = C.e0 l)

/-- the cap form of the limit star -/
def hz (D : ℕ) : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (D + 1) => 1) (-40)

end Ct

end PT4.Dm
