/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.StepDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The window seen from its middle point, and the limit M -> infinity.
`tau_core`: tauv . v > 0 for all sides, rows and caps v of the window of a good shape. `far`: let Q e be forms with Q e 0 > 0 and P e = Q e + M Q e 0 tauv. If the numbers gI (fourth number 0) are good for the pins, then for all large M the numbers with `geo (P e) (G e)` are good, all P e are > 0 on sides, rows and caps, and P e 1 / P e 0 is not one of the columns u j.
Tauv . v = T((0,1),(0,18)) v is the value at the point (0,1;0,18). A side between the columns s < t has the value 1 + s t; it is <= 0 only if s <= -1/t < 0 < t, but there are columns in (-1,0) and (0,1). The last side has 25 - 1. A row side has 18 + r (r+1) > 0 or 64 - 18. A cap of the pin j has at least K (1 + u_j^2) + 18 - 7 a >= 400 + 18 - 19 > 0, because a, b <= 8/3. (far) Wv4 (hat g) is 0 on tauv, so P e . Wv4 (hat (G e)) = Q e . Wv4 (hat (G e)) and geo (P e) (G e) 3 = - (this number) / (Q e 0 (1 + M)) -> 0. `Good4` is open (`good4_open`). P e . v = Q e . v + M Q e 0 (tauv . v); the vectors v are continuous in the numbers (`x4_c`), so this goes to infinity. P e 1 / P e 0 = Q e 1 / (Q e 0 (1 + M)) -> 0, and u j is not 0.

Notes on the statements. For all forms Q e with Q e 0 > 0. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: limit

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Pe

export PT4.Red (T)

end PT4.Pe

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per Filter Topology

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C)

namespace PT4.Pe

open PT4.Fv (E5)

open PT4.Fb PT4.Pb

theorem tau0 : tauv 0 = 1 := rfl

theorem tau1 : tauv 1 = 0 := rfl

end PT4.Pe
