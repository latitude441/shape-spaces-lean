/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutStar
public import Library.NamelessSpaces.HostOwn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: hosts of every large size, in Section 4.1. Written from the Lean proof.

The definition states the property of the preceding definition for families of stars in R^m with m = r + 5 for some r. If m is written as r + 5, the number r is determined by m, and the change of the names of the coordinates is the identity.

=== STATEMENTS
* servedX_iff : For stars in R^(r+5) the property that is stated for a general dimension m is the property that is stated for r.
-/

/-! # Nameless spaces: star own

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.St

open PT4.Dm PT4.Fp PT4.Jc PT4.Syd PT4.Gf

open PT4.Fdm (TabR TabR.rel tab_open)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5 dns)

open PT4.Pa (iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

/-- hosts in the strong sense, for families of stars in `ℝ^m`, `m = r + 5` -/
def FServedX {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ (r : ℕ) (e : r + 5 = m), PT4.Fdm.W.Big.FServedO E H (fun y a => h y (Fin.cast e a)) fun y i a => p y i (Fin.cast e a)

theorem servedX_iff {r : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I : Type} [Fintype I] {h : Basic E H → EV (r + 5)} {p : Basic E H → I → EV (r + 5)} : FServedX E H h p ↔ PT4.Fdm.W.Big.FServedO E H h p :=
  ⟨fun ⟨r', e, k⟩ => by obtain rfl : r' = r := by omega
                        exact k, fun k => ⟨r, rfl, k⟩⟩

end PL.N2.St
