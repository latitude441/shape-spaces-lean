/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyNameless.Wide
public import Library.MarkedFacetSteps.LockAddCore
public import Library.MarkedFacetSteps.LockLayout
public import Library.PerClass.Core
public import Library.Universal.Caps
public import Library.Universal.Lay
public import Library.MarkedFacetSteps.LockSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The base host of the construction in every dimension has a list of columns, a list of rows and the caps of the frame and of the arithmetic. Here the last two sizes N₁ (the last integer column) and M₁ (the last row) are free.
(1) `host_coreT`: the properties `Core` of the list (the rigidity of the frame: a host system with this table is, up to a linear bijection and positive factors, the list for some values of the unknown columns) are kept when T more rows are put at the end. Each new row has the same caps as the rows before it, so the ruler of the rows goes one step further, by induction on T.
(2) Each N₁ ≥ 2(k₀ + H) + 10 is 2(k₀ + H) + 10 + N, and each M₁ ≥ b₀ + H + 2 is b₀ + H + 2 + T, with natural numbers N, T.

Notes on the statements. No cited theorem. The numbers k₀, b₀ (the centre of the window) and H (its half width) do not depend on N₁ and M₁.

=== STATEMENTS
* host_coreT : the list of the base host keeps the properties `Core` with T more rows, T ≥ 0 arbitrary.
* np_all, mp_all : every pair N₁ ≥ 2(k₀ + H) + 10, M₁ ≥ b₀ + H + 2 is of the form above.
-/

/-! # Hosts of every large size: the frame with free sizes -/

open Module

namespace PaperM

open PT4.Dim (Base F5 FF Ix TL)
open PT4.Dim.K (Mx plane ok_valid)
open PT4.Red (Poly T)
open PT4.Arith (mm col pt Ell Ix0)
open PT4.Per (XF)
open PT4.Gf (ES)

section
variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}

/-- the list of the base host keeps the properties `Core` with T more rows -/
theorem host_coreT (h : HostInput E x vm mw H) (N T : ℕ) : PT4.Per.Core (Np I K R H N) (Mp I K R Wn H + T) (plw (Dw Wn E H N) (pw I K R mw H)) (colP E x vm mw H N) (capP E x vm mw H N) :=
  PT4.Fw.rows (host_core h N) T

/-- each N₁ ≥ 2(k₀ + H) + 10 is one of the numbers of this file -/
theorem np_all {N1 : ℕ} (h : 2 * (kz I K R H + H) + 10 ≤ N1) : ∃ N, Np I K R H N = N1 := ⟨N1 - (2 * (kz I K R H + H) + 10), by unfold Np; omega⟩
/-- each M₁ ≥ b₀ + H + 2 is one of the numbers of this file -/
theorem mp_all {M1 : ℕ} (h : bz I K R Wn H + H + 2 ≤ M1) : ∃ T, Mp I K R Wn H + T = M1 := ⟨M1 - (bz I K R Wn H + H + 2), by unfold Mp; omega⟩

end
end PaperM
