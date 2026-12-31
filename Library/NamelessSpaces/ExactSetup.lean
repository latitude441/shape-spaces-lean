/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.ExactAut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: exact setup

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PT4.G (Cls)

open PT4Fin (IsFacet)

open PU6 (IsPolytope IsCombIso)

open PL.N2.Gl

open scoped Classical

/-! ### 1. The hypotheses of the steps hold together -/
theorem Host.Facts.mono {r : ℕ} {H : Host r} {b b' : ℕ} (F : H.Facts b) (h : b ≤ b') (big : 2 ^ (r + 8) * (b' + 1) ≤ H.N) : H.Facts b' := {
  fb := F.fb.trans h
  row := fun z => (F.row z).trans (by omega)
  col := fun x => (F.col x).trans (by omega)
  c1A := F.c1A, c1B := F.c1B, c2A := F.c2A, c2B := F.c2B
  c3A := fun x h => (F.c3A x h).trans (by omega)
  c3B := fun x h => (F.c3B x h).trans (by omega)
  c4A := fun x h' => (F.c4A x h').trans h
  c4B := fun x h' => (F.c4B x h').trans h
  d1 := fun k => (F.d1 k).trans h
  d2 := ⟨F.d2.1, F.d2.2.trans h⟩
  d3 := F.d3, d3A := F.d3A, d3B := F.d3B, e := F.e, f := F.f, big := big }

section

variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}

/--
SOURCE. the setup of Steps `st:kinds`, `st:cycles`, `st:sides`, `st:cube`, `st:flag` (Steps 4.a to 4.e): "Let `N_*` be large" with Lemma `lem:facts` and (eq:own).
HAND PROOF. `large_all` gives the large hosts and the bound `c` for the other facets; `lem_facts` gives the facts with a bound `b`. Both stay true with `max(b, c)`, and `N_*` is taken large for this number.
FIDELITY. here they hold together, for the same `b`, for the glued polytope of a carrier with a group. The number `b` and the data `Sr` come before `N`. -/
theorem steps_ex (C : Carrier ρ X V0) (hne : (Basic E0 H0).Nonempty) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (T : DatX ρ X V0) (y0 : Basic E0 H0) :
    ∃ (Sr : Src r) (b N0 : ℕ), ∀ N (hN : Sr.L + 10 ≤ N), N0 ≤ N → ∃ H : HostSys ρ T.D 40 0, N < Nat.card (Nm H) ∧ (Sr.host N hN).Facts b ∧
      ∀ P : Glued H, ∃ L : Large (Sr.host N hN) G (Nm H) (P.P y0) b, ∀ g, L.act g = sg C H g := by
  obtain ⟨Sr, c, K⟩ := large_all C hne hn T y0
  obtain ⟨b, hb⟩ := Src.lem_facts Sr
  refine ⟨Sr, max b c, 2 ^ (r + 8) * (max b c + 1), fun N hN big => ?_⟩
  obtain ⟨H, h1, h2⟩ := K N hN
  refine ⟨H, h1, (hb N hN (le_trans (Nat.mul_le_mul_left _ (by omega)) big)).2.2.1.mono (le_max_left _ _) big, fun P => ?_⟩
  obtain ⟨L, hL⟩ := h2 P
  exact ⟨{ L with oth := L.oth.trans (le_max_right _ _) }, hL⟩

end

end PL.N2.Ex
