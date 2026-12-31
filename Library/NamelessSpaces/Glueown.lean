/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatF
public import Library.NamelessSpaces.StarOwn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the choices of Sections 3.2 and 4.1. This file contains one definition and no theorem.

The record lists all choices from which the polytopes P_y are built: the names of V_0 as G x Q, the names of the facet forms and of the cuts, the cuts with the formulas of the paper, their coefficient lists, the polytope K_y with its vertices and its one table, the region U_v, and the hosts. The hosts are taken from the construction of the companion paper with one shape for all sizes, so that the size can be chosen last. That such choices exist is proved in another file.

=== STATEMENTS
* DatX : The record of all choices for the polytopes P_y over S, with hosts from the construction of the companion paper for all sizes.
-/

/-! # Nameless spaces: glueown

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PL.N2.St

open PL.N2.St (xK)

open PT4.Dm (EV Pol fct)

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PT4.Gf (av)

open PT4.Jc (CombJ Edg capJ)

open PT4.Jc (HstJ GeoJ Tb)

open PT4.Mf (chM hm)

open PT4.Syd (FServedG)

open PT4.Syd (sh)

open PT4Fin (hom Eh IsFacet)

open PU6 (IsPolytope IsFace IsCombIso)

open scoped Classical

open PL.N2.St (FServedX)

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

/-- ALL CHOICES: the names `V₀ = G × Q`; the names `P` of the facet forms and of the cuts, and those (`I v`) of the forms at a corner; the cuts `D` of the paper; their vectors `A y p`, `B y v` in `R^(d+1)`;
the polytope `K_y` with the vertices outside `V₀` and the vertices of the `P_v`; the region `U_v`; the hosts, in the strong sense: from the construction of the companion paper, one shape for all numbers `N₁, M₁` -/
structure DatX (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (V0 : Set V) where
  Q : Type
  [fQ : Fintype Q]
  φ : G × Q → V
  φi : Function.Injective φ
  φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v
  φg : ∀ g p, φ (sh g p) = g • φ p
  P : Type
  [fP : Fintype P]
  I : G × Q → Type
  [fI : ∀ v, Fintype (I v)]
  r : ∀ v, I v → P
  ri : ∀ v, Function.Injective (r v)
  D : CutData G X V0
  ν : P → FN D
  νi : Function.Injective ν
  νF : ∀ F : Fa X, ∃ p, ν p = .inl F.1
  νc : ∀ p, (∃ v, ν p ∈ IN D (φ v)) ∨ ∃ F : Fa X, ν p = .inl F.1
  A : Basic E0 H0 → P → EV (m + 2)
  hA : ∀ p y z, fm ρ D (ν p) y z = A y p ⬝ᵥ chM (m + 1) z
  hI : ∀ v p', p' ∈ IN D (φ v) ↔ ∃ i, ν (r v i) = p'
  B : Basic E0 H0 → G × Q → EV (m + 2)
  hB : ∀ v y z, hv D 40 (φ v) y z = B y v ⬝ᵥ chM (m + 1) z
  W : G × Q → Type
  [fW : ∀ v, Fintype (W v)]
  xx : Basic E0 H0 → ∀ v, W v → EV (m + 2)
  polK : ∀ y, Pol (xK (fun b => hm (X y) b.1) (xx y) : Au V0 ⊕ (Σ v, W v) → EV (m + 2)) (Sum.elim (A y) (B y))
  tA : ∀ y p (b : Au V0), A y p ⬝ᵥ hm (X y) b.1 = 0 → ∃ F : Fa X, ν p = .inl F.1
  tB1 : ∀ y v (b : Au V0), B y v ⬝ᵥ hm (X y) b.1 ≠ 0
  tB2 : ∀ y v a, B y v ⬝ᵥ xx y v a = 0
  hU : ∀ y v z, z ≠ 0 → B y v ⬝ᵥ z ≤ 0 → (∀ i, 0 ≤ A y (r v i) ⬝ᵥ z) → 0 < z 0 ∧ (∀ p, (∀ i, r v i ≠ p) → 0 < A y p ⬝ᵥ z) ∧ ∀ v', v' ≠ v → 0 < B y v' ⬝ᵥ z
  srv : ∀ v, FServedX E0 H0 (fun y => B y v) fun y i => A y (r v i)

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

end

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

attribute [instance] DatX.fQ DatX.fP DatX.fI DatX.fW

end

end PL.N2.Gl
