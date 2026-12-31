/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef
public import Library.FacetGeneric.Family
public import Library.FacetLists.Reg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The family form of the host lemma with regular vertices, `FamHostR`.
a function regular over Q has its value in L at a point over L. So `FServedR` gives `FServed` with the factor kap(y), and `FamHostR` gives `FamHost`.

Notes on the statements. `FamHostR` is a hypothesis for the theorem with the homeomorphism only; Theorem F without the homeomorphism needs `FamHost` only.

=== STATEMENTS
* FServedR, FGoodStarR, FamHostR : Definitions and one implication. `FServedR`, `FGoodStarR`, `FamHostR` are `FServed`, `FGoodStar`, `FamHost` with one clause changed: each vertex vector of the host is, up to a positive factor, a vector whose coordinates are regular functions of y.
-/

/-! # Facet family every type: regdef

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fr

open PT4.Fv PT4.Pa PT4.Fp

/-- `FServed` with vertices that are regular over Q up to positive factors -/
def FServedR {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I] (h : Basic E H → E5) (p : Basic E H → I → E5) : Prop :=
  ∃ (U S : Type) (_ : Fintype U) (_ : Fintype S) (x : Basic E H → U → E5) (f : Basic E H → S → E5) (Z : Option I ⊕ S → U → Prop),
    N ≤ Fintype.card U ∧ (∀ y, Pol (x y) (fct (h y) (p y) (f y))) ∧
    (∀ y g u, fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    ∀ (w : U → E5) (t : S → E5), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : E5 ≃ₗ[ℝ] E5) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L

/-- one box for all S, N and all regular families -/
def FGoodStarR {I : Type} [Fintype I] (h0 : E5) (p0 : I → E5) : Prop :=
  Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N : ℕ) (h : Basic E H → E5) (p : Basic E H → I → E5),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedR E H N h p

/-- THE FAMILY FORM WITH REGULAR VERTICES -/
def FamHostR : Prop := ∀ (I : Type) [Fintype I] (h0 : E5) (p0 : I → E5) (c : (I → E5) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → E5 | FGoodStarR h0 fun e => p e + c p e • h0})

end PT4.Fr
