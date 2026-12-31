/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StrongShape

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the properties (H1), (H2) and (H3) of hosts in Section 2.4. This file contains two definitions and no theorem.

Hosts says that given vectors x(y,u), regular in y, are the vertex vectors of hosts for a family of stars (h_y; p_(y,e)). (H1) They are the vertex vectors of the cone over a polytope whose facets are given by -h_y, the p_(y,e) and further forms, with one table for all y. (H2) The further forms are >= 0 on the set h_y = 0, p_(y,e) >= 0, and a vertex on h_y = 0 is determined by the facets p_(y,e) through it. (H3) If vectors w(u) and forms have the signs and zeros of the table on the further facets, then the w(u) are, up to a linear bijection and positive factors, the vectors for one point y. The clause on fields is added: the coordinates of y are in each field that contains the coordinates of the w(u).
RegMap says that the matrix of a family of linear bijections has regular entries.

=== STATEMENTS
* Hosts : The vectors x(y,u) are vertex vectors of hosts for the family of stars (h_y; p_(y,e)), with the properties (H1), (H2) and (H3) and with the clause on fields.
* RegMap : The images of the standard basis under a family of linear bijections have regular coordinates.
-/

/-! # Nameless spaces: host strong

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W.Big

open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls PT4.Fdm.W

open PT4.Dim (F5 FF Ix Base one)

open PT4.Arith (Ell)

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

open PT4.Pa (iv eqm)

/-- THE VECTORS x y u ARE VERTEX VECTORS OF HOSTS for the family of stars (h y; p y): (H1) the x y u are the vertex vectors of the cone over a polytope whose facets are given by -h y, the p y e and further forms f y σ, with one table Z for all y, and they are regular in y;
(H2) the f y σ are non-negative on {h y = 0, p y e ≥ 0}, and a vertex on h y = 0 is known from its facets p y e; (H3) the lock: the facets f σ alone force the vectors to be those of one y, up to a linear bijection and positive factors, and the coordinates of y are in the field of the vectors -/
def Hosts {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I U : Type} [Fintype I] [Fintype U] (h : Basic E H → EV m) (p : Basic E H → I → EV m) (x : Basic E H → U → EV m) : Prop :=
  (∀ u a, Reg E H fun y => x y u a) ∧ ∃ (S : Type) (_ : Fintype S) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    (∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y))) ∧ (∀ y g u, Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L

/-- a family of linear maps with regular coefficients -/
def RegMap {r : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (Γ : Basic E H → FF r ≃ₗ[ℝ] EV (r + 5)) : Prop := (∀ i a, Reg E H fun y => Γ y (cE r i) a) ∧ ∀ j a, Reg E H fun y => Γ y (PT4.Dim.pp j) a

end PT4.Fdm.W.Big
