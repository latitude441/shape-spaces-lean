/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Windef
public import Library.FacetEveryType.LatConst
public import Library.FacetEveryType.HostDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file proves nothing; the two Props do not depend on each other. `StarVert`: THE VERTICES OF A STAR AND OF ALL STARS NEAR IT. For a star (h;p0), h fixed, there are finitely many names V, one table inc, and vectors w p f, continuous in p, algebraic for algebraic h, p, that do not change when multiples of h are added to the forms p e, such that for all p near p0: (h;p) is a star, the w p f are its vertices with the table inc, and they generate Phi.

Each extreme ray y of Phi(p0) has a zero set A in I; by `ind` and extremality h and the p0 e, e in A, are four independent forms, so |A| = 3. Put w p A = +- the vector of the 5x5 determinant with the rows h, p e (e in A); it is continuous, algebraic and does not see multiples of h. The list (p e, h, -h) of vectors spans (`pt`), and the zero vectors of an extreme form of it are h, -h and three p e, of rank <= 4 for all p. So `PT4.Pb.lc` gives the same faces for all p near p0; `cone_add` gives `gen`. `Star` near p0: `ind` from the table (the zeros of a point of Phi lie in the zeros of a vertex), `fac` and `up` by continuity. `PinsFour`: PINS WITH A FREE PIN BETWEEN ANY TWO PINS IN USE.

Take `PT4.Fb.pins` for F: m, l, K, gap, u, z, q. New index 2j: the pin j; index 2j+1: a free pin (q = none) with u = u j + gap'/2, z = 0; first make gap' = min(gap, 1/100), algebraic, and K' = 1600/gap'^2. `Good4` for the numbers (l^2 F0, l F1, l F2, 0) is `Good`.

=== STATEMENTS
* StarVert, PinsFour : Definitions of two statements, nothing is proved here.
-/

/-! # Facet every type: star defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pb

open PT4.Fv PT4.Pa

def StarVert : Prop :=
  ∀ (I : Type) [Fintype I] (h : E5) (p0 : I → E5), Star h p0 →
    ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (w : (I → E5) → V → E5),
      (∀ (p : I → E5) (d : I → ℝ) f, w (fun e => p e + d e • h) f = w p f) ∧ (∀ f, Continuous fun p => w p f) ∧
      (∀ p : I → E5, (∀ a, IsAlgebraic ℚ (h a)) → (∀ e a, IsAlgebraic ℚ (p e a)) → ∀ f a, IsAlgebraic ℚ (w p f a)) ∧
      (∀ f f', (∀ e, inc f e → inc f' e) → f = f') ∧ (∀ f, ∃ e e', e ≠ e' ∧ inc f e ∧ inc f e') ∧ (∀ e, ∃ f, inc f e) ∧
      ∀ᶠ p in 𝓝 p0, Star h p ∧ (∀ f, w p f ≠ 0 ∧ h ⬝ᵥ w p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ w p f ∧ (p e ⬝ᵥ w p f = 0 ↔ inc f e)) ∧
        ∀ y, h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • w p f

def PinsFour : Prop :=
  ∀ (O : Type) [Fintype O] (F : O → Fin 3 → ℝ), PU6.IsPolytope F →
    ∃ (m : ℕ) (l K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O), l ≠ 0 ∧ Pn4 K γ u z q ∧ Good4 u z q (fun o => ![l ^ 2 * F o 0, l * F o 1, l * F o 2, 0]) ∧
      IsAlgebraic ℚ l ∧ IsAlgebraic ℚ K ∧ (∀ j, IsAlgebraic ℚ (u j)) ∧ ∀ j, IsAlgebraic ℚ (z j)

end PT4.Pb
