/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.WhichLists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Core and rooms, the statement of lemma B and of theorem R.

The file has definitions and seven short theorems.
`Grow.fin`: the two name maps of the step are injective into a finite set. `Chn.inv`: by the two cases of a chain; a chain of 0 steps has equal ends, a chain of k + 1 steps is one step and a chain of k steps. `ExtM.reix`: put the bijections of the names before the name maps. `ext_chain`: induction on the number n of steps, for all j at the same time. For n = 0 use `ExtM.reix`; for n + 1 the induction gives an extension of the lists after the first step, and the hypothesis GrowStep gives one of the lists g. `lemmaB_of`: `ext_chain` gives an explicit extension of g, and the hypothesis ExtReal gives "realized". `thmRIf_of`: the hypothesis CoreR gives a core and chains over a model of S; `lemmaB_of` gives "realized" there; the hypothesis RealModel takes it to S. `thmR_of`: put the two hypotheses together.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facets joint compact: extension defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf unitInterval

section

variable {S : Type} (F : Set (S → ℝ))

/-- AN EXTENSION of the lists g in the hyperplanes l_j = 0, in the class F: one family of 4-polytopes (cones in R^5) with one table; the facet f j has the form l_j, and its vertices are the vectors g_j; the marked facets have no common vertex -/
def ExtM {J : Type} {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ ∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w

/-- ONE STEP D < D' in the hyperplane lam = 0 (the condition (6.1)): a family of 4-polytopes with one table, with the facet D on lam = 0 and a disjoint facet with the vertices D'_v + sig(D'_v) N, where lam(N) = 1; each other facet form is positive at the vector N -/
def Grow (lam sig : S → EV 5) {V V' : Type} (D : S → V → EV 5) (D' : S → V' → EV 5) : Prop :=
  (∀ y v, 0 < sig y ⬝ᵥ D y v) ∧
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ) (N : S → EV 5), Fam F x m Z ∧ CV F N ∧
    (∀ y, lam y ⬝ᵥ N y = 1) ∧ (∀ y v, x y (e v) = D y v) ∧ (∀ y v, x y (e' v) = D' y v + (sig y ⬝ᵥ D' y v) • N y) ∧ (∀ y, m y f0 = lam y) ∧
    (∀ w, Z f0 w ↔ ∃ v, w = e v) ∧ (∀ w, Z f1 w ↔ ∃ v, w = e' v) ∧ (∀ w, Z f0 w → ¬ Z f1 w) ∧ Function.Injective e ∧ Function.Injective e' ∧
    ∀ y f, f ≠ f0 → f ≠ f1 → 0 < m y f ⬝ᵥ N y

end

/-! ## The statements -/
/-- LEMMA 6.1 (change of the facets), any set S, any class -/
def GrowStep : Prop := ∀ (S : Type) (F : Set (S → ℝ)), FunCls F → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V U : J → Type) [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) (K : S → ∀ j, U j → EV 5),
  ExtM F l K → (∀ j, Grow F (l j) (fun y => sgm fun i => l i y) (fun y => g y j) fun y => K y j) → ExtM F l g

/-- LEMMA 5.4 for explicit functions: an explicit extension gives "realized" -/
def ExtReal : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5),
  (∀ y j, Fac3 (L j) (g y j)) → ExtM {f | Expl E H f} l g → RealizedM E H L g

/-- "realized" over a model gives "realized" -/
def RealModel : Prop := ∀ (s s' : Type) [Fintype s] [Fintype s'] (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ → ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j)))
  (g : Basic E H → ∀ j, V j → EV 5), RealizedM E' H' L (fun y => g (θ y)) → RealizedM E H L g

end PT4.Jp
