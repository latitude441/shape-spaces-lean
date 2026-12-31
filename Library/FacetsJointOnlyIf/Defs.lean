/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
M marked disjoint facets and the joint frame map into W_m, the statements.

The file has definitions and two lemmas. `NFrM.mono`: if the classes of functions F, G are inside F2, G2, then the condition for F, G gives the condition for F2, G2, with the same forms, corners, matrices and homotopy. `nullFrMG_N`: an entry with semialgebraic graph is by definition also continuous, so the semialgebraic condition gives the continuous one.

Notes on the statements. The text uses a flag of the facet and the sum of the vertices; here a corner and the mean are used. All these choices are convex. The text puts c_1 to -e_4; here the first column of the matrix of j0 is e_1. In `OnlyIfM` the homotopy is semialgebraic; this is stronger than the text. In `RealizedM` the class space is biregular to a model of S, as in `RealizedF`.

=== STATEMENTS
* JointM, IsSysM, RealizedM, PosM, ctr, pM, mM, NullW, NFrM, NullFrMG, NullFrMN, OnlyIfM : Definitions, and two lemmas on them. DEFINITIONS: J is the finite set of the marked facets, j0 one of them ("facet 1" of the text), V j the vertices of the facet j, L j its face list, g y j v the vectors in R^5. `JointM g w e`: ONE linear bijection takes the marked vertices of w to the vectors g, up to positive factors.
* nullFrMG_N : The semialgebraic condition implies the condition of the text
-/

/-! # Facets joint only if: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Mf

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf unitInterval

open PT4Fin (Eh hom)

abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℝ

section

variable {J : Type} {V : J → Type}

/-- the marked vertices of w are the vectors g up to ONE linear bijection and positive factors -/
def JointM {U : Type} (g : ∀ j, V j → EV 5) (w : U → Fin 4 → ℝ) (e : ∀ j, V j → U) : Prop :=
  ∃ (T : Eh 4 ≃ₗ[ℝ] EV 5) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (hom w (e j v)) = k j v • g j v

/-- the lists g j are, up to one linear bijection, pairwise disjoint facets of one 4-polytope -/
def IsSysM (g : ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (w : U → Fin 4 → ℝ) (e : ∀ j, V j → U), PU6.IsPolytope w ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, PT4Fin.IsFacet w (Set.range (e j))) ∧ JointM g w e

/-- the position of the hyperplanes -/
structure PosM (g : ∀ j, V j → EV 5) (l : J → EV 5) : Prop where
  z : ∀ j v, l j ⬝ᵥ g j v = 0
  p : ∀ i j, i ≠ j → ∀ v, 0 < l i ⬝ᵥ g j v

/-- the family is realized -/
def RealizedM {s : Type} (E H : Finset (MvPolynomial s ℚ)) (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin 4 → ℝ) (e : ∀ j, V j → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ y j, PT4Fin.IsFacet (Q y) (Set.range (e j))) ∧ (∀ y j Z, PU6.IsFace (Q y) (e j '' Z) ↔ Z ∈ L j) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (Θ (PT4.G.cl w))) w.1 e

variable [Fintype J] [∀ j, Fintype (V j)]

/-- sigma, the sum of the forms -/
def sgm (l : J → EV 5) : EV 5 := ∑ j, l j

/-- c_j: the mean of the vertices of the facet j on sigma = 1 -/
noncomputable def ctr (l : J → EV 5) (g : ∀ j, V j → EV 5) (j : J) : EV 5 := (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, nr (sgm l) (g j) v

/-- p^: the mean of the c_j, an inner point of the hull of the facets -/
noncomputable def pM (l : J → EV 5) (g : ∀ j, V j → EV 5) : EV 5 := (Fintype.card J : ℝ)⁻¹ • ∑ j, ctr l g j

/-- M_j: the direction of c_j from p^, and the frame of a corner of the facet j -/
noncomputable def mM (l : J → EV 5) (g : ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j : J) : Fin 4 → EV 5 := vecCons (ctr l g j - pM l g) (frm (sgm l) (g j) (a j) (b j) (c j) (d j))

/-- A is joined to ONE constant list by a homotopy in W_m with entries in the class G -/
def NullW {S : Type} (j0 : J) (G : Set (I × S → ℝ)) (A : J → S → M4) : Prop :=
  ∃ (K : J → M4) (H : J → I × S → M4), (∀ j a b, (fun x => H j x a b) ∈ G) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x, H j0 x = 1) ∧
    (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

/-- the joint frame map of the family is null-homotopic, in the classes F, G -/
def NFrM {S : Type} (j0 : J) (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (l : J → S → EV 5) (a b c d : ∀ j, V j) (B B' : ∀ j, Ft (L j)) (A : J → S → M4), (∀ j i, (fun y => l j y i) ∈ F) ∧ (∀ y, PosM (g y) fun j => l j y) ∧
    (∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) ∧
    (∀ y j n, mM (fun j => l j y) (g y) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (g y) a b c d j0 i) ∧ NullW j0 G A

/-- the condition of Theorem 2 with a semialgebraic homotopy -/
def NullFrMG {k : Type} {S : Set (k → ℝ)} (j0 : J) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) : Prop := NFrM j0 (CsF S) (CsG S) L g

/-- the condition of Theorem 2 with a continuous homotopy -/
def NullFrMN {S : Type} [TopologicalSpace S] (j0 : J) (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) : Prop := NFrM j0 {f : S → ℝ | Continuous f} {f : I × S → ℝ | Continuous f} L g

theorem NFrM.mono {S : Type} {j0 : J} {F F' : Set (S → ℝ)} {G G' : Set (I × S → ℝ)} (hF : F ⊆ F') (hG : G ⊆ G') {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (h : NFrM j0 F G L g) : NFrM j0 F' G' L g := by
  obtain ⟨l, a, b, c, d, B, B', A, h1, h2, h3, h4, K, H, h5, h6⟩ := h
  exact ⟨l, a, b, c, d, B, B', A, fun j i => hF (h1 j i), h2, h3, h4, K, H, fun j a b => hG (h5 j a b), h6⟩

/-- the semialgebraic condition implies the condition of the text -/
theorem nullFrMG_N {k : Type} {S : Set (k → ℝ)} {j0 : J} {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (h : NullFrMG j0 L g) : NullFrMN j0 L g := NFrM.mono (F := CsF S) (G := CsG S) (fun _ q => q.1) (fun _ q => q.1) h

end

/-! ## The statements -/
/-- THEOREM 2(a), every S: a realized family has a null-homotopic joint frame map -/
def OnlyIfM : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → (∀ y, IsSysM (g y)) → RealizedM E H L g → NullFrMG j0 L g

end PT4.Mf
