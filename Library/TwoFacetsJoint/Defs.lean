/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameProducts
public import Library.MarkedFacesJoint.OnePolytope
public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Only definitions. `Fac3 L g`: g lists the vertices of a 3-polytope up to positive factors in a hyperplane of R^5, with the face list L. `Pos2 g g' l1 l2`: the position of the two hyperplanes l2 = 0 (of g) and l1 = 0 (of g'): l1 > 0 on g, l2 > 0 on g'.

Two marked facets, the statement.
Its theorems on more than two facets are not in Lean here. The statement in Lean differs at one place: for a set S that is not compact the homotopy has entries with semialgebraic graphs; the text says only "homotopic to one constant map". The Lean proof follows the text in the large (small steps and slabs for the half "if", flags for the half "only if"), with own proofs of the steps: the number of small steps is bounded without a cell decomposition; three edges at a vertex take the place of a flag of the marked facet; all homotopies in the half "only if" are formulas in regular functions with sums, products, inverses and square roots.

Notes on the statements. FACES-TEXT asks for a homeomorphism of the class space to S; here it is also said that this map is a biregular map to a model S' of S (new coordinates for the square roots of the explicit steps) followed by a regular homeomorphism S' -> S. The vertices of a facet are given up to positive factors. "M null-homotopic" of the text is replaced by the product of steps (`EProd`); the half "only if" is not stated here.

=== STATEMENTS
* Fac3, Pos2, frm, StepFr, JointF, IsSys, RealizedF, FacetPair, SysIff : Two marked facets, the statement. Only definitions. `Fac3 L g`: g lists the vertices of a 3-polytope up to positive factors in a hyperplane of R^5, with the face list L. `Pos2 g g' l1 l2`: the position of the two hyperplanes l2 = 0 (of g) and l1 = 0 (of g'): l1 > 0 on g, l2 > 0 on g'.
-/

/-! # Two facets joint: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp

open PT4Fin (Eh hom)

/-- Z is a face of the list g: the zero set of a form that is >= 0 on g -/
def Fc {m : ℕ} {V : Type} (g : V → EV m) (Z : Set V) : Prop := ∃ q : EV m, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- g lists the vertices of a 3-polytope, up to positive factors, in a hyperplane of R^5; L is its face list -/
structure Fac3 {V : Type} (L : Set (Set V)) (g : V → EV 5) : Prop where
  rk : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4
  pt : Fc g ∅
  vt : ∀ v, Fc g {v}
  ls : ∀ Z, Fc g Z ↔ Z ∈ L

/-- the facets of a face list -/
def Ft {V : Type} (L : Set (Set V)) : Type := {Z : Set V // Z ∈ L ∧ Z ≠ Set.univ ∧ ∀ Z' ∈ L, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z}

/-- the position: l1 = 0 is the hyperplane of g', l2 = 0 that of g; each list is on the positive side of the hyperplane of the other -/
structure Pos2 {V V' : Type} (g : V → EV 5) (g' : V' → EV 5) (l1 l2 : EV 5) : Prop where
  a1 : ∀ v, 0 < l1 ⬝ᵥ g v
  a2 : ∀ v, l2 ⬝ᵥ g v = 0
  b1 : ∀ v, l1 ⬝ᵥ g' v = 0
  b2 : ∀ v, 0 < l2 ⬝ᵥ g' v

/-- the vertex v on the plane l = 1 -/
noncomputable def nr {V : Type} (l : EV 5) (g : V → EV 5) (v : V) : EV 5 := (l ⬝ᵥ g v)⁻¹ • g v

/-- the frame of a corner: three vectors of the plane l1 = l2 = 0 -/
noncomputable def frm {V : Type} (l : EV 5) (g : V → EV 5) (a b c d : V) : Fin 3 → EV 5 := ![nr l g b - nr l g a, nr l g c - nr l g a, nr l g d - nr l g a]

/-- the frame data of the two bodies differ by a finite product of steps in the class F -/
def StepFr {S : Type} (F : Set (S → ℝ)) {V V' : Type} (L : Set (Set V)) (L' : Set (Set V')) (g : S → V → EV 5) (g' : S → V' → EV 5) : Prop :=
  ∃ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : S → Matrix (Fin 3) (Fin 3) ℝ), CV F l1 ∧ CV F l2 ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
    Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' ∧ EProd F M ∧
    ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i

/-- the marked vertices of w are the vectors g, g' up to ONE linear bijection and positive factors: w has the joint class of (g, g') -/
def JointF {U V V' : Type} (g : V → EV 5) (g' : V' → EV 5) (w : U → Fin 4 → ℝ) (e : V → U) (e' : V' → U) : Prop :=
  ∃ (T : Eh 4 ≃ₗ[ℝ] EV 5) (k : V → ℝ) (k' : V' → ℝ), (∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) ∧ ∀ v, 0 < k' v ∧ T (hom w (e' v)) = k' v • g' v

/-- a 4-polytope with two disjoint marked facets, with the joint class of (g, g') -/
def IsSys {V V' : Type} (g : V → EV 5) (g' : V' → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (w : U → Fin 4 → ℝ) (e : V → U) (e' : V' → U), PU6.IsPolytope w ∧ Function.Injective e ∧ Function.Injective e' ∧ (∀ v v', e v ≠ e' v') ∧
    PT4Fin.IsFacet w (Set.range e) ∧ PT4Fin.IsFacet w (Set.range e') ∧ JointF g g' w e e'

variable {s : Type}

/-- the family is realized: ONE type of 4-polytopes with two disjoint marked facets of the types L, L'; its class space is S; in EVERY realization in the class of y the two marked facets have together the joint class of (g y, g' y).
The homeomorphism Th to S is a biregular map to a model S' of S, followed by the regular map th of S' to S -/
def RealizedF (E H : Finset (MvPolynomial s ℚ)) {V V' : Type} (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (Q : Basic E H → U → Fin 4 → ℝ) (e : V → U) (e' : V' → U) (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H),
    IsModel E H E' H' θ ∧ (∀ u k, Reg E' H' fun y => Q (θ y) u k) ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) ∧ Function.Injective e ∧ Function.Injective e' ∧ (∀ v v', e v ≠ e' v') ∧
    (∀ y, PT4Fin.IsFacet (Q y) (Set.range e) ∧ PT4Fin.IsFacet (Q y) (Set.range e')) ∧
    (∀ y Z, PU6.IsFace (Q y) (e '' Z) ↔ Z ∈ L) ∧ (∀ y Z, PU6.IsFace (Q y) (e' '' Z) ↔ Z ∈ L') ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, (∃ Θ' : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ'.toEquiv ∧ Θ = Θ'.trans θ) ∧
      (∀ (w : PT4.G.Real (Q y0)) y, Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointF (g (Θ (PT4.G.cl w))) (g' (Θ (PT4.G.cl w))) w.1 e e'

/-- THE STATEMENT -/
def FacetPair : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
  (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) →
  StepFr {f | Expl E H f} L L' g g' → RealizedF E H L L' g g'

/-- the joint classes that occur at one point: only the position of the two hyperplanes counts -/
def SysIff : Prop := ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : V → EV 5) (g' : V' → EV 5), Fac3 L g → Fac3 L' g' → (IsSys g g' ↔ ∃ l1 l2, Pos2 g g' l1 l2)

end PT4.Jl
