/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.RegularVertices
public import Library.TwoPolygonsJoint.GlueTheorem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

`Reg.pullM`: a polynomial in regular functions is regular, by induction on the polynomial; the function is a quotient of two of them, and the denominator has no zero. `VFam.pull`: each condition of a layer family is one at each point of S. `expl_cls`: each rule is a constructor.

Notes on the statements. No cited theorem is used.

=== STATEMENTS
* pullM : a regular function composed with a regular homeomorphism is regular.
-/

/-! # Two polygons joint all: words

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4Fin (Eh hom)

/-- the real algebraic numbers -/
noncomputable abbrev Ralg : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

/-- semialgebraic over the real algebraic numbers -/
def SAlg {k : Type} (G : Set (k → ℝ)) : Prop := ∃ (m : ℕ) (P Q : Fin m → Finset (MvPolynomial k Ralg)), G = {y | ∃ i, (∀ p ∈ P i, MvPolynomial.aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < MvPolynomial.aeval y p}

/-- the graph of a function on S -/
def Grf {k : Type} {S : Set (k → ℝ)} (f : S → ℝ) : Set (k ⊕ Unit → ℝ) := {z | ∃ y : S, z = Sum.elim y.1 fun _ => f y}

/-- a model of S: a basic set S' and a homeomorphism to S that is regular -/
def IsModel {s s' : Type} (E H : Finset (MvPolynomial s ℚ)) (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) : Prop := ∀ i, Reg E' H' fun y => (θ y).1 i

/-- R7 (Lemma 6) -/
def SmallFun : Prop := ∀ (k : Type) [Fintype k] (S : Set (k → ℝ)), IsClosed S → SAlg S → ∀ G : Set (k ⊕ Unit → ℝ), SAlg G →
  (∀ y0 ∈ S, ∃ U ∈ 𝓝 y0, ∃ e0 : ℝ, 0 < e0 ∧ ∀ y ∈ U ∩ S, ∀ e : ℝ, 0 < e → e < e0 → (Sum.elim y fun _ => e) ∈ G) →
  ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y ∈ S, ∀ e : ℝ, 0 < e → e ≤ 1 / (C * (1 + ∑ i, y i ^ 2) ^ N) → (Sum.elim y fun _ => e) ∈ G

/-- B1, the published finiteness theorem (Bochnak, Coste, Roy, Theorem 2.7.2, p. 46), for real points of sets over the real algebraic numbers -/
def Finiteness : Prop := ∀ (k : Type) [Fintype k] (S : Set (k → ℝ)), IsClosed S → SAlg S → ∃ (m : ℕ) (P : Fin m → Finset (MvPolynomial k Ralg)), S = {y | ∃ i, ∀ p ∈ P i, (0 : ℝ) ≤ MvPolynomial.aeval y p}

/-- the conclusion of Lemma 7 -/
def Approx : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), IsClosed (Basic E H) → ∀ f : Basic E H → ℝ, Continuous f → (∀ y, |f y| ≤ 1) → SAlg (Grf f) → ∀ η : ℝ, 0 < η → ∃ f' : Basic E H → ℝ, Expl E H f' ∧ ∀ y, |f' y - f y| < η

/-- Section 2: finitely many explicit functions are regular on a closed model -/
def ModelEx : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (k : ℕ) (f : Fin k → Basic E H → ℝ), (∀ i, Expl E H (f i)) →
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsClosed (Basic E' H') ∧ IsModel E H E' H' θ ∧ ∀ i, Reg E' H' fun y => f i (θ y)

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

theorem Reg.pullM {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ) {f : Basic E H → ℝ} (hf : Reg E H f) : Reg E' H' fun y => f (θ y) := by
  have m : ∀ p : MvPolynomial s ℚ, Reg E' H' fun y => ev (θ y).1 p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => have := Reg.const (E := E') (H := H') a; simpa [ev, MvPolynomial.aeval_C] using this
    | add p q hp hq => have := Reg.add hp hq; simpa only [ev, map_add] using this
    | mul_X p i hp => have := Reg.mul hp (hθ i); simpa only [ev, map_mul, MvPolynomial.aeval_X] using this
  obtain ⟨p, q, h⟩ := hf
  have e : (fun y => f (θ y)) = fun y => ev (θ y).1 p / ev (θ y).1 q := funext fun y => (h (θ y)).2
  rw [e]; exact Reg.div (m p) (m q) fun y => (h (θ y)).1

end PT4.Jc
