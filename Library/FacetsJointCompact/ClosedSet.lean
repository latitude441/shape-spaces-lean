/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.ExtensionReal
public import Library.TwoFacetsJoint.Rigid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Lemma B over a closed S, continuous semialgebraic data.
Lemma B: the chains lead from the core to g, all facets at the same time; then Lemma 5.4. Theorem R: go to a closed model (`modelEx`); the hypotheses go up (`hypR_model`, a homeomorphism keeps "connected"); use Lemma B there; go down (`realModel`).

Notes on the statements. The class is `CD S`: continuous functions on S that are definable over the real algebraic numbers. The propositions are hypotheses of the theorems, not axioms.

=== STATEMENTS
* ExtRealC : The file defines the propositions ExtRealC, LemmaBC, CoreC and NullModel. ExtRealC and CoreC are NOT proved in this file; the theorems lemmaBC_of, thmRIf_step, thmR_parts have them as hypotheses, in view. The theorem of `Main.lean` in this folder does not use this file.
-/

/-! # Facets joint compact: closed set

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf unitInterval

/-- LEMMA 5.4 (continuous is enough): S closed, g regular, an extension that is continuous and semialgebraic (class `CD`) gives "realized" -/
def ExtRealC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsClosed (Basic E H) → ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5),
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → ExtM (CD (Basic E H)) l g → RealizedM E H L g

end PT4.Jp
