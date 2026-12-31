/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.ExactFromWeld
public import Library.FacetsJointCompact.Circle
public import Library.FacetsJointCompact.Weld
public import Library.FacetsJointCompact.Gauge
public import Library.FacetsJointCompact.TableFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`weld : Weld`. `ifC : IfC` (Theorem 2 (b)). `exactC : ExactC`.

The exact theorem for m >= 2 marked facets over a compact basic set, no hypothesis left.
Insertion. `circ_real`: `ifC` and `circ`.

Notes on the statements. All statements are imported and not changed. No hypothesis, no cited theorem.

=== STATEMENTS
* weld, ifC, exactC, circ_real, circ_sphere, contr : The exact theorem for m >= 2 marked facets over a compact basic set, no hypothesis left. `weld : Weld`. `ifC : IfC` (Theorem 2 (b)). `exactC : ExactC`.
-/

/-! # Facets joint compact: exact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.JqE

open PT4.Dm PT4.Jl PT4.Jf PT4.Fp PT4.Mf PT4.Js PT4.Jq

open PT4.Ari (Basic)

theorem weld : Weld := weld_of gauge tabFam

/-- **THEOREM 2 (b), S COMPACT** -/
theorem ifC : IfC := ifC_w weld

/-- **THE EXACT THEOREM** -/
theorem exactC : ExactC := exactC_of weld

theorem circ_real : RealizedM Eci ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) fun y => g3 (eqt y.1) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := circ
  exact ifC (Fin 2) Eci ∅ h1 h2 (Fin 3) 0 (fun _ => Fin 4) _ _ (by simp) h3 h4 h5 (h7 0)

/-- **CONTROL**: the same three tetrahedra: realized over the equator, not over the sphere -/
theorem circ_sphere : RealizedM Eci ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) (fun y => g3 (eqt y.1)) ∧ ¬ RealizedM Esp ∅ (fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) fun y => g3 y.1 := ⟨circ_real, sphere_no.2⟩

/-- over a compact contractible S each regular family whose members occur is realized -/
theorem contr {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} [ContractibleSpace (Basic E H)] (co : IsCompact (Basic E H)) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : Basic E H → ∀ j, V j → EV 5} (j0 : J) (J2 : 2 ≤ Fintype.card J)
    (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j)) (sys : ∀ y, IsSysM (g y)) : RealizedM E H L g := contr_real weld co j0 J2 gr K sys

end PT4.JqE
