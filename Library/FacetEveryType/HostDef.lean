/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polytopes.PairsDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE HOST LEMMA AS A STATEMENT. This file proves nothing about it; it freezes the words.
WORDS. E5 = R^5; a form is a vector z that acts by z . y (dot product). `PT4.Fv.Pol x f` is the structure "cone with both descriptions": x are the vertices (rays), f the facet forms, each listed once. A STAR (h; p_e, e in I): the set Phi = { y : h.y = 0, all p_e.y >= 0 } is the cone over a simple 3-polytope in ker h, each p_e gives a 2-face, and some u has h.u < 0, all p_e.u > 0. `pt`: Phi holds no line. `ind`: at each y /= 0 of Phi the form h and the forms p_e that are 0 at y are linearly independent (simple). `fac`: each p_e has a point of Phi where only p_e is 0. SERVED: k polytopes R_1, .., R_k with the vertex names U; the facets of R_j are -h_j (the facet Phi), the p_(j,e) (the second facets) and further forms s_(j,σ), σ in S (the hidden facets).
(H1) `Z` is the table of zeros; it does not depend on j. (H2, facet) the hidden forms are >= 0 on the whole of Phi(h_j; p_j), so the facet h_j = 0 of R_j is Phi. (H2, weak) if u is a vertex on Phi, no other vertex lies on all second facets through u. (H3, LOCK) vectors y_u and forms t_σ that satisfy only the table of the HIDDEN facets are, for at least one j, the linear image of R_j up to positive factors.

Notes on the statements. "at least one j" in place of "exactly one"; R_j in U(si_j) is in `Pol` (the forms -h_j and p_(j,e) are facets of R_j). (H2, weak) follows from the pyramids: the second facet p_e is the pyramid over the ridge e with the apex g_e, and the g_e are different. Let u = w_f lie on p_1, p_2, p_3; a common vertex of the three pyramids is a vertex w_f' of Phi on the three ridges, so it is w_f.

=== STATEMENTS
* Star : Definitions and one statement, nothing is proved here.
-/

/-! # Facet every type: host def

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Pa

open PT4.Fv

/-- a star: h = 0, p_e >= 0 is the cone over a simple 3-polytope with exactly the 2-faces p_e, and the side h < 0 is open -/
structure Star {I : Type} [Fintype I] (h : E5) (p : I → E5) : Prop where
  pt : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → y = 0
  ind : ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ (a : ℝ) (c : I → ℝ), (∀ e, p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e, c e • p e = 0 → a = 0 ∧ ∀ e, c e = 0
  fac : ∀ e, ∃ y, h ⬝ᵥ y = 0 ∧ p e ⬝ᵥ y = 0 ∧ ∀ e', e' ≠ e → 0 < p e' ⬝ᵥ y
  up : ∃ u, h ⬝ᵥ u < 0 ∧ ∀ e, 0 < p e ⬝ᵥ u

/-- the facet forms of a host: -h, the second facets p, the hidden facets s -/
def fct {I S : Type} (h : E5) (p : I → E5) (s : S → E5) : Option I ⊕ S → E5
  | .inl none => -h
  | .inl (some e) => p e
  | .inr σ => s σ

end PT4.Pa
