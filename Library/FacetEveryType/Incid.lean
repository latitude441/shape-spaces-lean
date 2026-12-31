/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Cut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE NAMES OF THE CONE X, from the vertices, edges and facets of a 3-polytope.
WORDS. `Inc`: vertices V, edges Ed, facets Fa of a 3-polytope with their incidences: an edge has two ends and lies in two facets; at a vertex i of a facet g there are two edges of g; connected. The forms are N = Fa + V + 1 (the facets g, the cuts Z_i at the vertices of the top, the top Pi). The corners are the flags (i, E); star: the two facets of E, Z_i, Pi. The edges of the top are the flags (i, g) (forms g, Z_i, Pi; ends (i, E), (i, E') with the two edges of g at i) and the edges E (forms the two facets of E and Pi; ends (i, E), (i', E)).
Read off.

Notes on the statements. For each type of a 3-polytope; no table.

=== STATEMENTS
* Inc : The vertices, edges and facets of a 3-polytope with their incidences (`Inc`), and the names of the capped cone that they give (`Inc.comb`): the corners are the flags of a vertex and an edge.
-/

/-! # Facet every type: incid

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Pa

/-- vertices, edges, facets of a 3-polytope -/
structure Inc (V Fa Ed : Type) where
  iE : V → Ed → Prop
  eF : Ed → Fa → Prop
  iF : V → Fa → Prop
  en : Ed → Fin 2 → V
  φ : Ed → Fin 2 → Fa
  ρ : V → Fa → Fin 2 → Ed
  en_inj : ∀ E, Function.Injective (en E)
  en_iff : ∀ E i, iE i E ↔ ∃ c, en E c = i
  φ_inj : ∀ E, Function.Injective (φ E)
  φ_iff : ∀ E g, eF E g ↔ ∃ c, φ E c = g
  ρ_inj : ∀ i g, iF i g → Function.Injective (ρ i g)
  ρ_iff : ∀ i g, iF i g → ∀ E, (iE i E ∧ eF E g) ↔ ∃ c, ρ i g c = E
  eF_iff : ∀ E g, eF E g ↔ ∀ c, iF (en E c) g
  ne : Nonempty Ed
  exE : ∀ i, ∃ E, iE i E
  exF : ∀ g, ∃ E, eF E g
  dE : ∀ E E', (∀ c, eF E' (φ E c)) → E' = E
  conn : ∀ S : V → Ed → Prop, (∀ i E E' g, iE i E → iE i E' → eF E g → eF E' g → S i E → S i E') → (∀ i i' E, iE i E → iE i' E → S i E → S i' E) →
    ∀ i E i' E', iE i E → iE i' E' → S i E → S i' E'

variable {V Fa Ed : Type} (I : Inc V Fa Ed)

end PT4.Pa
