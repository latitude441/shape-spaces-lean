/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.FacetFamilyEveryType.Forms
public import Library.FacetFamilyEveryType.Regdef
public import Library.Restriction.Defs
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetLists.Two
public import Library.FacetFamilyEveryType.HostLemma
public import Library.Restrict.Main
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

(i) S a non-empty basic set, F a regular family of realizations of g. This is an input of `g1_free` with one marked face. It gives v, e and a biregular Θ : Cls v → S; e has the shape F (Θ c) in every realization of c. A marked face of dimension 3 of a 4-polytope is a facet: the span of its points (1, w x) has dimension 4 of 5, so a face that is strictly larger has a span of dimension 5 and is everything. (ii) `G2_all 4` for one marked face gives S, a regular family G and a biregular Θ. At the class of v itself G is projectively the marked facet, and this one is projectively a realization of g; so G has the type of g there, and at all points because the family has one type (`typ`).

own text of the window: direction (i) of `one_facet` from the family theorem alone.

This file does not use that theorem. Its proof of (i) is this. S is the set PT4.Ari.Basic E P of the solutions of finitely many equations and strict inequalities over Q, and F(y), y in S, is a family of 3-polytopes of one type with coordinates regular over Q. The theorem PT4.Fa.Rg.facet_families_bireg gives a finite set V of more than N names, 4-polytopes Q_y, y in S, of one type, and a list e. Take a point y0 of S, which exists because S is not empty, and v = Q_y0. Its clause on the class space gives a homeomorphism Th from Cl(v) to S, regular over Q in both directions, with: Th(class of w) = y exactly if w is projectively Q_y with names. Let w be any realization of v and y = Th(class of w). Then w is projectively Q_y, so w has the faces of Q_y, and the clause on the marked facet says that e is a facet of w that is projectively F(y). The fields follow from the regularity in both directions: a regular function takes points over L to values in L.

Notes on the statements. "Facet" is `PT4.Lock.FacetProj` (its set of names is a maximal proper face of w, `PT4Fin.IsFacet`). Every clause is for EVERY realization of v. Fields: SOME realization of the class has all coordinates in L, exactly if ALL coordinates of the point are in L, for every subfield L of ℝ.

=== STATEMENTS
* typ : The marked faces of the classes have the type of g
* same : Realizations of one g are a family of one type
* down : NOTHING ELSE: the restriction map of a polytope to marked faces of the types g j
-/

/-! # Polytopes: facet exact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Hd

export PT4.G (Real)

end PT4.Hd

open MvPolynomial Module

namespace PT4.Hd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.GConv

/-! ## Tools -/
/-- a bijection with S that is regular in both directions, as a homeomorphism -/
def homeoOf {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : Cls v ≃ S) (h : Biregular Θ) : Cls v ≃ₜ S := ⟨Θ, h.homeo.1, h.homeo.2⟩

/-- the marked faces of the classes have the type of g -/
theorem typ {I V : Type} {r d : ℕ} {g : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} {X : Type} {G : X → I → Fin r → ℝ} (hG : SameType G) {F : I → Fin r → ℝ} (hF : IsPolytope F) (hgF : IsCombIso g F (Equiv.refl I))
    (h : FaceAs F w e) {y0 : X} (h0 : FaceAs (G y0) w e) (y : X) : IsPolytope (G y) ∧ IsCombIso g (G y) (Equiv.refl I) :=
  ⟨hG.1 y, by simpa using comb_trans hgF (comb_trans (proj_comb (h.unique h0 hF (hG.1 y0))) (hG.2 y0 y))⟩

/-- realizations of one g are a family of one type -/
theorem same {I X : Type} {r : ℕ} {g : I → Fin r → ℝ} (G : X → Real g) : SameType fun y => (G y).1 :=
  ⟨fun y => (G y).2.1, fun y z => by simpa using comb_trans (comb_symm (G y).2.2) (G z).2.2⟩

/-- NOTHING ELSE: the restriction map of a polytope to marked faces of the types g j -/
theorem down {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {J : Type} [Finite J] {I : J → Type} {r : J → ℕ} {g : ∀ j, I j → Fin (r j) → ℝ} {e : ∀ j, I j → V}
    (h : ∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) :
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (G : ∀ j, S → Real (g j)) (Θ : Cls v ≃ S), Basic S ∧ S.Nonempty ∧ (∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (G j y).1 i a) ∧ Biregular Θ ∧
      ∀ (w : Real v) j, FaceAs (G j (Θ (cl w))).1 w.1 (e j) := by
  choose F hF using h
  obtain ⟨ν, S, G, Θ, hI, ⟨-, hr⟩, -, hB⟩ := G2_all d V v hv J I r (fun j => (F j).1) e (fun j => (F j).2.1) hF
  have ht := fun j y => typ (hI.fam j).1 (F j).2.1 (F j).2.2 (hF j) (hr j (cl (base hv)) (base hv) rfl) y
  exact ⟨ν, hI.finν, S, fun j y => ⟨G j y, ht j y⟩, Θ, hI.basic, hI.ne, fun j => (hI.fam j).2, hB, fun w j => hr j _ w rfl⟩

end PT4.Hd
