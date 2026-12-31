/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.FacetFamilyEveryType.Regdef
public import Library.Restriction.Defs
public import Library.FacetFamilyNameless.Wide
public import Library.FacetFamilyEveryType.Reghost
public import Library.FacetFamilyEveryType.HostLemma
public import Library.FacetFamilyEveryType.Forms
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetLists.Two
public import Library.FacetEveryType.Alg
public import Library.FacetEveryType.HostDef
public import Library.FacetEveryType.Cut
public import Library.FacetEveryType.HostPol
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Library.AllDims.Base
public import Library.Universal.Imp
public import Library.FaceShapes.Face
public import Library.Restrict.Main
public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Lattice
public import Library.Universal.Main
public import Library.PerClass.Lay
public import Library.PerClass.Copy
public import Library.Polytopes.FacetShapeSetsTag
public import Library.Polytopes.ShapesSemialg
public import Library.FaceShapes.Joint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Let g be a 3-polytope with the finite set I of vertex names, and X a set of shapes of g (classes of the realizations of g under projective maps, with names). J is a finite set; for each j let g j be a polygon or a 3-polytope with a finite set I j of names.

Corollary F3. which sets of shapes can the marked facet of A 4-polytope have.
(if) Let Full X be the set of the coordinates of all realizations with a shape in X. By `sa_tag` there is a basic set T in R^(I x 3) x R with the projection Full X. The map y -> F_y, the realization with the coordinates of the first part of y, is a family of 3-polytopes of the type g with polynomial coordinates. Theorem F gives Q_y, y in T. Let v = Q_(y0). A realization w of v is projectively Q_y for one y, and its marked facet is F_y, a shape in X. A shape c in X has a realization F; F is F_y for a point y of T; Q_y has the faces of v and the marked facet F_y. (fields) Let c in X have the realization F over L. Then y = (F, n), n a natural number, is a point of T over L; so the class y has a realization over L, and its marked facet is F_y = F. Conversely let w be over L with the marked facet G in c. The map (1, G i) -> c_i (1, w_(e i)) is linear and one to one. Not all four unit vectors (0, u_k) of R x R^4 are in its image, because the image contains (1, w_(e i)). Take k with (0, u_k) not in the image and leave out the coordinate k: the map to R x R^3 is still one to one, so it is an isomorphism. So the points w_(e i) without the coordinate k are a projective image of G, over L. (only if) `only_if`: the class space of v is a basic set and the shape of the marked face is regular on it. Then `full_of_reg` (Tarski and Seidenberg).

Which sets of lists of shapes do several marked faces of one 4-polytope take, and the classification of the restriction maps to faces of the dimensions 2 and 3.
(only if) By the converse theorem `g2Reg` the list of the marked faces is given by regular families G j over a basic set S. The lists of realizations are the projective images of the lists (G j y), y in S. The image of S is semialgebraic (Tarski and Seidenberg over Q), and "projectively equivalent for each j" is a semialgebraic relation. (if) The semialgebraic set of the lists is the projection of ONE basic set, with one new coordinate that can be taken in N (`sa_tag`). The coordinates of the lists are regular families over it: `g1_free`. If the classes c j are over L, take realizations over L: they are a point of the basic set with all coordinates in L. (classification) `classification_of` with `g1` and `g2`; pyramids for d > 4.

Notes on the statements. IsPolytope, IsFace, IsCombIso, IsProjIso, FacetProj (PT4.Lock, a WHOLE facet), Real, Cls, cl, SemiAlg, Basic (over Q) are the definitions, imported. X is a set of classes; only the set of coordinates `Full X` is called semialgebraic. "All realizations" means all lists of points of R^4 with the names of v and the faces of v, never only those near v. v is not unique; nothing is said on the size of v. No hypothesis, no cited theorem, no table. `FaceAs`, `Apart`, `Cls`, `Real`, `SemiAlg` are imported. For the empty list J = empty set the statements are true too. No hypothesis, no cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Polytopes: facet shape sets

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fc.Fac

export PT4.G (Real)

end PT4.Fc.Fac

open MvPolynomial Module

namespace PT4.Fc.Fac

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.Sa PT4.GConv

open PT4.Fd (JShapes)

open PT4Fin (Eh)

section

variable {J : Type} {I : J → Type} {r : J → ℕ}

variable [Finite J] [∀ j, Finite (I j)]

/-- "only if" -/
theorem list_only {g : ∀ j, I j → Fin (r j) → ℝ} {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {e : ∀ j, I j → V} (h : ∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) :
    (JShapes g v e).Nonempty ∧ SemiAlg (FullL (JShapes g v e)) := by
  choose F hF using h
  obtain ⟨ν, S, G, Θ, hI, ⟨-, hr⟩, -⟩ := G2_all d V v hv J I r (fun j => (F j).1) e (fun j => (F j).2.1) hF
  refine ⟨⟨fun j => cl (F j), base hv, fun j => ⟨F j, rfl, hF j⟩⟩, ?_⟩
  have := hI.finν
  have ty : ∀ j y, IsCombIso (g j) (G j y) (Equiv.refl (I j)) := fun j y => by
    have h1 := hr j (cl (base hv)) (base hv) rfl
    simpa using comb_trans (F j).2.2 (comb_trans (proj_comb ((hF j).unique h1 (F j).2.1 ((hI.fam j).1.1 _))) ((hI.fam j).1.2 _ y))
  convert sat_sa (range_reg (Basic.sa hI.basic) (fun y (p : Σ j, I j × Fin (r j)) => G p.1 y p.2.1 p.2.2) fun p => (hI.fam p.1).2 p.2.1 p.2.2) using 1
  ext z
  constructor
  · rintro ⟨w, ⟨u, hu⟩, hz⟩
    refine ⟨_, ⟨Θ (cl u), rfl⟩, fun j => ?_⟩
    obtain ⟨G1, e1, h1⟩ := hu j
    rw [← hz j]
    exact (hr j _ u rfl).unique (h1.source (cl_eq.1 e1.symm)) ((hI.fam j).1.1 _) (w j).2.1
  · rintro ⟨_, ⟨y, rfl⟩, h⟩
    obtain ⟨u, hu⟩ := cl_surj (Θ.symm y)
    have h : ∀ j, IsProjIso (G j y) (pts fun p => z ⟨j, p⟩) (Equiv.refl (I j)) := h
    refine ⟨fun j => ⟨pts fun p => z ⟨j, p⟩, PT4.GConv.proj_poly ((hI.fam j).1.1 y) (h j), by simpa using comb_trans (ty j y) (proj_comb (h j))⟩, ⟨u, fun j => ⟨_, rfl, ?_⟩⟩, fun j => rfl⟩
    have := hr j _ u hu
    rw [Θ.apply_symm_apply] at this
    exact this.source (by simpa using proj_symm (h j))

end

end PT4.Fc.Fac
