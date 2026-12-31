/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Defs
public import Library.FacetFamilyDim.Main
public import Library.MarkedFacesExact.Proof
public import Library.FaceShapes.Face
public import Library.FacetAllDim.Parts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The facet theorem and the face theorem in every dimension.

`one_facet_dim`: (i) is `famFacetAll` for the family F: take v = Q y0. A realization w of v lies in the class of exactly one Q y, and Θ (class of w) = y. The marked facet of w is F y. (ii) `down` for one marked face; a marked face of dimension D of a (D+1)-polytope is a facet, by ranks (`face_facet_dim`).
`one_face_dim`: let j < d, d ≥ 4. For j = d - 1 ≥ 3 this is the facet theorem. Now go down from j + 1 to j: let F be a regular family of the type of the j-polytope g. The pyramids over F y are a regular family of the type of the pyramid over g (the new coordinates are 0 and 1), and F y is a marked face of the pyramid. So a marked face that is the pyramid over F y contains a marked face that is F y; a face of a face is a face. No clause on Θ, on the fields or on the number of vertices changes. Part (ii) is `down` for all j and d.
`face_range`: let (i) hold for (j, d). Take a simplex g, S = two rational points and the constant family g. It gives a d-polytope v with exactly two classes, so d ≥ 4 (`k_occurs_iff`). The marked face has the rank j + 1 ≤ d + 1. If the marked list is not all vertices then its rank is smaller than d + 1, so j < d. If it is all vertices then j = d, and each realization of v is projectively g; so v has only one class, a contradiction. `universal_facet`: `down` for g without a marked face gives a basic set S and a regular family W of realizations of g with exactly one member in each class. The facet theorem for W gives v; the restriction map Cls v → Cls g is a homeomorphism.

Notes on the statements. Every clause is for EVERY realization. No cited theorem, no hypothesis, no table. NOT said: several marked faces in one statement; no symmetry.

=== STATEMENTS
* one_facet_dim, face_theorem : A d-polytope is given by the finite list of its vertices in R^d: convex position, affine span R^d, each vertex listed once; the vertices have names. A REALIZATION of a d-polytope v is any d-polytope in R^d with the same names and the same faces (sets of names), not only one near v. Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. The CLASS SPACE Cl(v) is the set of the classes of the realizations of v with the quotient topology. A class is OVER a subfield L of R if SOME realization in it has all coordinates in L. A BASIC SET is the set of all points of R^n, n finite, that solve finitely many polynomial equations and finitely many strict polynomial inequalities, all with rational coefficients. A real function on a set with given coordinates is REGULAR OVER Q if it is ONE quotient of two polynomials with rational coefficients in these coordinates and the denominator has no zero on the set. A bijection Th from Cl(v) to a set S of points is REGULAR OVER Q IN BOTH DIRECTIONS if the coordinates of Th(class of w) are regular over Q in the coordinates of the realization w, on the set of ALL realizations w of v, and if there is a choice of a realization in the class of each point y of S whose coordinates are regular over Q in y. A marked FACE of a polytope w with the shape of a polytope G is a list e of vertices of w, one for each name of G, pairwise different, that is the set of all vertices of a face of w, such that this face is projectively equivalent to G, vertex by vertex. "Face" includes the full polytope. A marked FACET is a marked face whose set of names is a maximal proper face of w. (1) ONE FACET, EVERY DIMENSION (`one_facet_dim`). Let D >= 3 and let g be a D-polytope with a finite set of names. The restriction maps of (D+1)-polytopes to one marked facet of the type of g are exactly the regular maps over Q from non-empty basic sets to the shapes of g: (i) EACH ONE OCCURS. Let S be a non-empty basic set and let F(y), y in S, be realizations of g whose coordinates are regular over Q in y. Let N be a natural number. Then there are a (D+1)-polytope v with more than N vertices, a list e of its vertices and a homeomorphism Th from Cl(v) to S, such that Th is regular over Q in both directions; a class c is over L exactly if all coordinates of Th(c) are in L, for each subfield L of R; and in EVERY realization w of v the list e is a marked facet of w with the shape of F(Th(class of w)). (ii) NOTHING ELSE OCCURS. Let v be any (D+1)-polytope and e a list of its vertices that is a marked facet of v with the shape of some realization of g. Then there are a non-empty basic set S, realizations F(y), y in S, of g whose coordinates are regular over Q in y, and a homeomorphism Th from Cl(v) to S with all the properties in (i). (2) ONE FACE OF ANY DIMENSION (`one_face_dim`). Let j and d be natural numbers with j < d and d >= 4. Then (i) and (ii) hold for every j-polytope g and for d-polytopes v with one marked FACE of the type of g in the place of the facet, with the same clauses on Th, on the fields and on N. For natural numbers j and d the statement "for every j-polytope g, (i) and (ii) hold for d-polytopes and one marked face of the type of g" is true if and only if j < d and d >= 4.
* face_facet_dim : a marked face of dimension D of a (D+1)-polytope is a facet
* face_only : NOTHING ELSE, for one marked face of any dimension j of a polytope of any dimension d
* down_one : One dimension down: a pyramid over the family
* one_face_dim : ONE MARKED FACE of any dimension j < d, for each d ≥ 4
* whole_face : a marked face that contains all vertices: the face is the polytope
* two_const : For EACH j-polytope g the constant family on two points is excluded if d ≤ 3 or j ≥ d
-/

/-! # Face exact dim

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Module

namespace PT4.Hd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.GConv

open PT4Fin (hom)

/-! ## 1. The facet theorem -/
/-- a marked face of dimension D of a (D+1)-polytope is a facet -/
theorem face_facet_dim {D : ℕ} {I V : Type} [Finite V] {F : I → Fin D → ℝ} {w : V → Fin (D + 1) → ℝ} {e : I → V} (hF : IsPolytope F) (hw : IsPolytope w) (h : FaceAs F w e) : PT4.Dm.FacetProj F w e := by
  have r1 := rk_marked hF h
  have r2 := rk_univ hw
  have hK := (isFace_vf w _).1 h.2.1
  refine ⟨h.1, ⟨h.2.1, fun k => ?_, fun Z' hZ hs => ?_⟩, h.2.2⟩
  · rw [k] at r1; omega
  · by_cases k1 : Z' = Set.range e
    · exact .inl k1
    · by_cases k2 : Z' = Set.univ
      · exact .inr k2
      · exfalso
        have a1 := face_rk_lt hK (hs.ssubset_of_ne (Ne.symm k1))
        have a2 := face_rk_lt ((isFace_vf w _).1 hZ) (Set.ssubset_univ_iff.2 k2)
        omega

theorem facet_face_dim {D : ℕ} {I V : Type} {F : I → Fin D → ℝ} {w : V → Fin (D + 1) → ℝ} {e : I → V} (h : PT4.Dm.FacetProj F w e) : FaceAs F w e := ⟨h.1, h.2.1.1, h.2.2⟩

/-- NOTHING ELSE, for one marked face of any dimension j of a polytope of any dimension d -/
theorem face_only (j d : ℕ) : FaceOnly j d := by
  intro I _ g hg V _ v e hv ⟨G, hG⟩
  obtain ⟨ν, fν, S, F, Θ, a0, a1, a2, a3, a4⟩ := down hv (J := Unit) (I := fun _ => I) (r := fun _ => j) (g := fun _ => g) (e := fun _ => e) fun _ => ⟨G, hG⟩
  exact ⟨ν, fν, S, F (), homeoOf Θ a3, a0, a1, a2 (), a3, a3.fields, fun w => a4 w ()⟩

/-- THE FACET THEOREM IN EVERY DIMENSION D + 1 ≥ 4 -/
theorem one_facet_dim : FacetTheorem := by
  intro D hD I _ g hg
  refine ⟨fun ν _ S F hS hne hF N => ?_, fun V _ v e hv ⟨G, hG⟩ => ?_⟩
  · have := Fintype.ofFinite ν
    have := Fintype.ofFinite I
    obtain ⟨E, P, hS⟩ := hS
    have hS : S = PT4.Ari.Basic E P := hS
    subst hS
    obtain ⟨V, fV, Q, e, a0, a1, a2, -, -, a5, -, -, a8⟩ := PT4.Fdm.famFacetAll D hD ν E P hne I (fun y => (F y).1) (fun y => (F y).2.1) (same F).2 hF N
    obtain ⟨y0, hy0⟩ := hne
    obtain ⟨Θ, b1, b2⟩ := a8 ⟨y0, hy0⟩
    refine ⟨V, fV, Q ⟨y0, hy0⟩, e, Θ, a0, a1 _, b1, b1.fields, fun w => ?_⟩
    have h := (b2 w _).1 rfl
    exact a5 _ V w.1 (Equiv.refl V) (proj_comb h) h
  · obtain ⟨ν, fν, S, F, Th, a0, a1, a2, a3, a4, a5⟩ := face_only D (D + 1) I g hg V v e hv ⟨G, facet_face_dim hG⟩
    exact ⟨ν, fν, S, F, Th, a0, a1, a2, a3, a4, fun w => face_facet_dim (F _).2.1 w.2.1 (a5 w)⟩

/-! ## 2. The face theorem -/
/-- one dimension down: a pyramid over the family -/
theorem FaceOccurs.down_one {j d : ℕ} (H : FaceOccurs (j + 1) d) : FaceOccurs j d := by
  intro I _ g hg ν _ S F hS hne hF N
  obtain ⟨V, fV, v, e, Th, a0, a1, a2, a3, a4⟩ := H (Option I) (pyr g) (poly_pyr hg) ν S (fun y => pyrR (F y)) hS hne (fun o a => by
    have c0 : Reg (Subtype.val : S → ν → ℝ) fun _ => (0 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 0
    have c1 : Reg (Subtype.val : S → ν → ℝ) fun _ => (1 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 1
    rcases o with _ | i <;> refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa [pyrR, pyr] using c1
    · simpa [pyrR, pyr] using c0
    · simpa [pyrR, pyr] using c0
    · simpa [pyrR, pyr] using hF i a) N
  exact ⟨V, fV, v, e ∘ some, Th, a0, a1, a2, a3, fun w => PT4.Fd.FaceAs.trans (ε := some) (e := e) (faceAs_pyr _) (a4 w)⟩

theorem FaceOccurs.down_to {j d : ℕ} (k : ℕ) (H : FaceOccurs (j + k) d) : FaceOccurs j d := by
  induction k with
  | zero => exact H
  | succ k ih => exact ih (FaceOccurs.down_one H)

/-- ONE MARKED FACE of any dimension j < d, for each d ≥ 4 -/
theorem one_face_dim {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) : OneFace j d := by
  refine ⟨?_, face_only j d⟩
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  have top : FaceOccurs D (D + 1) := fun I _ g hg ν _ S F hS hne hF N => by
    obtain ⟨V, fV, v, e, Th, a0, a1, a2, a3, a4⟩ := (one_facet_dim D (by omega) I g hg).1 ν S F hS hne hF N
    exact ⟨V, fV, v, e, Th, a0, a1, a2, a3, fun w => facet_face_dim (a4 w)⟩
  exact FaceOccurs.down_to (D - j) (by rwa [Nat.add_sub_cancel' (by omega)])

/-! ## 3. The range is exact -/
/-- a marked face that contains all vertices: the face is the polytope -/
theorem whole_face {d : ℕ} {I V : Type} {g : I → Fin d → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs g w e) (hs : Function.Surjective e) : IsProjIso g w (Equiv.ofBijective e ⟨h.1, hs⟩) := by
  obtain ⟨-, -, φ, c, h1, h2⟩ := h
  exact ⟨LinearEquiv.ofInjectiveEndo φ h1, c, h2⟩

/-- for EACH j-polytope g the constant family on two points is excluded if d ≤ 3 or j ≥ d -/
theorem two_const {j d : ℕ} {I V : Type} [Finite V] {g : I → Fin j → ℝ} (hg : IsPolytope g) {v : V → Fin d → ℝ} (hv : IsPolytope v) {e : I → V} (hc : Nat.card (Cls v) = 2) (h : ∀ w : Real v, FaceAs g w.1 e) : j < d ∧ 4 ≤ d := by
  have := Fintype.ofFinite V
  refine ⟨?_, (k_occurs_iff d 2 le_rfl).1 ⟨V, inferInstance, v, hv, hc⟩⟩
  have r1 := rk_marked hg (h (base hv))
  have r2 := rk_univ hv
  by_cases hu : Set.range e = Set.univ
  · have r1 : rk (hom v) (Set.range e) = j + 1 := r1
    rw [hu, r2] at r1
    obtain rfl : d = j := by omega
    exfalso
    have hs := Set.range_eq_univ.1 hu
    have one : ∀ a b : Cls v, a = b := fun a b => by
      obtain ⟨w, rfl⟩ := cl_surj a
      obtain ⟨w', rfl⟩ := cl_surj b
      refine cl_eq.2 ?_
      have := proj_trans (proj_symm (whole_face (h w) hs)) (whole_face (h w') hs)
      simpa using this
    have : Subsingleton (Cls v) := ⟨one⟩
    have := Finite.card_le_one_iff_subsingleton (α := Cls v) |>.2 this
    omega
  · have r3 := face_rk_lt ((isFace_vf v _).1 (h (base hv)).2.1) (Set.ssubset_univ_iff.2 hu)
    have r1 : rk (hom v) (Set.range e) = j + 1 := r1
    omega

theorem face_range {j d : ℕ} (H : FaceOccurs j d) : j < d ∧ 4 ≤ d := by
  have hg := PT4.Dim.splx_poly j
  obtain ⟨V, fV, v, e, Th, -, a1, -, -, a4⟩ := H _ (PT4.Dim.splx j) hg _ Two (fun _ => base hg) two_basic two_ne (fun o a => by
    have : ∃ q : ℚ, PT4.Dim.splx j o a = q := by
      rcases o with _ | i
      · exact ⟨0, by simp [PT4.Dim.splx]⟩
      · by_cases h : a = i
        · subst h; exact ⟨1, by simp [PT4.Dim.splx]⟩
        · exact ⟨0, by simp [PT4.Dim.splx, h]⟩
    obtain ⟨q, hq⟩ := this
    show Reg _ fun _ => PT4.Dim.splx j o a
    rw [hq]; exact reg_const _ q) 0
  exact two_const hg a1 ((Nat.card_congr Th.toEquiv).trans two_card) a4

/-- THE FACE THEOREM WITH ITS EXACT RANGE: j < d and d ≥ 4 -/
theorem face_theorem : FaceTheorem := fun _ _ => ⟨fun H => face_range H.1, fun h => one_face_dim h.1 h.2⟩

/-- the 4-polytope of the test: the pyramid over the pyramid over a pentagon, 7 vertices -/
def g7 : Option (Option (Fin 5)) → Fin 4 → ℝ := pyr (pyr (PT4.Dim3.par 5))

theorem g7_poly : IsPolytope g7 := poly_pyr (poly_pyr (PT4.Dim3.par_poly 5 (by norm_num)))

end PT4.Hd
