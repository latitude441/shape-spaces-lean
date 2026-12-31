/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Exact
public import Library.FacesAnyDim.Witness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Insertion of the four theorems.

Notes on the statements. EVERY realization is meant. Each marked face is seen up to its own projective map; the joint position of the marked faces is not in the statement. No cited theorem, no hypothesis.

=== STATEMENTS
* faces_any_dim : The conjunction of four statements. WORDS. Setting. A d-polytope is given by the finite list of its vertices in R^d (convex position, affine span R^d, each listed once); the vertices have names. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v, not only one near v. A CLASS of v is a class of realizations under projective maps that are defined on the whole polytope and keep the names; reflections are allowed. The space Cl(v) of the classes has the quotient topology. BASIC set: all real solutions of finitely many polynomial equations and strict inequalities with rational coefficients, in finitely many coordinates. REGULAR over Q: ONE quotient of two polynomials with rational coefficients, whose denominator has no zero on the set. A class is OVER a subfield L of R if SOME realization in it has all coordinates in L. A marked face of w of shape G is a list e of different vertices of w, one for each name of G, that is the set of all vertices of a face of w, projectively equivalent to G vertex by vertex (G can have a smaller dimension than w). THEOREM. PART 1 (`TheoremA`) (finitely many marked faces, every dimension d >= 4). (i) Let J be a finite set (it can be empty); for each j in J let g_j be a polytope of a dimension r_j < d. Let S be a non-empty basic set, F_j(y), y in S, realizations of g_j with coordinates regular over Q in y, and N a number. There are a d-polytope v with more than N vertices, lists e_j that are pairwise disjoint, and a homeomorphism T from Cl(v) to S, such that in EVERY realization w of v and for each j the list e_j is a face of w with the shape of F_j(T(class of w)); T is regular over Q in both directions (there is a regular choice of a realization for each point of S); a class is over L exactly if all coordinates of its point are in L. (ii) For each d-polytope v with finitely many marked faces of the shapes of realizations of g_j (these can overlap and have any dimension) there are such S, F_j, T. PART 2 (`TheoremARange`) (exact range). For each natural number d: the clause (i) of part 1 for d holds if and only if d >= 4. PART 3 (`WholeFaceFalse`). For each d the clause (i) with "r_j <= d" in the place of "r_j < d" is false. PART 4 (`TwoFacesFive`) (a witness for d = 5). For each N there is a 5-polytope v with more than N vertices, uncountably many classes, and two disjoint lists e1 (5 names) and e2 (7 names), such that in every realization w of v there is a realization G of the pentagon with the vertices (i, i^2), i = 0, .., 4, such that e1 is a face of w of the shape G and e2 is a face of w of the shape of the double pyramid over the same G; and the pentagons of two realizations in different classes are not projectively equivalent BY A MAP THAT KEEPS THE NAMES. READ WITH CARE. JOINT POSITION IS NOT KEPT. Each marked face is seen up to ITS OWN projective map. Nothing is said on how the marked faces lie to each other. PART 3 DENIES ONLY A STATEMENT "FOR ALL DATA". A marked face of dimension d has all vertices of the polytope, so the clause "more than N vertices" alone makes the changed clause fail. Part 3 shows no deeper obstruction in dimension d. PART 2 is on clause (i) only and includes d = 0, 1, 2, 3. It says that clause (i) fails there for some data. It does not say that it fails for each datum, and it says nothing on clause (ii) for d <= 3. PART 4: the pentagons of different classes are different AS PENTAGONS WITH NAMES. A projective map that turns or reflects the pentagon is not excluded. It is not said that each pentagon with names occurs. EVERY REALIZATION is meant, not only the realizations near v. The list J can be empty; then clause (i) says that each non-empty basic set is the class space of a d-polytope with more than N vertices. The dimensions r_j can differ and can be 0 or 1. F_j can be constant. THE FIELD CLAUSE follows from the regularity in both directions. "The shapes F_j(y) are over L" is not in the statement; it follows from the regularity if y is over L. S IS NOT EMPTY cannot be left out of clause (i) (test Ned, `empty_bad`, in Lean). NOT SAID: that v is unique or small; that the marked faces in (ii) are disjoint; anything for empty S; "no symmetry"; anything on classes without names; that the shapes F_j(y) are over L; joint position of the marked faces.
-/

/-! # Faces any dim

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.DmaT

export PT4.G (Real)

end PT4.DmaT

open MvPolynomial Module

namespace PT4.DmaT

open PU6 (IsPolytope)

open PT4.G PT4.GConv PT4.Dma

/-- (3) with "r j ≤ d" in the place of "r j < d" clause (i) is false, for each d. This denies a statement FOR ALL data; "more than N vertices" alone makes it fail, since a marked face of dimension d has all vertices of the polytope -/
def WholeFaceFalse : Prop := ∀ d : ℕ, ¬ FacesOccurR (· ≤ d) d

/-- (4) A WITNESS FOR d = 5: a pentagon and the double pyramid over the same pentagon, in each realization, as two disjoint marked faces (dimensions 2 and 4) of a 5-polytope with uncountably many classes; the pentagons of realizations of different classes are not projectively equivalent by a map that keeps the names -/
def TwoFacesFive : Prop := ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 5 → ℝ) (e1 : Fin 5 → V) (e2 : Option (Option (Fin 5)) → V), N < Fintype.card V ∧ IsPolytope v ∧ Disjoint (Set.range e1) (Set.range e2) ∧ Uncountable (Cls v) ∧
    (∀ w : Real v, ∃ G : Real (PT4.Dim3.par 5), FaceAs G.1 w.1 e1 ∧ FaceAs (pyr (pyr G.1)) w.1 e2) ∧
    ∀ w w' : Real v, cl w ≠ cl w' → ¬ ∃ G : Real (PT4.Dim3.par 5), FaceAs G.1 w.1 e1 ∧ FaceAs G.1 w'.1 e1

/-- THE MAIN THEOREM OF THIS FILE: (1) for each d ≥ 4 the families of finitely many disjoint marked faces of dimensions < d are exactly the lists of regular families over non-empty basic sets; (2) clause (i) holds for d if and only if d ≥ 4; (3) a marked face of dimension d cannot be allowed; (4) a witness for d = 5 -/
theorem faces_any_dim : TheoremA ∧ TheoremARange ∧ WholeFaceFalse ∧ TwoFacesFive := ⟨theoremA, theoremA_range, false_whole, two_faces_five⟩

end PT4.DmaT
