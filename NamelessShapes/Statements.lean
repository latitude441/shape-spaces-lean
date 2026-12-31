/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.BasicModel
public import Library.NamelessSpaces.CutEdges
public import Library.NamelessSpaces.CutStar
public import Library.NamelessSpaces.EveryHomeo
public import Library.NamelessSpaces.ExactSetup
public import Library.NamelessSpaces.FiveSteps
public import Library.NamelessSpaces.FixedFlag
public import Library.NamelessSpaces.GroupBase
public import Library.NamelessSpaces.GroupMarks
public import Library.NamelessSpaces.NamelessIntro
public import Library.NamelessSpaces.NeedNoref
public import Library.NamelessSpaces.NumberField

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Each theorem of this file is the theorem of the same name in the library, applied to the same data; the statement is a copy of the one there. So the proof of each is one line, and the mathematical proof stands in the comment before the theorem of the library. In short, with the printed numbers:

Lemma 2.1. Two realizations are equivalent without names exactly if a renaming of one by an automorphism is equivalent to the other one with names. So both spaces are quotients of the space of realizations by one relation.
Theorem D. Lemma 2.2 replaces S by a closed basic set on which G permutes the coordinates. Lemmas 2.3, 3.1 and 3.2 give a carrier: polytopes X(y) on which G acts, with the marked faces and a set V_0 of simple vertices on which G acts freely. Lemma 3.3 defines the cuts of the special edges with slopes that depend on y, and Lemma 3.4 makes them such that hosts of the companion paper can be glued at V_0. By the rigidity of the hosts and Lemma 3.5 each realization shows one point y of S. This gives Lemmas 3.6 and 3.7, so the shape space with names is S. Section 4 shows by Steps 4.a to 4.e and Lemma 4.1 that there are no other automorphisms than those of G.
Theorem C. Embed G into O(d) without reflections by adding the determinant as an entry, and apply Theorem D without marked faces and Lemma 2.1. A finite group with fewer than d elements acts on R^(d-1) by its regular representation.
Theorem A. (i) Replace each inequality g_j >= 0 by g_j = z_j^2 and divide by the signs of the z_j with Theorem C. (ii) A difference of complexes is given by such equations and inequalities. (iii) The shape space without names is the quotient of a basic set by a finite group. (iv) follows from (ii), (iii) and the triangulation theorem. In this file (iv) has that theorem as a hypothesis; TheoremAWithoutHypothesis.lean proves (iv) without it.
Theorem B. A basic set that is open in a real algebraic set has at each point an even number of half-branches, so an odd star does not occur with names. Even stars are unions of lines, and all stars and the interval occur as quotients by Theorem A (i).
Corollaries 1.1, 1.3 and 1.4. Apply Theorem C or D to finite sets S. Corollary 1.2. An affine map that takes the vertices of W(y) onto themselves gives an automorphism, and this is s(g) with gy = y.
Theorem E. Stretch the vertices on one side of the mirror. If the component is compact, the cyclic products of the values of the facet forms stay bounded away from 0, and this leaves the two cases.
Condition (1.1). For the group of all signed permutations and a set S with one point, Theorem E bounds the number of the vertices by 2^d.

=== STATEMENTS
* thm_C : (Printed Theorem A.) (i) For all natural numbers n, k, all finite sets E, H of polynomials in n variables with rational coefficients and all lists g_1, .., g_k of such polynomials: if the set X of the x in R^n with f(x) = 0 for f in E, g_j(x) >= 0 for all j and h(x) > 0 for h in H is not empty, then for each d >= max(4, k+1) and each N there is a d-polytope with a finite set of more than N names whose shape space without names is homeomorphic to X. (ii) For each n, each finite set I and all complexes K and L on I such that L is contained in K, each member of K has at most n+1 elements and the spaces |K| and |L| are different: for each d >= max(4, n+1) and each N there is a d-polytope with more than N vertices whose shape space without names is homeomorphic to |K| - |L|. (iii) For each d >= 0 and each d-polytope the shape space without names is locally compact, and it is homeomorphic to a bounded set T in some R^m that is a finite union of basic sets and is the intersection of its closure with an open set. (iv) If the triangulation theorem of Lojasiewicz holds, then for each non-empty topological space X: X is homeomorphic to the shape space without names of some polytope of some dimension d >= 0 if and only if X is homeomorphic to |K| - |L| for a finite set I and complexes K, L on I with L contained in K.
* thm_D : (Printed Theorem B.) For each m >= 1: (i) if m is odd, then for each d and each d-polytope no open subset of the shape space with names is homeomorphic to the star T_m; for each d and each d-polytope the shape space with names is not homeomorphic to [0,1]; (ii) if m is even, then for each d >= 4 and each N there is a d-polytope with more than N vertices whose shape space with names is homeomorphic to T_m; (iii) for each d >= 4 and each N there are d-polytopes with more than N vertices whose shape spaces without names are homeomorphic to T_m and to [0,1]. Here T_m is the quotient of m copies of [0,1) by the identification of their points 0.
* cor_count : (Printed Corollary 1.1.) For each d >= 4 and all N, k, l with 1 <= l <= k there is a d-polytope with more than N vertices that has exactly k classes with names and exactly l classes without names. For each d and each d-polytope with a finite number k of classes with names, the number l of the classes without names satisfies 1 <= l <= k.
* thm_B : (Printed Theorem C.) (a) Let d >= 4 and let G be a finite group with an injective homomorphism into O(d-1), acting by basic maps on a non-empty basic set S. For each N there are a d-polytope with more than N vertices, an isomorphism s from G to the group of its automorphisms, a homeomorphism Theta from the shape space with names to S and a homeomorphism Theta_0 from the shape space without names to S/G such that Theta(s(g) c) = g Theta(c) for all g in G and all classes c, and such that Theta_0 takes the class without names of w to the orbit of Theta(class of w). (b) Each finite group with fewer than d elements has an injective homomorphism into O(d-1).
* thm_A : (Printed Theorem D.) Let d >= 4, let G be a finite subgroup of O(d) that acts by basic maps on a non-empty basic set S such that no element of G that is a reflection fixes a point of S; let G act on a finite set J such that only 1 fixes an element of J; for j in J let F_j(y), y in S, be realizations, with coordinates regular on S, of an r_j-polytope Phi_j with r_j < d and a finite set of names, such that Phi_(hj) = Phi_j and F_(hj)(hy) = F_j(y). For each N there are a d-polytope with more than N vertices, an isomorphism s from G to the group of its automorphisms, a homeomorphism Theta from its shape space with names to S, realizations W(y) and lists e_j of names such that: W is continuous, the class of W(y) is the inverse image of y under Theta, (i) Theta(s(g) c) = g Theta(c) for all g and all classes c, (ii) g takes W(y)_a to W(gy)_(s(g)a), the lists e_j have no common members for different j, (iii) e_(hj) = s(h) e_j name by name, and in every realization w the list e_j is a marked face with the shape F_j(Theta(class of w)).
* cor_affine : (Printed Corollary 1.2.) Let G be a group, G -> O(d) a homomorphism, S a topological space with an action of G, v a finite list of points in R^d, s an isomorphism from G to the group of the automorphisms of v, Theta a homeomorphism from the shape space with names of v to S, and W(y), y in S, realizations of v with the properties (i) and (ii) of Theorem D, continuous in y and in the class of y. Then for each y in S an affine map T of R^d takes the set of the vertices of W(y) onto itself if and only if there is a g in G with gy = y such that T is the isometry of g.
* cor_finite : (Printed Corollary 1.3.) For each d >= 4, each finite subgroup G of O(d), each k >= 1 such that k is even or G contains no reflection, and each N there is a d-polytope with more than N vertices that has exactly k classes with names and a group of automorphisms isomorphic to G.
* cor_exchange : (Printed Corollary 1.4.) Let d >= 4, let r be a linear isometry of R^d with r r = 1 and r not 1, let A and B be realizations with rational coordinates of a k-polytope, k < d, with a finite set of names. For each N there are a d-polytope with more than N vertices, a permutation s of the names, not 1, such that the automorphisms are exactly 1 and s, two different classes c1 and c2 that are all classes with names, and lists e1 and e2 = s(e1) of names without a common member such that: in each realization in c1 the lists e1 and e2 are marked faces with the shapes A and B, in each realization in c2 they are marked faces with the shapes B and A; and there are realizations w in c1 and w' in c2 with r(w_a) = w'_(s(a)) for all names a.
* thm_E : (Printed Theorem E.) Let v be a d-polytope with a finite set of names, w a realization of v and T an affine reflection of R^d that takes the set of the vertices of w onto itself. There is exactly one permutation s of the names with T(w_a) = w_(s(a)) for all a; it is an automorphism; and if the connected component of the class of w in the shape space with names is compact, then there is a facet A such that s(A) is a facet, s(A) is not A and each name is in A or in s(A), or there is a name a with s(a) not a such that each facet contains a or s(a). An affine reflection is an affine map T, not the identity, with T T = 1 that fixes each point of a hyperplane.
* lem_forget : (Printed Lemma 2.1.) For each list v of points of R^d there is a homeomorphism from the quotient of the shape space with names by the group of the automorphisms of v to the shape space without names; it takes the orbit of the class of w to the class without names of w.
* lem_model : (Printed Lemma 2.2.) Let a finite group G act by basic maps on a set S in a finite-dimensional space, and let k1 be a real algebraic number. Then there are a closed basic set T in some R^n and a homeomorphism from S to T such that G acts on T by permutations of the coordinates, which map T onto T as a set of R^n, the coordinates of the inverse map are regular on T, and one coordinate is k1 at all points of T.
* lem_field : (Printed Lemma 2.3.) For each finite subgroup G of O(d) there are c in O(d) and a subfield K of the real numbers of finite degree over the rational numbers such that all entries of c g c^(-1) are in K for g in G.
* lem_base : (Printed Lemma 3.1.) Let d >= 4, let a finite group G act on R^d by an injective homomorphism into O(d) with entries in Q(k), and let one coordinate be equal to k on S. For each M there are a d-polytope X with vertices in Q(k), on whose names G acts as it acts on the points, such that X is a carrier for which all vertices are in V_0, and M vertices v_1, .., v_M such that the M |G| vertices g v_i are different and no facet contains two of them.
* lem_marks : (Printed Lemma 3.2.) Let d = D + 1 >= 4, let S be a non-empty basic set on which G acts by regular maps, let no reflection in G fix a point of S, let the entries of G be in Q(k) for a number k that is a coordinate on S, let G act on a finite set J such that only 1 fixes an element, and let F_j(y) be regular families of realizations of (d-1)-polytopes with F_(hj)(hy) = F_j(y). Then there is a carrier X(y), y in S, with a set V_0 and lists e_j of names outside V_0 that have no common members for different j, such that e_(hj) = h e_j and for each y the list e_j is a facet of X(y) with the shape F_j(y).
* cuts_well_defined : (Printed Lemma 3.3.) Let G keep the norm of the points of S. The cuts of an edge do not depend on the choice of the group element in their definition, and the cut of the edge gvw with the slope r for gy at gz is the cut of the edge vw with the slope r for y at z.
* lem_star : (Printed Lemma 3.4.) Let D >= 3 (the dimension is D + 1), S a closed non-empty basic set, and let an open family of polytopes over S with facet forms h be given on which G acts as on a carrier. Then there are names for the edges and corners, compatible with G, such that for all regular forms th(l) with the values -1 and 1 at the two ends of the edge l, all regular slopes w(l,r) with absolute value at most 1 and all finite lists of pairs (r,r') of slopes that are not the first one: there are positive rational vectors a^r_l, one list for each orbit of edges, with a^0 - 2 a^r + a^(r') different from 0 in each coordinate, a rational kappa in (0,1) and natural numbers c, m >= 1 such that the conclusion of the lemma holds with the depth 1/(c(1 + |y|^2)^m).
* edge_knows : (Printed Lemma 3.5.) Let no reflection in G fix a point of S and let G keep the norm. Let A be a linear bijection of R x R^d that takes the forms of all facets through an edge vw of the special graph, and all cuts of this edge, for y'' to positive multiples of the ones for y'. If only 1 keeps the edge, then y'' = y' and A is a positive multiple of the identity. If s, not 1, keeps the edge, then this holds, or y'' = s y' and A is a positive multiple of s.
* every_and_homeo : (Printed Lemmas 3.6 and 3.7.) Let the dimension be m + 1 >= 4, S a closed non-empty basic set, X a carrier over S, G acting by regular maps that keep the norm, with regular entries, and let no reflection in G fix a point of S. Then there are cuts such that for each N there are hosts with at least N vertices, and for all such hosts the polytopes P(y) exist, and for each such family and each y0: each realization w of P(y0) is projectively equivalent, with the names, to P(y) for exactly one y; the map from the class of w to this y is a homeomorphism from the shape space with names of P(y0) to S; and it takes the action of s(g) to the action of g.
* automorphism_fixing_flag : (Printed Lemma 4.1.) An automorphism of the faces of a d-polytope that keeps each member of a complete flag of faces is the identity.
* three_kinds : (Printed Step 4.a.) Let P be a polytope with a system of large hosts L whose facts hold with the bound b. Each automorphism of P maps the set of the cube vertices to itself and the set of the sides to itself.
* full_facets_and_cycles : (Printed Step 4.b.) For P and L as in Step 4.a and each automorphism alpha of P there is a g in G such that s(g)^(-1) alpha keeps the cyclic order of the sides a_t, and that of the sides b_c, of the host at v_0 up to rotation and reflection, and keeps the set of its cube vertices.
* sides_fixed : (Printed Step 4.c.) An automorphism with the property of Step 4.b fixes each side of the host at v_0.
* cube_fixed : (Printed Step 4.d.) An automorphism with the property of Step 4.b fixes each cube vertex of the host at v_0.
* flag_fixed : (Printed Step 4.e.) An automorphism with the property of Step 4.b is the identity.
* condition_needed : (The sentence "Condition (1.1) is needed".) For no d >= 4 does Theorem D hold without the condition that no reflection in G fixes a point of S. In its conclusion the family W(y) stands in the form: G acts on it as in (ii), and Theta(class of W(y)) = y.

=== FIDELITY
How each statement differs from the printed text, with the printed number. "No difference in content" means: the same claim, written with the definitions of the first note.
* All statements. A polytope is the finite list v of its vertices in R^d. A face is a set of names. `Real v` is the space of the realizations. `Cls v` and `Cls0 v` are the shape spaces with and without names, with the quotient topology. A finite subgroup G of O(d) is a finite group with an injective homomorphism into the linear isometries of R^d. "With more than N vertices" stands where the print has "arbitrarily many vertices".
* thm_C (Theorem A). Parts (i) to (iii): no difference in content; (iii) is for each d, 0 too. Part (iv) is WEAKER than the print: it has the triangulation theorem as a hypothesis. `Triangulation.theorem_A_full` in TheoremAWithoutHypothesis.lean has all four parts with no such hypothesis.
* thm_D (Theorem B). No difference in content. T_m is the quotient of m copies of [0,1) by the identification of their points 0, for m >= 1.
* cor_count (Corollary 1.1). No difference in content. That the numbers of classes are finite is a separate clause.
* thm_B (Theorem C). WEAKER than the print: G embeds in O(d-1). The print has each finite group that embeds in O(d) without reflections. `Reflections.theorem_C_printed` in TheoremCGroups.lean is the printed form.
* thm_A (Theorem D). WEAKER than the print in two points: the coordinates of the marked faces F_j(y) are regular functions of y, where the print has basic maps, and part (iv) is absent. `Reflections.theorem_D_basic_marks` in BasicMarks.lean is the printed form.
* cor_affine (Corollary 1.2). WEAKER than the print: it is for affine maps. The print has all projective maps that are defined on conv W(y). `Reflections.projective_symmetries_iff` in ProjectiveSymmetriesIff.lean is the printed form. The polytope is any one with the properties (i) and (ii), and S is any space with an action.
* cor_finite (Corollary 1.3), cor_exchange (Corollary 1.4). No difference in content.
* thm_E (Theorem E). No difference in content. The automorphism s is the only permutation of the names with T(w_a) = w_(s(a)), and this is a part of the claim. The sharper form, Theorem 8.1, is `Reflections.theorem_E_sharp` in ReflectionsCompact.lean.
* lem_forget (Lemma 2.1). More general: v can be any list of points.
* lem_model (Lemma 2.2). More general: S can be empty. The constant coordinate has a given real algebraic value.
* lem_field (Lemma 2.3). No difference in content.
* lem_base (Lemma 3.1). More general: S need not be closed. The field K of the print is Q(k), where k is a coordinate that is constant on S.
* lem_marks (Lemma 3.2). More general: G acts by regular maps, where the print has permutations of the coordinates, and S need not be closed.
* cuts_well_defined (Lemma 3.3). More general: each d >= 1.
* lem_star (Lemma 3.4). It is for a family of polytopes with facet forms, regular slopes in [-1,1] and regular forms with the values -1 and 1 at the ends of the edges, not for a G-carrier with the printed slopes. The integer omega is 40, and epsilon(y) is 1/(c(1+|y|^2)^m). `SameCuts.lemma_3_4_rational` in SameCuts.lean is the printed statement for a G-carrier.
* edge_knows (Lemma 3.5). No difference in content; d is any number >= 1.
* every_and_homeo (Lemmas 3.6 and 3.7). The two lemmas are one theorem. It also says that the cuts, the hosts and the polytopes P_y exist. G acts by regular maps that keep the norm; the print has permutations of the coordinates.
* automorphism_fixing_flag (Lemma 4.1). No difference in content. The flag has the d proper non-empty faces.
* three_kinds, full_facets_and_cycles, sides_fixed, cube_fixed, flag_fixed (Steps 4.a to 4.e). The polytope with its large hosts (`Large`) and the facts on the hosts (`Facts`) are hypotheses. `Remarks.steps_for_the_polytope` in StepsForTheHosts.lean has the five steps for the printed polytope with no hypothesis on hosts.
* condition_needed (the claim that condition (1.1) cannot be dropped, Section 8.1). For each d >= 4 the group and the set S of the print give the counterexample. It is not said that the condition is needed for each single group; the print does not claim this.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): thm_D, cor_count, cor_finite, cor_exchange, thm_E, lem_field, lem_base, lem_marks, cuts_well_defined, edge_knows, every_and_homeo, automorphism_fixing_flag, three_kinds, full_facets_and_cycles, sides_fixed, cube_fixed, flag_fixed SAME. lem_forget, lem_model, condition_needed STRONGER. thm_C, thm_B, thm_A, cor_affine, lem_star WEAKER; what is missing, and the theorem that has it, is in the notes above.
-/

/-!
# Projective realization spaces of unlabeled polytopes and equivariant universality: the numbered statements

The statements of the paper that have a proof in Lean. A statement with several parts can be several theorems. Each proof is one use of the theorem of the same name in
`Library/`, and the statement is a copy of the one there. `CLAIMS.tsv` lists the printed numbers, and `CORRESPONDENCE.md` compares each statement with the printed text.
-/

namespace NamelessShapes

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Theorem A.** -/
theorem thm_C :
    (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
      X = {x | (∀ f ∈ E, MvPolynomial.aeval x f = 0) ∧ (∀ j, 0 ≤ MvPolynomial.aeval x (g j)) ∧ ∀ h ∈ P, 0 < MvPolynomial.aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ X)) ∧
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), PT4.Cor.Cx K → PT4.Cor.Cx L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → PT4.Cor.Sp K ≠ PT4.Cor.Sp L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), PT4.Sa.SemiAlg T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = _root_.closure T ∩ U) ∧ Nonempty (Cls0 v ≃ₜ T)) ∧
    (PT4.Cor.Lojasiewicz → ∀ (X : Type) [TopologicalSpace X] [Nonempty X], (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ Cls0 v)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) :=
  PL.N1.thm_C

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Theorem B.** -/
theorem thm_D (m : ℕ) (hm : 1 ≤ m) :
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (Cls v), IsOpen U → IsEmpty (U ≃ₜ Tm m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (Cls v ≃ₜ Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls v ≃ₜ Tm m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ, (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Tm m)) ∧
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Icc (0 : ℝ) 1)) :=
  PL.N1.thm_D m hm

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Corollary 1.1.** -/
theorem cor_count :
    (∀ (d : ℕ), 4 ≤ d → ∀ (N k l : ℕ), 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Finite (Cls v) ∧ Nat.card (Cls0 v) = l ∧ Finite (Cls0 v)) ∧
    (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ, Finite (Cls v) → Nat.card (Cls v) = k → Nat.card (Cls0 v) = l → 1 ≤ l ∧ l ≤ k) :=
  PL.N1.cor_count

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Theorem C.** -/
theorem thm_B :
    (∀ (d : ℕ), 4 ≤ d → ∀ (G : Type) [Group G] [Finite G], (∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r) →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty → (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb G S), N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))) ∧
    (∀ (d : ℕ) (G : Type) [Group G] [Finite G], Nat.card G < d → ∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r) :=
  PL.N1.thm_B

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Theorem D.** -/
theorem thm_A (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hb : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j) (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ Realizes ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ ∀ (w : PT4.G.Real v) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j) :=
  PL.N1.thm_A d hd G ρ hρ ν S hS hn hb noref J free I r φ hr hφ F hF eI er eφ eF N

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Corollary 1.2.** -/
theorem cor_affine {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v)
    (H : Realizes ρ v s Θ W) (y : S) (T : Ed d →ᵃ[ℝ] Ed d) :
    T '' Set.range (fun a => pE ((W y).1 a)) = Set.range (fun a => pE ((W y).1 a)) ↔ ∃ g : G, g • y = y ∧ ∀ x, T x = ρ g x :=
  PL.N1.cor_affine ρ v s Θ W H y T

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Corollary 1.3.** -/
theorem cor_finite (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (k : ℕ) (hk : 1 ≤ k) (h : Even k ∨ ∀ g, ¬ IsMirror (ρ g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Nonempty (G ≃* combAut v) :=
  PL.N1.cor_finite d hd G ρ hρ k hk h N

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Corollary 1.4.** -/
theorem cor_exchange (d : ℕ) (hd : 4 ≤ d) (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) (r1 : r ≠ 1) (I : Type) [Finite I] (k : ℕ) (hk : k < d) (g : I → Fin k → ℝ) (hg : IsPolytope g) (A B : PT4.G.Real g)
    (hA : ∀ i a, ∃ q : ℚ, A.1 i a = q) (hB : ∀ i a, ∃ q : ℚ, B.1 i a = q) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e1 e2 : I → V) (c1 c2 : Cls v) (W1 W2 : PT4.G.Real v), N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
      c1 ≠ c2 ∧ (∀ c : Cls v, c = c1 ∨ c = c2) ∧ (∀ i, e2 i = s (e1 i)) ∧ Disjoint (Set.range e1) (Set.range e2) ∧
      (∀ w : PT4.G.Real v, cl w = c1 → FaceAs A.1 w.1 e1 ∧ FaceAs B.1 w.1 e2) ∧ (∀ w : PT4.G.Real v, cl w = c2 → FaceAs B.1 w.1 e1 ∧ FaceAs A.1 w.1 e2) ∧
      cl W1 = c1 ∧ cl W2 = c2 ∧ ∀ a, r (pE (W1.1 a)) = pE (W2.1 (s a)) :=
  PL.N1.cor_exchange d hd r rr r1 I k hk g hg A B hA hB N

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1

/-- **Theorem E.** -/
theorem thm_E (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : PT4.G.Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      (∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) :=
  PL.N1.thm_E d V v hv w T hT hs

end

section
open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Syd (Ed pE IsMirror NoFix)
open PT4.Grp (combAut)
open PL.N1
variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ)
variable {v}

/-- **Lemma 2.1.** -/
theorem lem_forget : ∃ H : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ Cls0 v, ∀ w : PT4.G.Real v, H (Quotient.mk _ (cl w)) = cl0 w :=
  PL.N1.lem_forget

end

section
open MvPolynomial PT4.G
open PL.N1
variable {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S]

/-- **Lemma 2.2.** -/
theorem lem_model (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : S ≃ₜ T), Basic T ∧ IsClosed T ∧ (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ (∀ k : ν, Reg (Subtype.val : T → Fin n → ℝ) fun x => (ι.symm x).1 k) ∧ ∃ j, ∀ x ∈ T, x j = κ₁ :=
  PL.N1.lem_model hG κ₁ hκ

end

section
open Matrix
open PL.N1

/-- **Lemma 2.3.** -/
theorem lem_field (d : ℕ) (G : Subgroup (orthogonalGroup (Fin d) ℝ)) [Finite G] :
    ∃ (c : orthogonalGroup (Fin d) ℝ) (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K ∧ ∀ g ∈ G, ∀ i j, (c * g * c⁻¹ : orthogonalGroup (Fin d) ℝ).1 i j ∈ K :=
  PL.N1.lem_field d G

end

section
open Module Matrix Filter Topology PT4.G
open PU6 (IsPolytope IsFace)
open PL.N1
open PT4.Dm PT4.Dm.Prm PT4.GConv PT4.Mk PT4.Syd
open PT4Fin (Eh hom IsFacet)

/-- **Lemma 3.1.** -/
theorem lem_base {d : ℕ} (hd : 4 ≤ d) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (ρi : Function.Injective ρ) {ν : Type} (S : Set (ν → ℝ)) [MulAction G S]
    (κ : ℝ) (j : ν) (hj : ∀ x ∈ S, x j = κ) (hK : ∀ g (i k : Fin d), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ}) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : V → Fin d → ℝ) (v : Fin M → V), GCarrier ρ S pm (fun _ => X) Set.univ ∧ (∀ a k, X a k ∈ IntermediateField.adjoin ℚ {κ}) ∧
      Function.Injective (fun p : G × Fin M => pm p.1 (v p.2)) ∧ ∀ F, IsFacet X F → ∀ p q : G × Fin M, pm p.1 (v p.2) ∈ F → pm q.1 (v q.2) ∈ F → p = q :=
  PL.N1.lem_base hd ρ ρi S κ j hj hK M

end

section
open Module Matrix Filter Topology PT4.G
open PU6 (IsPolytope IsFace IsCombIso)
open PL.N1
open PT4.Dm PT4.Syd PT4.Gf
open PT4Fin (Eh hom IsFacet)
open PT4.Jc (Edg edge_facets TopFam)
open PT4.Dma (CF MarkC Mark list_top shE shF)

/-- **Lemma 3.2.** -/
theorem lem_marks {D : ℕ} (hd : 4 ≤ D + 1) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed (D + 1) ≃ₗᵢ[ℝ] Ed (D + 1))) (ρi : Function.Injective ρ) {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hG : ∀ (g : G) i, Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 i) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (κ : ℝ) (j0 : ν) (hj : ∀ x ∈ S, x j0 = κ) (hK : ∀ g (i k : Fin (D + 1)), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ})
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ j, Finite (I j)] (φ : ∀ j, I j → Fin D → ℝ)
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) a) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin (D + 1) → ℝ) (V0 : Set V) (e : ∀ j, I j → V), GCarrier ρ S pm X V0 ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ j i, e j i ∉ V0) ∧
      (∀ h j i, e (h • j) i = pm h (e j (cast (eI h j) i))) ∧ ∀ y j, IsFacet (X y) (Set.range (e j)) ∧ FaceAs (F j y).1 (X y) (e j) :=
  PL.N1.lem_marks hd ρ ρi S hS hn hG noref κ j0 hj hK J free I φ F hF eI eF

end

section
open PL.N2
open Module Matrix
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (hom Eh IsFacet isFacet_iff face_vertex finrank_Eh)
open scoped Classical
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- **Lemma 3.3.** -/
theorem cuts_well_defined (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) :
    (∀ v w, Eg X V0 v w → ∀ g : G, s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) → ∀ r y z,
      D.Eo (D.rep s(v, w)) r (g⁻¹ • y) (ac (ρ g⁻¹).1 z) = D.Ec ρ s(v, w) r y z) ∧
    ∀ v w, Eg X V0 v w → ∀ (g : G) (r : Idx n (turn G (D.rep s(g • v, g • w)))) (r' : Idx n (turn G (D.rep s(v, w)))), HEq r r' → ∀ y z,
      D.Ec ρ s(g • v, g • w) r (g • y) (ac (ρ g).1 z) = D.Ec ρ s(v, w) r' y z :=
  PL.N2.cuts_well_defined C hn D

end

section
open Module Matrix Filter Topology PT4.Ari
open PL.N2.St
open PT4.Dm PT4.Jc PT4.Syd PT4.Fp PT4.Gf
open PT4.Fdm (TabR)
variable {D : ℕ} {G Q A Φ st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)}

/-- **Lemma 3.4.** -/
theorem lem_star (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty)
    {x : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2)} {h : Basic E0 H0 → Φ → EV (D + 2)} {Z : Φ → A ⊕ (G × Q) → Prop}
    (TF : TopFam E0 H0 x h Z) (x1 : ∀ y V, x y V 0 = 1) (S : GC Z) :
    ∃ (L : Type) (_ : Fintype L) (_ : MulAction G L) (J : Q → Type) (_ : ∀ q, Fintype (J q)) (C : CombJ D (G × Q) Φ L A fun v => J v.2),
      
      ((∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ (∀ l, Edg Z (C.e0 l) (C.e1 l)) ∧ (∀ v w, Edg Z v w → ∃ l, s(v, w) = s(C.e0 l, C.e1 l)) ∧
        (∀ l f, (Z f (.inr (C.e0 l)) ∧ Z f (.inr (C.e1 l))) ↔ ∃ i, C.tri l i = f) ∧ (∀ (g : G) l i, C.tri (g • l) i = g • C.tri l i) ∧
        ∀ (g : G) l, s(C.e0 (g • l), C.e1 (g • l)) = s(sh g (C.e0 l), sh g (C.e1 l))) ∧
      
      ∀ (μ : MulAction.orbitRel.Quotient G L → Type) [∀ o, Fintype (μ o)] (K : MulAction.orbitRel.Quotient G L → Type) [∀ o, Finite (K o)]
        (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (tr : ∀ o, K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)),
        (∀ l a, Reg E0 H0 fun y => th y l a) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e0 l)) = -1) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e1 l)) = 1) →
        (∀ l r, Reg E0 H0 fun y => w y l r) → (∀ y l r, |w y l r| ≤ 1) → (∀ o k, (tr o k).1 ≠ .inl 0 ∧ (tr o k).2 ≠ .inl 0) →
        ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (κ : ℚ) (c m : ℕ),
          ((∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) ∧ (∀ o k i, Tb o (.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧ ∃ δ, ∀ o, TabR δ (Tb o)) ∧
          (0 < κ ∧ κ < 1) ∧ (0 < c ∧ 0 < m) ∧
          Concl C Tb h (Pi.single 0 1) (fun y a => x y (.inl a)) th w κ fun y => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ :=
  PL.N2.St.lem_star hD cl hne TF x1 S

end

section
open PL.N2
open Module Matrix
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (hom Eh IsFacet isFacet_iff face_vertex finrank_Eh)
open scoped Classical
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- **Lemma 3.5.** -/
theorem edge_knows (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (y' y'' : S) (A : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1))
    (hH : ∀ Z, Fc X Z → v ∈ Z → w ∈ Z → Ap (HF (X y'') Z ∘ₗ A.toLinearMap) (HF (X y') Z))
    (hE : ∀ r, Ap (D.Ec ρ s(v, w) r y'' ∘ₗ A.toLinearMap) (D.Ec ρ s(v, w) r y')) :
    ((∀ g : G, s(g • v, g • w) = s(v, w) → g = 1) → y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∧
    ∀ s : G, s ≠ 1 → s(s • v, s • w) = s(v, w) → (y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∨ (y'' = s • y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • ac (ρ s).1 z) :=
  PL.N2.edge_knows C nf hn D e y' y'' A hH hE

end

section
open Module Matrix PT4.Ari
open PL.N2
open PT4.Fp (Reg)
open PT4.G (Cls Real cl)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- **Lemma 3.6, Lemma 3.7.** -/
theorem every_and_homeo (hm3 : 3 ≤ m) (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ D : CutData G X V0, ∀ N : ℕ, Nonempty (HostSys ρ D 40 N) ∧ ∀ H : HostSys ρ D 40 N, Nonempty (Glued H) ∧ ∀ P : Glued H, ∀ y0 : Basic E0 H0,
      (∀ w : Real (P.P y0), ∃! y, IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧
      ∃ Θ : Cls (P.P y0) ≃ₜ Basic E0 H0, (∀ (w : Real (P.P y0)) (y : Basic E0 H0), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y) ∧
        ∀ (g : G) (c : Cls (P.P y0)), Θ (PT4.W10.act (PT4.G.comb_symm (sg_comb C P hn g y0)) c) = g • Θ c :=
  PL.N2.every_and_homeo hm3 cl' hne C nf hn ga ρr

end

section
open PL.N2.Flag
open PU6 (IsPolytope IsFace IsCombIso)
open PT4.GConv (Vf rk vf_univ face_rk_lt isFace_vf vf_empty rk_univ)
open PT4.Mk (Cov aut_iff vertex_vf fix_face)
open PT4Fin (hom)

/-- **Lemma 4.1.** -/
theorem automorphism_fixing_flag {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {F : Fin d → Set V} (hF : CompleteFlag v F)
    {σ : Equiv.Perm V} (hσ : IsCombIso v v σ) (hk : ∀ i, σ '' F i = F i) : σ = 1 :=
  PL.N2.Flag.automorphism_fixing_flag hv hF hσ hk

end

section
open PL.N2.Ex
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical
open Large
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
include L F

/-- **Step 4.a.** -/
theorem three_kinds {α : Equiv.Perm W} (hα : IsCombIso P P α) : α '' {w | L.Cube w} = {w | L.Cube w} ∧ α '' {w | L.Side w} = {w | L.Side w} :=
  PL.N2.Ex.Large.three_kinds L F hα

end

section
open PL.N2.Ex
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical
open Large
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
include L F

/-- **Step 4.b.** -/
theorem full_facets_and_cycles {α : Equiv.Perm W} (hα : IsCombIso P P α) : ∃ g, L.Keeps ((L.act g)⁻¹ * α) :=
  PL.N2.Ex.Large.full_facets_and_cycles L F hα

end

section
open PL.N2.Ex
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical
open Large
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
include L F

/-- **Step 4.c.** -/
theorem sides_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) ∧ ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j) :=
  PL.N2.Ex.Large.sides_fixed L F hα K

end

section
open PL.N2.Ex
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical
open Large
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
include L F

/-- **Step 4.d.** -/
theorem cube_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : ∀ i t, α' (L.lg (1, .c i t)) = L.lg (1, .c i t) :=
  PL.N2.Ex.Large.cube_fixed L F hα K

end

section
open PL.N2.Ex
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical
open Large
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
include L F

/-- **Step 4.e.** -/
theorem flag_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : α' = 1 :=
  PL.N2.Ex.Large.flag_fixed L F hα K

end

section
open PL.N2.NoRef
open Module
open PU6 (IsPolytope IsFace)
open PT4Fin (Eh hom face_vertex)
open PT4.G (Real Cls cl)
open PT4.MirC (IsRefl compact_mirror)
open scoped Classical
variable {V : Type} {d : ℕ}

/-- **A sentence of the text without a number.** -/
theorem condition_needed {d : ℕ} (hd : 4 ≤ d) : ¬ GroupFacesNoRef d :=
  PL.N2.NoRef.condition_needed hd

end

end NamelessShapes
