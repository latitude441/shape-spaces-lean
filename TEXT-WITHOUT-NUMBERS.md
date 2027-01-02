# The mathematical text without a number

The paper has numbered statements, and it has mathematical sentences in the text between them, in the abstract, in the tables and in the captions of the figures. Every numbered statement has a Lean proof. This file lists the other sentences, in the order of the paper, and says for each one if it is formalized. It is for release `shape-spaces-v2.7`; the printed text is that of the longer edition of the paper, which is not public (see `README.md`, "Statements from a longer edition"), and "the paper" means that edition on this page. We shortened the sentences here; `NamelessShapes/CORRESPONDENCE.md` quotes the printed words of those with an entry of their own.

The list does not have definitions, notation, open questions, plans of proofs, references inside the paper, and the steps inside a printed proof. An AI system made it by reading the paper from the first to the last page. We know of no gap, but no program can check that it is complete.

| Word | Meaning | Lines |
|---|---|---|
| yes | a Lean theorem has the sentence; the line names it | 60 |
| in part | a Lean theorem has a part of the sentence; the line says which | 5 |
| by a numbered statement | the sentence repeats a numbered statement, or follows at once from the statements that the line names; those have Lean proofs | 47 |
| no | no Lean theorem has the sentence | 32 |
| cited | a result of another paper; the present paper does not claim it as its own | 15 |

## The sentences that are not formalized, or only in part

- **Section 1.1, the example of the circle.** The matrix diag(-1,-1,1,1) is a half-turn: it fixes the points of a plane, but not those of a hyperplane. *In part*: that it is no reflection is the step `signRep_not_reflection` in `ExampleInterval.lean`; the plane is in no statement.
- **Section 1.1, the example of the circle.** A reflection in a hyperplane cannot take the place of the half-turn: it would fix two points of the circle, but not all, and the circle is compact. *No*: it is a case of Corollary 8.3, which has a proof.
- **After Theorem 8.9 in Section 1.1.** The types of these polytopes are among the eleven in Shephard's list of projectively unique 4-polytopes. *No*: a comparison by hand with a printed table.
- **Section 1.2, after Figure 1.** The short reason: if the invariant polynomials are real at a point z that is not real, the conjugate of z is gz for some g; g has even order; the sum of the squares of the coordinates of z - gz is negative. *No*: it is a sketch of the proof of Theorem 6.6, which has a proof.
- **Section 1.3, after Theorem C.** There is no number d such that every finite group occurs in dimension d. *No*: the paper deduces it from a bound of [CLS21, Theorem 3.3].
- **Section 1.3, after Theorem C.** The space S need not be connected, an element of G can exchange its components, and the stabilizers can change from point to point. *No*: a remark on the generality; no example is stated.
- **Section 1.3, after Theorem D.** Property (iv) is false for a simplex. *In part*: `AuditExtra.Sanity.not_vertexFixing_seg` has it for the segment, that is for d = 1.
- **Caption of Figure 2.** The reflection exchanges two facets of the cube, and two vertices of the cross-polytope, for d = 3; all others are preserved. *In part*: `NamelessShapes.Remarks.cube` and `NamelessShapes.Remarks.cross_polytope` have the exchange for each d; the shape of the section with the mirror is in no statement.
- **Section 1.7.** If all elementary symmetric functions are non-negative, the polynomial ∏(t + x_i) has no positive zero, so no x_i is negative. *In part*: the conclusion is a part of `Short4.A.complex_system`; the reason is a step of its proof.
- **Section 2.2.** The function √y + √(1+y) is basic, with the auxiliary map (√y, √(1+y)). *No*: an example.
- **After Lemma 2.2.** A regular family over the model becomes a continuous family over S that need not be regular. *No*: no example is stated.
- **After Lemma 2.2, equation (2.1).** If G acts by regular maps and κ₁ is a regular function on S, the map ι can be chosen regular in both directions. *No*: the proof of Theorem 4.3 uses another model, `state_exR` in `Fields/States.lean`, in which G need not permute the coordinates.
- **Caption of Figure 4.** The property (H2) cannot hold for d = 2. *No*: a remark on the picture.
- **Caption of Figure 6.** The flags of the octahedron, its two kinds of edges, and the polytope X for ε₀ = 8/5 and ε₁ = 3/10. *No*: an example of Lemma 3.1, drawn one dimension lower; the lemma has a proof.
- **Section 3.4.** By (3.5) three cuts with these slopes and all but one of the forms H ⊃ l are independent where the three slopes are different. *No*: the text states it for the end of the proof of Lemma 3.5; the lemma has a proof.
- **Caption of Figure 8.** The polytope Q_v for d = 4 with four edges, five cuts at each edge and the listed vectors. *No*: a numerical example of Lemma 3.4 (a), which has a proof.
- **Section 4.2, after the proof of Corollary 1.2.** An affine map that fixes each vertex is the identity. *No*: one line from the definition of a d-polytope.
- **After Corollary 4.2.** Properties (i) and (ii) of Theorem D alone do not give this description: all realizations of a simplex are affinely equivalent. *No*: an example.
- **After Theorem 4.3.** In (c) the group must act by regular maps: gy is a regular function of y if Θ is regular in both directions. *No*: a remark on the hypothesis.
- **Section 4.3.** For G in O(d) the two meanings of the word reflection agree. *No*: a remark on two definitions.
- **After Corollary 4.5.** There are projectively unique 4-polytopes with rational vertices and with exactly five automorphisms; the group is generated by the companion matrix of x⁴+x³+x²+x+1, which is not orthogonal. *No*: the first part is a case of Corollary 4.5, which has a proof.
- **Caption of Figure 12.** The five spaces for the circle and the group {1,-1}²: two quotients are intervals and one is a circle. *No*: an example of Corollary 5.1, which has a proof.
- **Before Corollary 5.2.** The class of the marked facet depends only on w and e. *No*: a remark on a definition.
- **Caption of Figure 13.** The triangle without one closed side: the open double cone, and the orders of the stabilizers. *No*: an example of Corollary 6.3, which has a proof.
- **Caption of Figure 14.** Four actions of a group of order two with the same quotient, a circle. *In part*: `NamelessShapes.Reflections.circle_examples` has three of them and `antipodal_circle` in `CircleExample.lean` the fourth; the polynomial and the points of the drawing are in no statement.
- **After Corollary 6.7.** The space is then in general the space with names of another polytope. *No*: no theorem says that the two polytopes are different.
- **Captions of Figures 17 and 18.** The two cycle ratios on the pentagon: 9λ/((1+4λ)(4+λ)) tends to 0, and λ is not bounded. *No*: an example for the proof of Theorem E, which has another Lean proof.
- **After Theorem 8.6.** The square is projectively unique, and its automorphism group contains (Z/2)²; so d ≥ 3 is needed. *No*: an example.
- **After Theorem 8.9.** The types are among the eleven in Shephard's list. *No*: a comparison by hand with a printed table; the same sentence as in Section 1.1.
- **After the proof of Theorem 8.11.** The wedge over a facet of a cube is the product of a square and a triangle; the shape space of a simple d-polytope with k facets that is not a simplex has dimension kd - d(d+2); 3 for the cube and 4 for the wedge. *No*: an example that is not used.
- **After the proof of Theorem 8.16.** χ(g) = -1 if and only if s(g) exchanges the two facets that contain the polygon. *No*: Theorem 8.16 has a proof; this sentence is about the construction in it.
- **After the proof of Theorem 8.16.** The example of a group of order two and a finite set S: if g fixes no point there are such polytopes with more than N vertices; if g fixes a point, P has at most nine vertices. *No*: a case of Theorem 8.16 with the sentence before it.
- **After Theorem 8.19.** For the map F of the proof the line t ↦ F([w],t) is the line of the proof of Theorem 8.13, up to the sign of t. *No*: Theorem 8.19 states only that there is a map F with the printed properties.
- **After Question 9.2.** If q(X) ≤ 3 for all X, then Question 9.1 has a positive answer. *No*: an implication between two open questions.
- **After Question 9.2.** A subgroup of O(4) that is isomorphic to (Z/2)⁴ consists of all changes of signs in some orthonormal basis, and it contains reflections. *No*: linear algebra.
- **After Question 9.12.** The determinant of the vectors of the vertices a_0, …, a_d of a flag is never 0. *No*: the proof of the conclusion uses a continuous section in its place.
- **After Question 9.13.** The example of the pentagon with r = √2: the orbit polynomial is rational, and no realization in the class has rational coordinates. *No*: an example.

## All sentences

| Place | Sentence | Formalized | Lean theorem, or the reason |
|---|---|---|---|
| Abstract | Forgetting the labels gives, up to homeomorphism, exactly the non-empty spaces obtained by removing a subcomplex from a finite simplicial complex. | by a numbered statement | Theorem A (iv) |
| Abstract | With labels one gets exactly the non-empty real solution sets of finitely many polynomial equations and strict inequalities with rational coefficients. | yes | `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets`, `NamelessShapes.PrintedSentences.spaces_with_names` |
| Abstract | A closed interval occurs without labels, but never with them. | by a numbered statement | Theorem B |
| Abstract | A 4-polytope that is symmetric under an affine reflection and whose component is compact has at most nine vertices and one realization; the product of two triangles attains the bound. | by a numbered statement | Theorem 8.9 |
| Abstract | In each higher dimension such a polytope can have arbitrarily many vertices. | by a numbered statement | Corollary 8.12 (b) |
| Abstract | Forgetting the labels means dividing by the automorphism group of the face lattice. | by a numbered statement | Lemma 2.1 |
| Abstract | Every action of a finite group by polynomial maps with rational coefficients on one of these sets is the action of the automorphism group of some polytope on its realization space. | yes | `NamelessShapes.Remarks.polynomial_action` |
| Abstract | Every finite group and every real number field occur together, in every dimension at least four and at least the group order minus one. | by a numbered statement | Corollary 4.5 |
| Section 1.1 | The realizations of a 3-polytope modulo affine maps form an open ball (Steinitz); from dimension 4 on the topology is arbitrarily complicated (Mnëv, Richter-Gebert). | cited |  |
| Section 1.1 | The shape space with names is homeomorphic to a basic set; each non-empty basic set is the shape space of a d-polytope, for each d ≥ 4. | yes | `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets` |
| Section 1.1 | The space without names is the quotient of M(P) by Aut(P), which is finite. | by a numbered statement | Lemma 2.1 |
| Section 1.1 | The quotients of non-empty basic sets by finite groups that act by basic maps are the spaces of Theorem A (iv), and all these actions come from polytopes. | by a numbered statement | Theorem C with Lemma 2.1 and Theorem A (iv); no single theorem has the sentence |
| Section 1.1 | Polynomial maps with rational coefficients are basic. | yes | `NamelessShapes.Remarks.polynomial_isBasicMap` |
| Section 1.1, the example of the circle | The quotient of the circle by (x,z) ↦ (x,-z) is a closed interval, and a 4-polytope with exactly two automorphisms has this action. | by a numbered statement | Example 7.1 |
| Section 1.1, the example of the circle | The matrix diag(-1,-1,1,1) is a half-turn: it fixes the points of a plane, but not those of a hyperplane. | in part | that it is no reflection is the step `signRep_not_reflection` in `ExampleInterval.lean`; the plane is in no statement |
| Section 1.1, the example of the circle | A reflection in a hyperplane cannot take the place of the half-turn: it would fix two points of the circle, but not all, and the circle is compact. | no | it is a case of Corollary 8.3, which has a proof |
| After Theorem 8.9 in Section 1.1 | The types of these polytopes are among the eleven in Shephard's list of projectively unique 4-polytopes. | no | a comparison by hand with a printed table |
| After Theorem 8.9 in Section 1.1 | There are infinitely many types of projectively unique 4-polytopes, so the bound needs the reflection. | yes | `NamelessShapes.Remarks.infinitely_many` |
| After Theorem 8.9 in Section 1.1 | For each d ≥ 5 and each N there is a projectively unique d-polytope with more than N vertices that a reflection maps to itself. | by a numbered statement | Corollary 8.12 (b) |
| Section 1.2, after Theorem A | Each non-empty compact polyhedron is a shape space without names. | by a numbered statement | Theorem A (ii) |
| Section 1.2, after Theorem A | If dim K ≤ 3, the polytope in (ii) can be taken of dimension 4. | yes | `NamelessShapes.Remarks.dimension_four_complex`, `NamelessShapes.Remarks.dimension_four` |
| Section 1.2, after Theorem A | Every non-empty finite graph is the shape space without names of a 4-polytope. | yes | `NamelessShapes.Remarks.finite_graph` |
| Section 1.2, after Theorem A | The same holds for every closed surface. | yes | `NamelessShapes.Remarks.closed_surface` (with the theorem of Radó (1925) as a hypothesis) |
| Section 1.2, after Theorem A | A closed ball of any dimension occurs already for d = 4. | by a numbered statement | Example 6.4 |
| Section 1.2, after Theorem A | The rational coefficients in (i) exclude no space from (iv). | by a numbered statement | Theorem A (iv) |
| Section 1.2, after Theorem B | The link of a point in a real algebraic set has an even Euler characteristic (Sullivan). | cited |  |
| Section 1.2, after Theorem B | Part (iii) is a case of Theorem A (ii). | by a numbered statement | Theorem B (iii); `NamelessShapes.Figure.graph_star` has the star with three legs as \|K\| - \|L\| |
| Caption of Figure 1 | The whole caption: the star with six legs, the automorphism -1, the star with three legs. | yes | `NamelessShapes.Figure.figure_one`, `NamelessShapes.Figure.figure_one_of_proof`, `NamelessShapes.Figure.open_circles` |
| Section 1.2, after Figure 1 | The orbits of the points whose stabilizers have odd order form a space homeomorphic to a basic set; their images in the space without names form a space that is empty or a shape space with names. | by a numbered statement | Theorem 6.6 and Corollary 6.7 (i) |
| Section 1.2, after Figure 1 | The short reason: if the invariant polynomials are real at a point z that is not real, the conjugate of z is gz for some g; g has even order; the sum of the squares of the coordinates of z - gz is negative. | no | it is a sketch of the proof of Theorem 6.6, which has a proof |
| Section 1.3, after Theorem C | In the two cases SO(d) and O(d-1) the group can be taken without reflections; the case d > \|G\| belongs to the second one. | by a numbered statement | Theorem C |
| Section 1.3, after Theorem C | There is no number d such that every finite group occurs in dimension d. | no | the paper deduces it from a bound of [CLS21, Theorem 3.3] |
| Section 1.3, after Theorem C | The space S need not be connected, an element of G can exchange its components, and the stabilizers can change from point to point. | no | a remark on the generality; no example is stated |
| Section 1.3, after Theorem C | With the trivial action on a point we get a polytope whose realizations are all projectively equivalent and whose group is G. | yes | `NamelessShapes.Remarks.trivial_action_on_a_point` |
| Section 1.3 | Results on automorphism groups of convex polytopes: Schulte and Williams; Doignon; Schulte, Soberón and Williams; Chirvasitu, Ladisch and Soberón; Bokowski and Guedes de Oliveira. | cited |  |
| Section 1.3, after Theorem D | Property (iv) is false for a simplex. | in part | `AuditExtra.Sanity.not_vertexFixing_seg` has it for the segment, that is for d = 1 |
| Section 1.3, after Corollary 1.2 | The projective symmetries of W(y) are the elements of G that fix y, and they are isometries. | by a numbered statement | Corollary 1.2 and Theorem D (ii) |
| Section 1.3, after Corollary 1.3 | For k = 1 this gives projectively unique polytopes; there are infinitely many with exactly the 12 rotations of a regular tetrahedron. | yes | `NamelessShapes.Remarks.unique_of_card_one`, `NamelessShapes.Remarks.tetrahedral_infinitely_many`, `NamelessShapes.Remarks.tetRot_card` |
| Section 1.3, after Corollary 1.3 | For groups without reflections the polytopes can be chosen projectively unique, with as many vertices as we want. | yes | `NamelessShapes.Remarks.infinitely_many` |
| Section 1.3, after Corollary 1.3 | The number of vertices can be made large without projective uniqueness [SSW21]; infinitely many polytopes with exactly two realizations [Adi24]. | cited |  |
| Section 1.3, after Corollary 1.3 | If a d-polytope, d ≥ 3, has a finite and odd number of classes with names, its automorphism group does not contain (Z/2)^d; the least dimension for (Z/2)^r, r ≥ 3, is r + 1. | by a numbered statement | Corollaries 8.7 and 8.8 |
| Section 1.3, last text | Projectively unique polytopes with a given field K and a given finite group of matrices over K; for d ≥ \|G\| - 1 no condition on G; the least field of each class. | by a numbered statement | Theorem 4.3, Corollaries 4.4 and 4.5 |
| Section 1.4 | A polytope with a mirror can be stretched on one side, and the path leaves every compact set unless one of the two conditions holds. | yes | `NamelessShapes.Remarks.stretching_path` |
| Section 1.4 | A reflection of the space S need not come from a reflection of R^d. | by a numbered statement | Example 7.1 |
| Section 1.4, after Theorem E | The two alternatives are polar to each other. | yes | `NamelessShapes.Remarks.alternatives_polar`, `NamelessShapes.Remarks.polar_exists`, `NamelessShapes.Remarks.polar_polytope` |
| Section 1.4, after Theorem E | The cross-polytope has the property (ii) for the reflections in the coordinate hyperplanes, and the cube has the property (i). | yes | `NamelessShapes.Remarks.cross_polytope`, `NamelessShapes.Remarks.cube` |
| Section 1.4, after Theorem E | For d ≥ 3 the shape spaces of the cross-polytope and of the cube are not compact. | by a numbered statement | Corollary 8.4 |
| Section 1.4, after Theorem E | All other facets are preserved, or all other vertices are fixed; s fixes every class in each compact component; for compact S and faithful actions (1.1) is necessary. | by a numbered statement | Theorem 8.1, Corollaries 8.2 and 8.3 |
| Section 1.4, after Theorem E | For d = 4 the word faithful can be dropped if P has more than nine vertices; for d ≥ 5 it cannot be left out. | by a numbered statement | Corollary 8.10 and Theorem 8.11 |
| Section 1.4, after Theorem E | Without compactness s reverses a closed line through each class that it fixes; the lines are pairwise disjoint and form a closed subset homeomorphic to M(P)^s × R. | by a numbered statement | Theorems 8.13 and 8.19 |
| Section 1.4, after Theorem E | Condition (1.1) cannot be dropped in any dimension d ≥ 4. | yes | `NamelessShapes.condition_needed` |
| Caption of Figure 2 | The reflection exchanges two facets of the cube, and two vertices of the cross-polytope, for d = 3; all others are preserved. | in part | `NamelessShapes.Remarks.cube` and `NamelessShapes.Remarks.cross_polytope` have the exchange for each d; the shape of the section with the mirror is in no statement |
| Section 1.5 | Universality theorems up to stable equivalence or homotopy equivalence, the dimensions of realization spaces, projectively unique polytopes, orbit spaces and weak inequalities, conditions on the topology of real algebraic sets. | cited |  |
| Section 1.5 | Every non-empty compact basic set is the shape space of a d-polytope, for each d ≥ 4. | yes | `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets` |
| Section 1.5 | Every shape space with names is homeomorphic to a relatively open semialgebraic subset of a real algebraic set. | yes | `NamelessShapes.PrintedSentences.spaces_with_names` (a basic set is such a subset by its definition) |
| Section 1.5 | An automorphism comes from a projective symmetry exactly for the classes that it fixes; these can be all classes, some of them, or none; Theorem C prescribes which. | yes | `NamelessShapes.Remarks.comes_from_symmetry_iff`, `NamelessShapes.Remarks.all_some_none`, `NamelessShapes.Remarks.prescribed` |
| Section 1.6 | Results of two related papers. | cited |  |
| Section 1.6 | For each d ≥ 5 every regular map between two non-empty basic sets is the map from the shapes of a d-polytope to those of a facet, both without automorphisms other than 1. | by a numbered statement | Corollary 5.2 |
| Section 1.7 | The group {1,-1}^k embeds in O(k+1) without reflections. | yes | `NamelessShapes.Remarks.signs_embed`, `NamelessShapes.Remarks.signs_embed_explicit` |
| Section 1.7 | The equations of \|K\| and dim K weak inequalities for elementary symmetric functions can take the place of the conditions x_i ≥ 0. | yes | `Short4.A.complex_system` |
| Section 1.7 | If all elementary symmetric functions are non-negative, the polynomial ∏(t + x_i) has no positive zero, so no x_i is negative. | in part | the conclusion is a part of `Short4.A.complex_system`; the reason is a step of its proof |
| Section 1.7 | The description of the proof of Theorem D: odd slopes, the names of the vertices at a mirror edge. | by a numbered statement | Lemmas 3.5 and 3.6; the text describes their proofs |
| Tables 1 and 2 | Short forms of results of the later sections. | by a numbered statement | the statement that each row names |
| Section 2.1 | Aut(P) acts on Real(P), and this induces an action on M(P) by homeomorphisms. | yes | `NamelessShapes.Remarks.aut_acts_by_homeomorphisms` |
| Section 2.1 | The form of a facet is unique up to a positive factor. | yes | `NamelessShapes.Remarks.facet_form_unique` |
| Section 2.2 | Regular maps are basic. So is the square root on {y > 0}. | yes | `NamelessShapes.Remarks.regular_isBasicMap`, `NamelessShapes.Remarks.sqrt_isBasicMap` |
| Section 2.2 | The function √y + √(1+y) is basic, with the auxiliary map (√y, √(1+y)). | no | an example |
| Section 2.2 | The projection from the basic set of the points (y, e(y), f(y)) to S is a homeomorphism. | yes | `NamelessShapes.DefinitionTies.graph_homeo` (for one auxiliary map e, not for each one) |
| Section 2.2 | Each action of a finite group on a basic set by basic maps is, up to an equivariant homeomorphism, the restriction of a linear action. | by a numbered statement | Lemma 2.2 |
| After Lemma 2.2 | A regular function on S becomes a regular function on the model, and polynomials over Q(κ₁) become rational ones. | yes | `NamelessShapes.Remarks.model_with_functions` |
| After Lemma 2.2 | A regular family over the model becomes a continuous family over S that need not be regular. | no | no example is stated |
| After Lemma 2.2, equation (2.1) | If G acts by regular maps and κ₁ is a regular function on S, the map ι can be chosen regular in both directions. | no | the proof of Theorem 4.3 uses another model, `state_exR` in `Fields/States.lean`, in which G need not permute the coordinates |
| Section 2.4 | The host theorem of [MF], and that good stars are dense. | cited | `Library/` has a proof, because the proofs here use it |
| Section 2.4 | Such a star is also good in the first sense; the host theorem holds in this sense; stars near a good star are good, and so are the images. | yes | `NamelessShapes.StrongGoodStars.good_stars_strong`, `NamelessShapes.StrongGoodStars.step_4_a_strong` |
| Section 2.4 | The arguments of [MF, Steps 4.a and 4.e] apply with the stronger notion of a good star. | yes | `NamelessShapes.LargeLayoutHosts.good_vectors_large`, `NamelessShapes.LargeLayoutHosts.good_lists_large` |
| Caption of Figure 4 | The property (H2) cannot hold for d = 2. | no | a remark on the picture |
| Section 3.1 and caption of Figure 5 | A cut along a mirror edge must have an odd slope; the heights of the cuts in the picture. | by a numbered statement | Lemmas 3.3 and 3.5; the picture is schematic |
| Section 3.2 | The reduction to regular coordinates, and the two extra orbits of marked faces. | by a numbered statement | Theorem D; they are steps of its proof (`BasicMarks.lean`, `ProjectiveStabilizer.lean`) |
| Section 3.2 | \|gy\| = \|y\|; the point y is determined by b(y), and b_{n+1}(gy) = b_{n+1}(y). | yes | `NamelessShapes.Remarks.bounded_coordinates` |
| Section 3.2 | We may assume that all marked faces have dimension d - 1, by repeated pyramids. | yes | `NamelessShapes.Remarks.facets_suffice`, `NamelessShapes.Remarks.pyramids_again` |
| Section 3.3 | At most one element g ≠ 1 preserves an edge, and it exchanges its ends. | yes | `PL.N2.mirror`, `PL.N2.turn_eq` |
| Caption of Figure 6 | The flags of the octahedron, its two kinds of edges, and the polytope X for ε₀ = 8/5 and ε₁ = 3/10. | no | an example of Lemma 3.1, drawn one dimension lower; the lemma has a proof |
| Section 3.4 | H_F is a form of the facet, regular in y, and H_{gF}[gy](gx) = H_F[y](x). | yes | `PL.N2.HF_form`, `PL.N2.HF_smul`, `PL.N2.Gl.HF_reg` |
| Section 3.4 | The values of τ_l at the ends, and ε(gy) = ε(y). | yes | `NamelessShapes.SlopesAndTable.ends_and_epsilon` |
| Section 3.4 | On a mirror edge all slopes are odd; for each y some o_i(y) is not 0; the slopes are regular with values in [-1,1]. | yes | `PL.N2.slo_odd`, `PL.N2.oo_ne`, `NamelessShapes.SlopesAndTable.slopes_regular` |
| Section 3.4 | A free edge determines y, and a mirror edge determines y up to the exchange of y and sy. | by a numbered statement | Lemma 3.5 |
| Section 3.4 | The corner vectors exist, persist under small changes, and satisfy (3.5) after a small change. | yes | `NamelessShapes.CutVectors.cut_vectors`, `NamelessShapes.CutVectors.corner_vectors_persist` |
| Section 3.4 | By (3.5) three cuts with these slopes and all but one of the forms H ⊃ l are independent where the three slopes are different. | no | the text states it for the end of the proof of Lemma 3.5; the lemma has a proof |
| Section 3.4 | The condition E ≥ 0 cuts the edge off. | yes | `NamelessShapes.Remarks.cut_on_a_chosen_edge`, `NamelessShapes.Remarks.cut_on_the_edge` |
| After Lemma 3.3 | gK_y = K_{gy} and gU_v[y] = U_{gv}[gy]. | yes | `NamelessShapes.Remarks.sets_carried_around` |
| Caption of Figure 8 | The polytope Q_v for d = 4 with four edges, five cuts at each edge and the listed vectors. | no | a numerical example of Lemma 3.4 (a), which has a proof |
| Captions of Figures 7 and 9 | Schematic pictures of the proofs of Lemmas 3.2 and 3.6. | by a numbered statement | Lemmas 3.2 and 3.6 |
| Section 3.6 | P_y is a polytope, with one table of vertices and facets; gP_y = P_{gy}; its vertices are regular in y. | yes | `NamelessShapes.PolytopeIsUnion.polytopes_exist`, `NamelessShapes.PolytopeIsUnion.polytope_is_union`, `NamelessShapes.SlopesAndTable.one_table` |
| Section 3.6 | s(g) is an automorphism, and s is injective. | yes | `PL.N2.sg_comb`, `PL.N2.Ex.sg_inj` |
| Section 3.6, clause (iv) | A linear map that has all vertex vectors as eigenvectors is a multiple of the identity. | by a numbered statement | Theorem D (iv) |
| Section 4.1 | The definition of a large layout and the remarks on it. | cited | [MF, Appendix A]; `Library/` has the hosts with a large layout |
| Captions of Figures 10 and 11 | The table of cells of a large host; no reversal of the columns; two cells for r = 2. | by a numbered statement | Steps 4.a to 4.d; the pictures are schematic |
| Section 4.2 | There are large hosts at one orbit, for the same cuts. | yes | `NamelessShapes.SameCuts.one_choice`, `NamelessShapes.LargeLayoutHosts.large_hosts_with_layout` |
| Section 4.2, equation (4.1) | The facets of P at the sides and cube vertices of a large host, and the converse. | yes | `NamelessShapes.Remarks.steps_for_the_polytope` |
| Section 4.2, last line | α = s(g), and the proof of Theorem D is complete. | yes | `NamelessShapes.Remarks.steps_for_the_polytope`, `PL.N2.Ex.exact_ex` |
| Section 4.2, after the proof of Corollary 1.2 | The corollary includes the affine maps. | yes | `NamelessShapes.Solution.corollary_1_2` |
| Section 4.2, after the proof of Corollary 1.2 | An affine map that fixes each vertex is the identity. | no | one line from the definition of a d-polytope |
| After Corollary 4.2 | Properties (i) and (ii) of Theorem D alone do not give this description: all realizations of a simplex are affinely equivalent. | no | an example |
| After Theorem 4.3 | The class of y has a least field, and this field is K(y). | by a numbered statement | Theorem 4.3 |
| After Theorem 4.3 | In (c) the group must act by regular maps: gy is a regular function of y if Θ is regular in both directions. | no | a remark on the hypothesis |
| Section 4.3 | For G in O(d) the two meanings of the word reflection agree. | no | a remark on two definitions |
| After Corollary 4.5 | There are projectively unique 4-polytopes with rational vertices and with exactly five automorphisms; the group is generated by the companion matrix of x⁴+x³+x²+x+1, which is not orthogonal. | no | the first part is a case of Corollary 4.5, which has a proof |
| After Corollary 5.1 | If the vertices in U_H are coloured, the space is S/H; one coloured vertex gives back the space with names. | by a numbered statement | Corollary 5.1 |
| Caption of Figure 12 | The five spaces for the circle and the group {1,-1}²: two quotients are intervals and one is a circle. | no | an example of Corollary 5.1, which has a proof |
| Before Corollary 5.2 | The class of the marked facet depends only on w and e. | no | a remark on a definition |
| Section 6.1 | The description of M(P) by slack matrices: a basic set S, a regular map θ and regular realizations W(y). | cited | [Dob14, GMTW19] and [MF, Section 3]; the homeomorphism is in `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets` |
| After Corollary 6.3 | The loci of symmetric shapes can be prescribed, one locus or k loci; the three examples over the circle. | yes | `NamelessShapes.Reflections.prescribed_zero_set`, `NamelessShapes.Reflections.prescribed_zero_sets`, `NamelessShapes.Reflections.circle_examples` |
| Caption of Figure 13 | The triangle without one closed side: the open double cone, and the orders of the stabilizers. | no | an example of Corollary 6.3, which has a proof |
| Caption of Figure 14 | Four actions of a group of order two with the same quotient, a circle. | in part | `NamelessShapes.Reflections.circle_examples` has three of them and `antipodal_circle` in `CircleExample.lean` the fourth; the polynomial and the points of the drawing are in no statement |
| Section 6.4 | The quotient of a real algebraic variety by a group of odd order is again a real algebraic variety. | cited |  |
| After Corollary 6.7 | The centre of a star with an odd number of legs is the class of a realization with a projective symmetry of order two. | yes | `NamelessShapes.PrintedSentences.odd_star_symmetry` |
| After Corollary 6.7 | An end point of [0,1] is such a centre; in Figure 1 only the centre has such a symmetry. | yes | `NamelessShapes.PrintedSentences.end_point_is_centre`, `NamelessShapes.PrintedSentences.only_the_centre` |
| After Corollary 6.7 | Free actions and actions of groups of odd order give no new space. | yes | `NamelessShapes.PrintedSentences.odd_actions`, `NamelessShapes.PrintedSentences.odd_shapes` |
| After Corollary 6.7 | The space is then in general the space with names of another polytope. | no | no theorem says that the two polytopes are different |
| Section 7 | T₁ = [0,1), T₂ is an open interval, and T₃ is an open letter Y. | yes | `NamelessShapes.Remarks.stars`, `NamelessShapes.Remarks.star_two` |
| Caption of Figure 15 | A circle becomes an interval; the automorphism fixes two classes, the end points. | by a numbered statement | Example 7.1 |
| Caption of Figure 16 | One-sided stretching of a pentagon. | yes | `NamelessShapes.Remarks.pentagon` |
| Captions of Figures 17 and 18 | The two cycle ratios on the pentagon: 9λ/((1+4λ)(4+λ)) tends to 0, and λ is not bounded. | no | an example for the proof of Theorem E, which has another Lean proof |
| After Theorem 8.1 | Let s be any automorphism for which there is a facet A as in (i) or a vertex a as in (ii). Then s fixes each class in each compact component. | yes | `NamelessShapes.Reflections.facet_exchange`, `NamelessShapes.Reflections.vertex_exchange` |
| After Corollary 8.3 | If S is compact, each reflection in G acts trivially or has no fixed point. | by a numbered statement | Corollary 8.2 |
| Caption of Figure 19 | The parallelograms in the cube and in the cross-polytope show that no facet A as in (i) and no vertex as in (ii) exists. | by a numbered statement | Corollary 8.4; the caption repeats a step of its proof |
| Section 8.1, last text | Theorem D is false without (1.1), for every d ≥ 4. | yes | `NamelessShapes.condition_needed` |
| Section 8.1, last text | For d ≥ 5 there are actions for which the condition is not necessary. | by a numbered statement | Corollary 8.12 (a) |
| First paragraphs of Sections 8.2 to 8.6 | A group (Z/2)^m that fixes a class acts by changes of signs; a reflection that fixes one point of a compact S fixes all; the line of shapes; the condition for a preserved polygon; one line through each fixed class. | by a numbered statement | Lemma 8.5, Corollaries 8.2, 8.10, 8.12 and 8.15, Theorems 8.13, 8.16 and 8.19 |
| After Theorem 8.6 | The square is projectively unique, and its automorphism group contains (Z/2)²; so d ≥ 3 is needed. | no | an example |
| After Corollary 8.7 | For the group of all changes of signs each positive even number of classes occurs and no odd number does. | by a numbered statement | Corollaries 1.3 and 8.7 |
| After Theorem 8.9 | The types are among the eleven in Shephard's list. | no | a comparison by hand with a printed table; the same sentence as in Section 1.1 |
| After Corollary 8.12 | The word faithfully cannot be left out for d ≥ 5; for d = 4 it can if P must have more than nine vertices. | by a numbered statement | Theorem 8.11, Corollaries 8.10 and 8.12 |
| After Corollary 8.12 | The wedge is polar to the splitting of a vertex. | cited |  |
| After the proof of Theorem 8.11 | The wedge over a facet of a cube is the product of a square and a triangle; the shape space of a simple d-polytope with k facets that is not a simplex has dimension kd - d(d+2); 3 for the cube and 4 for the wedge. | no | an example that is not used |
| Section 8.5 | α is an injective homomorphism into O(4), and α(g) is a reflection exactly in the two listed cases. | yes | `NamelessShapes.KeptExact.mir_of_refl`, `NamelessShapes.KeptExact.refl_of_mir`, `NamelessShapes.KeptExact.alpha_apply` (the homomorphism is the map of Lemma 8.18) |
| After the proof of Theorem 8.16 | χ(g) = -1 if and only if s(g) exchanges the two facets that contain the polygon. | no | Theorem 8.16 has a proof; this sentence is about the construction in it |
| After the proof of Theorem 8.16 | The example of a group of order two and a finite set S: if g fixes no point there are such polytopes with more than N vertices; if g fixes a point, P has at most nine vertices. | no | a case of Theorem 8.16 with the sentence before it |
| After Theorem 8.19 | For the map F of the proof the line t ↦ F([w],t) is the line of the proof of Theorem 8.13, up to the sign of t. | no | Theorem 8.19 states only that there is a map F with the printed properties |
| After Question 9.1 | The question has the answer yes if dim K ≤ 3; closed balls of all dimensions occur for d = 4. | yes | `NamelessShapes.Remarks.dimension_four_complex` (the balls are Example 6.4) |
| After Questions 9.1 and 9.8 | If (Z/2)^r acts faithfully on the face lattice of a d-polytope, then r ≤ d. | cited |  |
| After Question 9.2 | q(X) ≤ dim K, and q([0,1]) = 1. | yes | `NamelessShapes.PrintedSentences.rank_le_dimension`, `NamelessShapes.PrintedSentences.interval_rank` |
| After Question 9.2 | If q(X) ≤ 3 for all X, then Question 9.1 has a positive answer. | no | an implication between two open questions |
| After Question 9.2 | A subgroup of O(4) that is isomorphic to (Z/2)⁴ consists of all changes of signs in some orthonormal basis, and it contains reflections. | no | linear algebra |
| After Question 9.2 | q(X) is at most the least number of weak inequalities in a description of X as in Theorem A (i). | yes | `NamelessShapes.PrintedSentences.weak_is_quotient` |
| After Question 9.2 | The bound of Bröcker for linear actions. | cited |  |
| After Question 9.3 | The spaces with names are the spaces that are homeomorphic to basic sets. | yes | `NamelessShapes.PrintedSentences.spaces_with_names` |
| After Question 9.4 | With names the space modulo affine maps is S × R^d, and without names it is (S × R^d)/G. | by a numbered statement | Corollary 4.2 |
| After Question 9.5 | The necessary conditions for a reflection with a fixed point, and the cases that remain. | by a numbered statement | Theorems 8.1 and 8.19, Corollaries 8.2, 8.10, 8.12 and 8.14 |
| After Question 9.6 | The group that fixes y and preserves a marked face fixes the vector between two centres; -1 is not in it; for a facet it acts faithfully on the vertices. | yes | `NamelessShapes.Reflections.kept_face_centres`, `NamelessShapes.Reflections.kept_facet_faithful` |
| After Question 9.8 | Each d ≥ 4 for which G is isomorphic to a subgroup of O(d) without reflections is an upper bound; for a point and (Z/2)^r, r ≥ 3, the least dimension is r + 1. | by a numbered statement | Theorem C and Corollary 8.8 |
| After Question 9.9 | The sufficient conditions on G and K. | by a numbered statement | Corollaries 4.4 and 4.5 |
| After Question 9.11 | Results on other realization spaces. | cited |  |
| After Question 9.12 | With names the space consists of two disjoint copies of M(P), and each class is divided into two. | yes | `NamelessShapes.PrintedSentences.oriented_shapes` |
| After Question 9.12 | The determinant of the vectors of the vertices a_0, …, a_d of a flag is never 0. | no | the proof of the conclusion uses a continuous section in its place |
| After Question 9.13 | The example of the pentagon with r = √2: the orbit polynomial is rational, and no realization in the class has rational coordinates. | no | an example |
| After Question 9.14 | The points that some basic maps fix form a set homeomorphic to a basic set; the star with four legs and a group of order three. | yes | `NamelessShapes.PrintedSentences.fixed_points_basic`, `NamelessShapes.PrintedSentences.basic_maps_fixed_points`, `NamelessShapes.PrintedSentences.star_four_legs` (a finite family of maps) |
| Related work | Infinitely many projectively unique d-polytopes for each d ≥ 4, from Corollary 1.3 for k = 1 and the trivial group. | yes | `NamelessShapes.Remarks.infinitely_many` |
| Related work | The results of the preprint of A. S. Ziegler and of the author's paper on projectively unique polytopes. | cited |  |
