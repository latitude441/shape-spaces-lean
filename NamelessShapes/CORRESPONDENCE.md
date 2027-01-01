# Correspondence between the paper and the Lean statements

Paper: *Projective realization spaces of unlabeled polytopes and equivariant universality* by W. J. Cahill, DOI of all versions [10.5281/zenodo.25703661](https://doi.org/10.5281/zenodo.25703661). The printed text in this file is quoted from a longer edition of the paper, dated December 2026, which is not public; the releases `shape-spaces-v2`, `shape-spaces-v2.1` and `shape-spaces-v2.2` were made for it. Nine numbered statements of that edition are not in the paper, neither in version 1 nor in version 2: Theorem 4.3, Corollaries 4.4 to 4.6, Corollary 5.2, Theorem 8.16, Lemmas 8.17 and 8.18 and Theorem 8.19. Each of them has a note at its printed text. [MF] is the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets* by the same author, and [PU] is the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* by the same author. The longer edition prints numbers in place of the marks in brackets: [PU] is [14], [MF] is [15], [CLS21] is [16], [Rad25] is [31].

For each numbered statement and each lettered step: the printed text, the Lean statement, and every difference between them. The full files are `Statements.lean`
(one theorem for each printed statement; Lemmas 3.6 and 3.7 are one theorem) and `Challenge.lean` (the main theorems, stated from Mathlib definitions only; `Solution.lean` proves them).
`SpecificationAudit.md` compares each definition of `Challenge.lean` with the paper. `CLAIMS.tsv` is the same list as a table.
"Proved" means that the theorem compiles without `sorry` and uses the axioms `propext`, `Classical.choice` and `Quot.sound` only; see `AXIOMS.txt`.

Hypotheses: none for the numbered statements. One claim in the text, that every closed surface is a shape space without names (after Theorem A), uses the theorem of Radó (1925) that closed surfaces can be triangulated, as the named hypothesis `rado`. The paper cites the triangulation theorem of Łojasiewicz as Theorem 6.1. The printed theorem has a proof here, so Theorem A (iv) needs no hypothesis. This proof is borrowed in part: the triangulation of a compact semialgebraic set is a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers), and the step from closed sets to the printed form is in `NamelessShapes/Triangulation.lean`.

Every numbered theorem, corollary, lemma, step and example of the paper has a Lean proof. The questions of Section 9 are not claims, so they have no entry; the claims in the text after some of them have one. `CLAIMS.tsv` gives the full Lean name of each theorem, and each entry below names its file: many theorems are not in `Statements.lean`. Four files have theorems of the first version of this list: `Triangulation.lean` (Theorem 6.1), `TheoremAWithoutHypothesis.lean` (Theorem A with part (iv)
proved from it), `ExampleNotLocallyCompact.lean` (Example 6.2) and `ExampleInterval.lean` (Example 7.1). A second reading compared the statements of these four entries with the printed text: the Lean statements and their
definitions were read alone, without the printed text and the proofs, and then compared with the print. Each of the four says the same as the printed statement.
`RemarkTetrahedral.lean` has the text after Corollary 1.3; it was read and compared in the same way. The last part of this file has the claims in the text that have no number: each has an entry with its place.
They are in `DimensionFour.lean`, `FigureOne.lean`, `BasicMaps.lean`, `SmallClaims.lean`, `StretchingPath.lean` (with the step `OneSidedStretching.lean`), `SignsWithoutReflections.lean`, `PyramidsOverMarkedFaces.lean`, `CutsOnTheEdge.lean`, `StepsForTheHosts.lean`,
`CrossPolytopeOrCube.lean`, `LargeLayoutHosts.lean`, `StrongGoodStars.lean`, `CarrierStars.lean`, `SameCuts.lean`, `SlopesAndTable.lean` and `Library/NamelessSpaces/`, and they were read and compared in the same way. The first comment of each file has the verdicts of the reader. SAME: the Lean statement says what the print says. STRONGER: it says more and implies the print. WEAKER: it says less, and the note says what is missing. FAITHFUL, in the comments of some Lean files: the Lean statement says the same as the statement in words in the same comment. "Reader" in some entries is this reading; the words SAME, STRONGER and WEAKER are the result of the comparison with the print. No entry has the status "proved in part". Two entries near the end have results that the paper does not print in this form (Section 8). The claim on the stars near a good star also has a theorem in `Library/LargeLayout/`; it is a result of [MF].

The printed text in this file is that of the longer edition. The comments of some Lean files quote the same places in an earlier wording, for example Section 2.4 in `StrongGoodStars.lean` and `LargeLayoutHosts.lean` and Section 3.4 in `CornerVectorsNear.lean` and `SameCuts.lean`. Where the two differ, this file has the printed words.

Twenty-two more files have the full form of Theorems C and D, the statements 4.2, 5.1, 6.3 to 6.7 and 8.1 to 8.8, and the texts that belong to them: `BasicMarks.lean` and `ProjectiveStabilizer.lean` (Theorem D), `TheoremCGroups.lean` and `ReflectionFreeGroups.lean` (Theorem C, Corollaries 5.1 and 8.3, Example 6.4),
`ProjectiveSymmetriesIff.lean` (Corollary 1.2), `AffineClasses.lean` and `AffineClassesAll.lean` (Corollary 4.2), `DistinguishedVertices.lean` (Corollary 5.1), `SymmetryLoci.lean` and `SymmetryLociAll.lean` (Corollary 6.3 and the text after it), `SphereCovering.lean` (Example 6.5),
`OddInvariants.lean` and `OddStabilizers.lean` (Theorem 6.6, Corollary 6.7), `SlackSlide.lean` and `ReflectionsCompact.lean` (Theorem 8.1, Corollary 8.2), `SignedPermutations.lean` (Corollary 8.4), `DiagonalModel.lean` and `DiagonalLemma.lean` (Lemma 8.5), `RankBound.lean` (Theorem 8.6, Corollaries 8.7 and 8.8),
`KeptFace.lean` and `KeptFaceCentres.lean` (after Question 9.6), and `CutVectors.lean` (Section 3.4). Their statements were read and compared in the same way; "covered" in these entries says that the theorems together give the printed statement.

Two more files have the last two claims of the text: `FiniteGraphs.lean` (after Theorem A: finite graphs with loops and multiple edges) and `CornerVectorsNear.lean` (Section 3.4: the properties of the corner vectors persist under small changes). Their statements were read and compared in the same way.

Three more files have printed forms. `PrintedStatements.lean` states Theorem C, Theorem D and Corollary 1.2 as the paper prints them, with Mathlib and the definitions of `Challenge.lean` only, and `PrintedSolution.lean` proves them; the statements with these numbers in `Challenge.lean` say less than the print.
`ClosedIntervalSameWay.lean` has the closed interval of Example 7.1 at each point of the circle. Their statements were read and compared in the same way.

Eight more files have further claims of the text, read and compared in the same way: `CircleExample.lean` (Example 7.1, second paragraph, and Figure 15), `ClosedSurfaces.lean` (after Theorem A), `InfinitelyManyForEachGroup.lean` (after Corollary 1.3), `PolarAlternatives.lean` and
`CubeAndCrossPolytope.lean` (after Theorem E), `AutomorphismsFromSymmetries.lean` (Section 1.5), `PolytopeIsUnion.lean` (equation (3.7)) and `PentagonStretching.lean` (Figure 16).

Five more files have the end of Section 8: `MirrorDimensionFour.lean` (Theorem 8.9, Corollary 8.10), `MirrorFixesShapes.lean` with its first part `MirrorWedge.lean` (Theorem 8.11, Corollary 8.12), `ReversedLine.lean` (Theorem 8.13, Corollary 8.14) and `KeptPolygon.lean` (Corollary 8.15).
For these a separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text beside it.

Nine more files have results that are only in the longer edition: `RegularMapsWithoutNames.lean` (Corollary 5.2), `KeptTools.lean`, `KeptHub.lean`, `KeptTable.lean`, `KeptCarrier.lean`, `KeptNormal.lean` and `KeptExact.lean` (Theorem 8.16 with its steps), `KeptLemmas.lean` (Lemmas 8.17 and 8.18) and `ReversedLinesFixedShapes.lean` (Theorem 8.19).
The two statements for Theorem 8.16 were read and compared in the same way. The statements for 5.2, 8.17, 8.18 and 8.19 were read alone, without comments, proofs and the printed text, and then compared with the print: 5.2 and 8.19 are SAME, 8.17 and 8.18 are STRONGER.

Nine files in the folder `Fields/` have Theorem 4.3 and Corollaries 4.4 to 4.6, which are only in the longer edition too: `TheoremF.lean` and `FieldsWithGroup.lean` (Theorem 4.3), `OnePoint.lean` (Corollary 4.4), `EveryGroup.lean` (Corollaries 4.5 and 4.6), and the steps `Core.lean`, `States.lean`, `InvariantPolytope.lean`, `HyperplaneElements.lean` and `RationalMatrices.lean`.
The statements in this folder were read alone, without comments, proofs and the printed text, and then compared with the intended statements: `theorem_F`, `corollary_F1` and `corollary_F2` are SAME, `corollary_F3` is STRONGER than its first sentence. A later comparison with the printed text found all four the same. The last part of `PrintedStatements.lean` states the four results once more, with Mathlib and the definitions of `Challenge.lean` only.

`DefinitionTies.lean` has five checks of definitions of `Challenge.lean`: three for the classes without names and the action (Section 2.1) and two for the map $e$ in the definition of a basic map (Section 2.2).

Five files that the release `shape-spaces-v2.1` adds have claims of the text without a number: `ShapeSpacesAndBasicSets.lean` (the abstract and Section 1.1; after Corollary 6.7), `OnlyTheCentre.lean` (after Corollary 6.7), `SignQuotients.lean` (after Questions 9.2 and 9.14), `OrientedShapes.lean` (after Question 9.12) and `StarFourLegs.lean` (after Question 9.14).
Their statements and those of `DefinitionTies.lean` were read alone, with the printed sentences and without proofs. The folder `Readings/` has what the readers saw and what they wrote. FAITHFUL ON A SMALLER SCOPE in these entries means: the Lean statement is a correct form of a part of the printed text, and the note says which part is missing.

The folder `AuditExtra/`, beside this one, came with the release `shape-spaces-v2.2`. `AuditExtra/Challenge.lean` states Theorem 8.9 as one proposition from the definitions of `Challenge.lean`, and gives the other main statements a name in one file. `AuditExtra/Solution.lean` proves them. `Sanity.lean` and `Witness.lean` there test the definitions: they are not claims of the paper, and no entry below names them.
Two AI readers from different makers compared the ten main statements in these forms with the print, without the proofs, the names and the comments; `Readings/main-statements/` has what they saw and wrote. `TEXT-WITHOUT-NUMBERS.md`, in the folder above, lists every mathematical sentence without a number, also those that are not formalized.

Proofs: each theorem of `Statements.lean` has a proof in `Library/`. For 3 statements the folder `ShortProofs/` has a second proof of the same statement, written along the proof
that the paper prints. The last note of each such entry below names it and says where it differs from the print, and `CLAIMS.tsv` lists it in the column `second_proof`. Where the
text uses another statement of the paper, a file of `ShortProofs/` can use the proof of that statement in `Library/`.

Conventions of the Lean files:

- A `d`-polytope is the family `v : V → Fin d → ℝ` of its vertices: the points are in convex position and span `ℝ^d` (`IsPolytope`). The elements of the finite set `V` are the names of the vertices.
- A face is a set of names: the zeros of an affine function that is `≥ 0` at all vertices (`IsFace`). An automorphism is a bijection of the names that carries faces to faces in both directions.
- A projective map is a linear bijection of `ℝ × ℝ^d` that carries each `(1, v i)` to a positive multiple of `(1, w (σ i))` (`IsProjIso`).
- The space of realizations is `Realization v` in `Challenge.lean` and `Real v` in the library. The shape space with names is `ShapeSpace v` and `Cls v`, the shape space without names is `ShapeSpace₀ v` and `Cls0 v`.
- A finite subgroup of `O(d)` is an abstract finite group with an injective homomorphism into the group of the linear isometries of `ℝ^d`.
- The Lean names of the theorems in `Statements.lean` have other letters than the print: `thm_C`, `thm_D`, `thm_B`, `thm_A` are the printed Theorems A, B, C, D. The names in `Challenge.lean` and `Solution.lean` are the printed ones.

Extracts: the files of `Library/` for this paper are extracts of larger files. Each file holds only a part of the declarations of the larger file, and each
of these declarations is unchanged.


## Theorem A

Printed text:

> **(i)** Let $X\subset\mathbb R^n$ be a non-empty set that is given by finitely many equations $f_i=0$, finitely many inequalities $h_j>0$ and $k$ inequalities $g_1,\dots,g_k\ge0$, for polynomials with rational coefficients. For each $d\ge\max(4,k+1)$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices such that $\mathcal M_0(P)$ is homeomorphic to $X$.
>
> **(ii)** Let $\mathcal K$ be a complex of dimension at most $n$ and $\mathcal L$ a subcomplex with $|\mathcal K|\ne|\mathcal L|$. For each $d\ge\max(4,n+1)$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices such that $\mathcal M_0(P)$ is homeomorphic to $|\mathcal K|-|\mathcal L|$.
>
> **(iii)** For each polytope $P$ of any dimension the space $\mathcal M_0(P)$ is locally compact, and it is homeomorphic to a bounded semialgebraic set over $\mathbb Q$ that is open in its closure.
>
> **(iv)** A non-empty topological space is homeomorphic to $\mathcal M_0(P)$ for some polytope $P$ of some dimension if and only if it is homeomorphic to $|\mathcal K|-|\mathcal L|$ for a complex $\mathcal K$ and a subcomplex $\mathcal L$.

Status: proved. Lean: `NamelessShapes.Solution.theorem_A`, `NamelessShapes.Triangulation.theorem_A_full`, `NamelessShapes.thm_C`; in `Challenge.lean`: `Theorem_A`.

In `Challenge.lean`:

```lean
def Theorem_A : Prop :=
  (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
    X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X)) ∧
  (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), IsComplex K → IsComplex L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → space K ≠ space L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ)))) ∧
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (ShapeSpace₀ v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), IsSemialgebraic T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧
        Nonempty (ShapeSpace₀ v ≃ₜ T)) ∧
  (∀ (X : Type) [TopologicalSpace X] [Nonempty X],
      (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace₀ v)) ↔
        ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ))))
```

In `TheoremAWithoutHypothesis.lean` (`Theorem_A_full` has the same text as `Theorem_A`):

```lean
theorem theorem_A_full : Theorem_A_full
```

In `Statements.lean`:

```lean
theorem thm_C :
    (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
      X = {x | (∀ f ∈ E, MvPolynomial.aeval x f = 0) ∧ (∀ j, 0 ≤ MvPolynomial.aeval x (g j)) ∧ ∀ h ∈ P, 0 < MvPolynomial.aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ X)) ∧
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), PT4.Cor.Cx K → PT4.Cor.Cx L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → PT4.Cor.Sp K ≠ PT4.Cor.Sp L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), PT4.Sa.SemiAlg T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = _root_.closure T ∩ U) ∧ Nonempty (Cls0 v ≃ₜ T)) ∧
    (PT4.Cor.Lojasiewicz → ∀ (X : Type) [TopologicalSpace X] [Nonempty X], (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ Cls0 v)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ))))
```

Differences and notes:

- Reader: `thm_C` and `Short4.A.thm_C_short` SAME in the parts (i), (ii) and (iii), WEAKER in part (iv): missing is a proof of the triangulation theorem, which is the hypothesis `Lojasiewicz` there. `theorem_A_full` and `Solution.theorem_A` have all four parts without it.
- Parts (i) to (iii) have no hypothesis; (iii) also holds for `d = 0`.
- No part of `theorem_A_full` and of `Solution.theorem_A` has a hypothesis. Part (iv) is proved from Theorem 6.1, which is proved in `Triangulation.lean`.
- Part (iv) of `thm_C` in `Statements.lean` has the hypothesis `Lojasiewicz`, a stronger form of Theorem 6.1; see there. `theorem_A_full` takes the parts (i), (ii) and (iii) from `thm_C`.
- In (iii) the bounded set is a finite union of basic sets, and "open in its closure" is "the intersection of its closure with an open set".
- Second proof: `Short4.A.thm_C_short` in `ShortProofs/TheoremA.lean`, with the same statement. It follows the printed proof. Part (iv) has the same hypothesis `Lojasiewicz` as `thm_C`. `theorem_A_full` has the same argument for part (iv), with the proved Theorem 6.1 in the place of the hypothesis.

## Theorem B

Printed text:

> **(i)** If $m$ is odd, then no polytope $P$ of any dimension has an open subset of $\mathcal M(P)$ that is homeomorphic to $T_m$. In particular $\mathcal M(P)$ is never homeomorphic to the interval $[0,1]$.
>
> **(ii)** If $m$ is even, then for each $d\ge4$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices and $\mathcal M(P)\cong T_m$.
>
> **(iii)** For every $m$, each $d\ge4$ and each $N$ there are $d$-polytopes $P,P'$ with more than $N$ vertices, $\mathcal M_0(P)\cong T_m$ and $\mathcal M_0(P')\cong[0,1]$.

Status: proved. Lean: `NamelessShapes.Solution.theorem_B`, `NamelessShapes.thm_D`; in `Challenge.lean`: `Theorem_B`.

In `Challenge.lean`:

```lean
def Theorem_B : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (ShapeSpace v), IsOpen U → IsEmpty (U ≃ₜ Star m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Set.Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
      N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ Star m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ,
      (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Star m)) ∧
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Set.Icc (0 : ℝ) 1))
```

In `Statements.lean`:

```lean
theorem thm_D (m : ℕ) (hm : 1 ≤ m) :
    (Odd m → ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ U : Set (Cls v), IsOpen U → IsEmpty (U ≃ₜ Tm m)) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (Cls v ≃ₜ Icc (0 : ℝ) 1)) ∧
    (Even m → ∀ d, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls v ≃ₜ Tm m)) ∧
    (∀ d, 4 ≤ d → ∀ N : ℕ, (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Tm m)) ∧
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ Icc (0 : ℝ) 1))
```

Differences and notes:

- Reader: `thm_D` and `Solution.theorem_B` SAME.
- The space `T_m` is the quotient of `m` half-open intervals, for `m ≥ 1`.
- The Lean proof of (iii) uses Theorem A (i). The parity is proved and not cited.

## Corollary 1.1

Printed text:

> Let $k,\ell$ and $N$ be natural numbers with $1\le\ell\le k$, and let $d\ge4$. There is a $d$-polytope with more than $N$ vertices whose realizations form exactly $k$ projective classes with names and exactly $\ell$ classes without names. No other pairs of finite numbers occur, in any dimension.

Status: proved. Lean: `NamelessShapes.Solution.corollary_1_1`, `NamelessShapes.cor_count`; in `Challenge.lean`: `Corollary_1_1`.

In `Challenge.lean`:

```lean
def Corollary_1_1 : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ N k l : ℕ, 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (ShapeSpace v) = k ∧ Finite (ShapeSpace v) ∧ Nat.card (ShapeSpace₀ v) = l ∧ Finite (ShapeSpace₀ v)) ∧
  (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ,
    Finite (ShapeSpace v) → Nat.card (ShapeSpace v) = k → Nat.card (ShapeSpace₀ v) = l → 1 ≤ l ∧ l ≤ k)
```

In `Statements.lean`:

```lean
theorem cor_count :
    (∀ (d : ℕ), 4 ≤ d → ∀ (N k l : ℕ), 1 ≤ l → l ≤ k → ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Finite (Cls v) ∧ Nat.card (Cls0 v) = l ∧ Finite (Cls0 v)) ∧
    (∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ, Finite (Cls v) → Nat.card (Cls v) = k → Nat.card (Cls0 v) = l → 1 ≤ l ∧ l ≤ k)
```

Differences and notes:

- Reader: `cor_count` and `Solution.corollary_1_1` SAME.
- The second direction holds in Lean in each dimension.

## Theorem C

Printed text:

> Let $G$ be a finite group that acts on a non-empty basic set $S$ by basic maps, let $d\ge4$, and suppose that $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection. This is so if $G$ is isomorphic to a subgroup of $SO(d)$ or of $O(d-1)$, and for each finite group $G$ if $d>|G|$. For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$ with
>
> $$\Theta(s(g)\,c)=g\,\Theta(c)\qquad\text{for all }g\in G,\ c\in\mathcal M(P),$$
>
> and $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$.

Status: proved. Lean: `NamelessShapes.Reflections.theorem_C_printed`, `NamelessShapes.Reflections.reflection_free_cases`, `NamelessShapes.thm_B`, `NamelessShapes.Solution.theorem_C_print`; in `Challenge.lean`: `Theorem_C`; in `PrintedStatements.lean`: `Theorem_C_printed`.

In `TheoremCGroups.lean`:

```lean
def HasReflectionFree (d : ℕ) (G : Type) [Group G] : Prop := ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)
theorem theorem_C_printed (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] :
    (HasReflectionFree d G → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
        N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
        ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) → HasReflectionFree d G) ∧
    ((∃ ρ : G →* O (d - 1), Function.Injective ρ) → HasReflectionFree d G) ∧
    (Nat.card G < d → HasReflectionFree d G)
theorem reflection_free_cases (d : ℕ) (G : Type) [Group G] [Finite G] :
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) → HasReflectionFree d G) ∧
    (1 ≤ d → (∃ ρ : G →* O (d - 1), Function.Injective ρ) → HasReflectionFree d G) ∧
    (Nat.card G < d → HasReflectionFree d G)
```

In `Challenge.lean`:

```lean
def Theorem_C : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G], (∃ ρ : G →* O (d - 1), Function.Injective ρ) →
    ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
        N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
        ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
  (∀ (d : ℕ) (G : Type) [Group G] [Finite G], Nat.card G < d → ∃ ρ : G →* O (d - 1), Function.Injective ρ)
```

In `PrintedStatements.lean`:

```lean
def Theorem_C_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G],
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S → ∀ N : ℕ,
        ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S),
          N < Fintype.card V ∧ IsPolytope v ∧
          (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
          ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
    ((∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1) →
      ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) ∧
    ((∃ ρ : G →* O (d - 1), Function.Injective ρ) → ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) ∧
    (Nat.card G < d → ∃ ρ : G →* O d, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g))
```

In `PrintedSolution.lean`:

```lean
theorem theorem_C_print : Theorem_C_printed
```

In `Statements.lean`:

```lean
theorem thm_B :
    (∀ (d : ℕ), 4 ≤ d → ∀ (G : Type) [Group G] [Finite G], (∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r) →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty → (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb G S), N < Fintype.card V ∧ IsPolytope v ∧
        (∀ (g : G) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))) ∧
    (∀ (d : ℕ) (G : Type) [Group G] [Finite G], Nat.card G < d → ∃ r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1)), Function.Injective r)
```

Differences and notes:

- Reader: `theorem_C_print` SAME as the whole theorem, with the three sufficient conditions (`SO(d)`, `O(d-1)`, `d > |G|`). It is `theorem_C_printed` written with Mathlib and the definitions of `Challenge.lean` only.
- Reader: `thm_B` and `Solution.theorem_C` WEAKER: missing are the groups that embed in `O(d)` without reflections and not in `O(d-1)`, and the case of `SO(d)`. `theorem_C_printed` has them.
- Reader: `theorem_C_printed` SAME. `HasReflectionFree d G` says that `G` is isomorphic to a subgroup of `O(d)` that contains no reflection. The last three clauses are the second sentence; `reflection_free_cases` has them alone.
- `thm_B` and `Theorem_C` of `Challenge.lean` say less than the print: `G` is isomorphic to a subgroup of `O(d-1)`. Their second part says that this is so if `d > |G|`.
- The homeomorphism to `S/G` is included.

## Theorem D

Printed text:

> Let $d\ge4$, let $G$ be a finite subgroup of $O(d)$ that acts on a non-empty basic set $S$ by basic maps, and suppose that
>
> $$\tag{1.1}
> \text{no element of $G$ that is a reflection in a hyperplane fixes a point of $S$.}$$
>
> Let $G$ also act on a finite set $J$, which can be empty, such that only $1$ fixes an element of $J$. For $j\in J$ let $F_j(y)$, $y\in S$, be realizations of a polytope $\Phi_j$ of dimension less than $d$ whose coordinates are basic maps on $S$, for example regular functions, with $\Phi_{hj}=\Phi_j$ and
>
> $$\tag{1.2}
> F_{hj}(hy)=F_j(y)\qquad(h\in G,\ j\in J,\ y\in S).$$
>
> For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$, realizations $W(y)$ of $P$ in the class $\Theta^{-1}(y)$ that are continuous in $y\in S$, and pairwise disjoint lists $e_j$, $j\in J$, of vertices of $P$ such that
>
> **(i)** $\Theta(s(g)c)=g\,\Theta(c)$ for all $g\in G$ and $c\in\mathcal M(P)$;
>
> **(ii)** the isometry $g$ takes the vertex $a$ of $W(y)$ to the vertex $s(g)a$ of $W(gy)$, for all $g\in G$, $y\in S$ and all names $a$;
>
> **(iii)** $e_{hj}=s(h)e_j$, vertex by vertex, and in *every* realization $w$ of $P$ the list $e_j$ is a marked face with the shape $F_j(\Theta([w]))$;
>
> **(iv)** in every realization of $P$ a projective map that fixes each vertex is the identity.

Status: proved. Lean: `NamelessShapes.Reflections.theorem_D_basic_marks`, `NamelessShapes.Reflections.theorem_D_names`, `NamelessShapes.thm_A`, `NamelessShapes.Solution.theorem_D_print`; in `Challenge.lean`: `StatementD`, `Theorem_D`; in `PrintedStatements.lean`: `Theorem_D_printed`.

In `ProjectiveStabilizer.lean`:

```lean
def NamesDetermine {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), (∀ a, g (1, w.1 a) = k a • (1, w.1 a)) → ∃ c : ℝ, ∀ z, g z = c • z
```

In `BasicMarks.lean`:

```lean
theorem theorem_D_basic_marks (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (h11 : ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j, IsBasicMap fun (y : S) (p : I j × Fin (r j)) => (F j y).1 p.1 p.2)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ NamesDetermine v
```

In `Challenge.lean`:

```lean
def StatementD (d : ℕ) (condition : Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (condition → ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    ∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)

def Theorem_D : Prop := ∀ d : ℕ, 4 ≤ d → StatementD d True
```

In `PrintedStatements.lean`:

```lean
def VertexFixingIsIdentity {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (w : Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ),
    (∀ a, g (1, w.1 a) = k a • ((1, w.1 a) : ℝ × (Fin d → ℝ))) → ∃ c : ℝ, ∀ z, g z = c • z
def Theorem_D_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsBasicMap fun (y : S) (_ : Unit) => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧
    VertexFixingIsIdentity v
```

In `PrintedSolution.lean`:

```lean
theorem theorem_D_print : Theorem_D_printed
```

In `Statements.lean`:

```lean
theorem thm_A (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hb : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j) (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ Realizes ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ ∀ (w : PT4.G.Real v) j, FaceAs (F j (Θ (cl w))).1 w.1 (e j)
```

Differences and notes:

- Reader: `theorem_D_print` SAME as the whole theorem, written with Mathlib and the definitions of `Challenge.lean` only. Each coordinate of `F_j` alone is a basic map, and `VertexFixingIsIdentity v` is (iv), written with linear bijections of `ℝ × ℝ^d`. The properties (i) and (ii), that `W` is continuous and that `W(y)` is in the class of `y` are the four clauses of `IsEquivariant`; "without repetition" is the first clause of `IsMarkedFace`.
- Reader: `thm_A` and `Solution.theorem_D` WEAKER: missing are the marked faces whose coordinates are basic maps and not regular, and property (iv). `theorem_D_names` WEAKER: it has (iv), and only the marked faces with basic coordinates are missing. `theorem_D_basic_marks` has both.
- Reader: `theorem_D_basic_marks` SAME as the printed theorem, with basic coordinates and with (iv). `NamesDetermine v` is (iv), written with linear maps of `ℝ × ℝ^d`. `theorem_D_names` is the case of regular coordinates.
- `thm_A` and `Theorem_D` of `Challenge.lean` say less than the print: the coordinates of the marked faces are regular functions, and (iv) is not there.
- `G` is an abstract finite group with an injective homomorphism `ρ` into the group of the linear isometries of `ℝ^d`. `noref` is the condition (1.1).
- The polytope `Φ_j` is given by the list `φ j` of its vertices, in the dimension `r j < d` with the names `I j`. The equality `Φ_(hj) = Φ_j` is written with equalities `eI`, `er` of the sets of names and of the dimensions and with the lists of the vertices.
- In `Statements.lean` the structure `Realizes` holds that `W` is continuous, that the class of `W(y)` is the inverse image of `y` under `Θ`, and the properties (i) and (ii). In `Challenge.lean` this is `IsEquivariant`.
- Property (i) is written in `Statements.lean` with the action of the automorphisms on the classes, and in `Challenge.lean` with pairs of realizations of which one is the renamed other one. `Solution.lean` proves that the two forms are equivalent.
- The marked face is a list `e j` of names, one for each vertex of `Φ_j`. Property (iii) says that `e (h j)` is the image of `e j` under `s(h)`, name by name.
- `StatementD d True` is the theorem with the condition (1.1), and `StatementD d False` is the sentence without it.

## Corollary 1.2

Printed text:

> Let $P$ and $W(y)$ be as in Theorem D. A projective map that is defined on $\operatorname{conv}W(y)$ takes the set of vertices of $W(y)$ onto itself if and only if it is an element $g\in G$ with $gy=y$.

Status: proved. Lean: `NamelessShapes.Reflections.projective_symmetries_iff`, `NamelessShapes.Reflections.projMap_eq`, `NamelessShapes.cor_affine`, `NamelessShapes.Solution.corollary_1_2_print`; in `Challenge.lean`: `Corollary_1_2`; in `PrintedStatements.lean`: `Corollary_1_2_printed`.

In `ProjectiveSymmetriesIff.lean`:

```lean
variable {d : ℕ}
noncomputable def projMap (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (x : Fin d → ℝ) : Fin d → ℝ := (g (1, x)).1⁻¹ • (g (1, x)).2
theorem projective_symmetries_iff {G : Type} [Group G] (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) (y : S)
    (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (hg : ∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) :
    projMap g '' Set.range (W y).1 = Set.range (W y).1 ↔ ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap (ρ h) x)
theorem projMap_eq {g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))} {r : O d} {c : ℝ} (c0 : c ≠ 0) (h : ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap r x)) (x : Fin d → ℝ) :
    projMap g x = coordMap r x
```

In `Challenge.lean`:

```lean
def Corollary_1_2 : Prop :=
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W →
    ∀ (y : S) (T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      T '' Set.range (fun a => point ((W y).1 a)) = Set.range (fun a => point ((W y).1 a)) ↔ ∃ g : G, g • y = y ∧ ∀ x, T x = ρ g x
```

In `PrintedStatements.lean`:

```lean
def Corollary_1_2_printed : Prop :=
  ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W → VertexFixingIsIdentity v →
    ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), (∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) →
      ((fun x => (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range (W y).1 = Set.range (W y).1 ↔
        ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • ((t, (ρ h (point x)).ofLp) : ℝ × (Fin d → ℝ)))
```

In `PrintedSolution.lean`:

```lean
theorem corollary_1_2_print : Corollary_1_2_printed
```

In `Statements.lean`:

```lean
theorem cor_affine {G : Type} [Group G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → PT4.G.Real v)
    (H : Realizes ρ v s Θ W) (y : S) (T : Ed d →ᵃ[ℝ] Ed d) :
    T '' Set.range (fun a => pE ((W y).1 a)) = Set.range (fun a => pE ((W y).1 a)) ↔ ∃ g : G, g • y = y ∧ ∀ x, T x = ρ g x
```

Differences and notes:

- Reader: `corollary_1_2_print` STRONGER: the equivalence is the printed one, and it holds for all `P` and `W` with the properties (i), (ii) and (iv) of Theorem D, for each `d` and each space `S`. It is written with Mathlib and the definitions of `Challenge.lean` only; `VertexFixingIsIdentity` is quoted at Theorem D.
- Reader: `cor_affine` and `Solution.corollary_1_2` WEAKER: missing are the projective maps that are not affine. `projective_symmetries_iff` has them. `projMap_eq` SAME as the words "it is an element `g`": a linear map that is a multiple of `(t, x) ↦ (t, g x)` gives the projective map `g`.
- Reader: `projective_symmetries_iff` SAME: the equivalence for each projective map that is defined on `W(y)`. Its hypotheses are the properties (i), (ii) and (iv) of Theorem D; `NamesDetermine` is (iv). `projMap_eq` is a step: the projective map of a multiple of `g` is the map `g`.
- `cor_affine` and `Corollary_1_2` of `Challenge.lean` are for affine maps only. They do not use (iv), as the text after the proof says.
- Holds in Lean for each polytope and action with the properties that Theorem D gives.

## Corollary 1.3

Printed text:

> Let $d\ge4$, let $G$ be a finite subgroup of $O(d)$ and $k\ge1$, and suppose that $k$ is even or that $G$ contains no reflection. For each $N$ there is a $d$-polytope with more than $N$ vertices that has exactly $k$ projective classes with names and an automorphism group isomorphic to $G$.

Status: proved. Lean: `NamelessShapes.Solution.corollary_1_3`, `NamelessShapes.cor_finite`; in `Challenge.lean`: `Corollary_1_3`.

In `Challenge.lean`:

```lean
def Corollary_1_3 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ → ∀ k : ℕ, 1 ≤ k →
    (Even k ∨ ∀ g, ¬ IsReflection (ρ g)) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (ShapeSpace v) = k ∧ Nonempty (G ≃* Aut v)
```

In `Statements.lean`:

```lean
theorem cor_finite (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (hρ : Function.Injective ρ) (k : ℕ) (hk : 1 ≤ k) (h : Even k ∨ ∀ g, ¬ IsMirror (ρ g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Cls v) = k ∧ Nonempty (G ≃* combAut v)
```

Differences and notes:

- Reader: `cor_finite` and `Solution.corollary_1_3` SAME.
- Both cases are in one Lean theorem.
- The number of the classes is `Nat.card = k` with `k ≥ 1`. So the space of the classes is finite.

## Corollary 1.4

Printed text:

> Let $d\ge4$, let $\rho\in O(d)$ with $\rho^2=1\ne\rho$, and let $A,B$ be two realizations with rational coordinates of a polytope of dimension less than $d$. For each $N$ there is a $d$-polytope $P$ with more than $N$ vertices, with exactly two automorphisms $1$ and $s$ and exactly two classes with names, and with disjoint lists $e$ and $s(e)$ of vertices, such that in the realizations in one class $e$ and $s(e)$ are marked faces with the shapes $A$ and $B$, and in those in the other class with the shapes $B$ and $A$. There are realizations $w,w'$ in the two different classes with $\rho(w_a)=w'_{s(a)}$ for all names $a$.

Status: proved. Lean: `NamelessShapes.Solution.corollary_1_4`, `NamelessShapes.cor_exchange`; in `Challenge.lean`: `Corollary_1_4`.

In `Challenge.lean`:

```lean
def Corollary_1_4 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ r : O d, r * r = 1 → r ≠ 1 → ∀ (I : Type) [Finite I] (k : ℕ), k < d → ∀ g : I → Fin k → ℝ, IsPolytope g →
    ∀ A B : Realization g, (∀ i a, ∃ q : ℚ, A.1 i a = q) → (∀ i a, ∃ q : ℚ, B.1 i a = q) → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e₁ e₂ : I → V) (c₁ c₂ : ShapeSpace v) (w₁ w₂ : Realization v),
        N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
        c₁ ≠ c₂ ∧ (∀ c : ShapeSpace v, c = c₁ ∨ c = c₂) ∧ (∀ i, e₂ i = s (e₁ i)) ∧ Disjoint (Set.range e₁) (Set.range e₂) ∧
        (∀ w : Realization v, cls w = c₁ → IsMarkedFace A.1 w.1 e₁ ∧ IsMarkedFace B.1 w.1 e₂) ∧
        (∀ w : Realization v, cls w = c₂ → IsMarkedFace B.1 w.1 e₁ ∧ IsMarkedFace A.1 w.1 e₂) ∧
        cls w₁ = c₁ ∧ cls w₂ = c₂ ∧ ∀ a, r (point (w₁.1 a)) = point (w₂.1 (s a))
```

In `Statements.lean`:

```lean
theorem cor_exchange (d : ℕ) (hd : 4 ≤ d) (r : Ed d ≃ₗᵢ[ℝ] Ed d) (rr : r * r = 1) (r1 : r ≠ 1) (I : Type) [Finite I] (k : ℕ) (hk : k < d) (g : I → Fin k → ℝ) (hg : IsPolytope g) (A B : PT4.G.Real g)
    (hA : ∀ i a, ∃ q : ℚ, A.1 i a = q) (hB : ∀ i a, ∃ q : ℚ, B.1 i a = q) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e1 e2 : I → V) (c1 c2 : Cls v) (W1 W2 : PT4.G.Real v), N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
      c1 ≠ c2 ∧ (∀ c : Cls v, c = c1 ∨ c = c2) ∧ (∀ i, e2 i = s (e1 i)) ∧ Disjoint (Set.range e1) (Set.range e2) ∧
      (∀ w : PT4.G.Real v, cl w = c1 → FaceAs A.1 w.1 e1 ∧ FaceAs B.1 w.1 e2) ∧ (∀ w : PT4.G.Real v, cl w = c2 → FaceAs B.1 w.1 e1 ∧ FaceAs A.1 w.1 e2) ∧
      cl W1 = c1 ∧ cl W2 = c2 ∧ ∀ a, r (pE (W1.1 a)) = pE (W2.1 (s a))
```

Differences and notes:

- Reader: `cor_exchange` and `Solution.corollary_1_4` SAME.
- No difference in content.

## Theorem E

Printed text:

> Let $P$ be a $d$-polytope, $d\ge1$, and let $T$ be an affine reflection that takes the set of vertices of a realization $w$ of $P$ onto itself. Let $s\in\operatorname{Aut}(P)$ be the automorphism with $T(w_a)=w_{s(a)}$. If the connected component of $[w]$ in $\mathcal M(P)$ is compact, then one of the following holds.
>
> **(i)** $P$ has a facet $A$ with $s(A)\ne A$ such that each vertex of $P$ is in $A$ or in $s(A)$.
>
> **(ii)** $P$ has a vertex $a$ with $s(a)\ne a$ such that each facet of $P$ contains $a$ or $s(a)$.

Status: proved. Lean: `NamelessShapes.Solution.theorem_E`, `NamelessShapes.thm_E`; in `Challenge.lean`: `Theorem_E`.

In `Challenge.lean`:

```lean
def Theorem_E : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)), IsAffineReflection T →
    T '' Set.range w.1 = Set.range w.1 →
      ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsCompact (connectedComponent (cls w)) →
        (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z)
```

In `Statements.lean`:

```lean
theorem thm_E (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : PT4.G.Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      (∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z)
```

Differences and notes:

- Reader: `thm_E`, `Solution.theorem_E` and `Short4.E.thm_E_short` SAME.
- The affine reflection is defined as in the paper. That the automorphism exists and is unique is a part of the Lean statement.
- The Lean statement also says that `s(A)` is a facet. The dimension `d ≥ 1` is not a hypothesis.
- Second proof: `Short4.E.thm_E_short` in `ShortProofs/TheoremE.lean`, with the same statement. It follows the printed proof, except that a facet that contains the vertex `a` and not `s(a)` gives the first pair of facets; the print gets it from the boundedness.

## Lemma 2.1

Printed text:

> For each polytope $P$ the identity of $\mathrm{Real}(P)$ induces a homeomorphism $\mathcal M(P)/\operatorname{Aut}(P)\to\mathcal M_0(P)$.

Status: proved. Lean: `NamelessShapes.lem_forget`.

In `Statements.lean`:

```lean
variable {V : Type} {d : ℕ} (v : V → Fin d → ℝ)
variable {v}
theorem lem_forget : ∃ H : MulAction.orbitRel.Quotient (combAut v) (Cls v) ≃ₜ Cls0 v, ∀ w : PT4.G.Real v, H (Quotient.mk _ (cl w)) = cl0 w
```

Definition used:

```lean
def combAut {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | PU6.IsCombIso v v σ}
-- the first field of the subgroup; in Library.Group.Aut
```

Definition used:

```lean
def setoid {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Setoid (Real v) where
  r w w' := IsProjIso w.1 w'.1 (Equiv.refl V)
-- and the proof that this is an equivalence relation
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Cls {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def cl {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : Cls v := Quotient.mk (setoid v) w
-- in Library.Restriction.Defs
```

Definition used:

```lean
def setoid0 {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Setoid (Real v) where
  r w w' := PU6.ProjEquiv w.1 w'.1
-- and the proof that this is an equivalence relation
-- in Library.Restriction.Defs
```

Definition used:

```lean
def Cls0 {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type := Quotient (setoid0 v)
-- in Library.Restriction.Defs
```

Definition used:

```lean
def cl0 {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) : Cls0 v := Quotient.mk (setoid0 v) w
-- in Library.RestrictNoNames.Free
```

Differences and notes:

- Reader: `lem_forget` STRONGER: `v` can be any list of points, not only a polytope.
- Lean also says that the map comes from the identity of the space of realizations.

## Lemma 2.2

Printed text:

> Let a finite group $G$ act on a non-empty basic set $S$ by basic maps, and let $\kappa_1$ be a real algebraic number. There are a closed basic set $\hat S\subset\mathbb R^n$, an action of $G$ on $\mathbb R^n$ by permutations of the coordinates that preserves $\hat S$, and an equivariant homeomorphism $\iota\colon S\to\hat S$ whose inverse is regular, such that one coordinate has the constant value $\kappa_1$ on $\hat S$.

Status: proved. Lean: `NamelessShapes.lem_model`.

In `Statements.lean`:

```lean
variable {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S]
theorem lem_model (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : S ≃ₜ T), Basic T ∧ IsClosed T ∧ (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ (∀ k : ν, Reg (Subtype.val : T → Fin n → ℝ) fun x => (ι.symm x).1 k) ∧ ∃ j, ∀ x ∈ T, x j = κ₁
```

Differences and notes:

- Reader: `lem_model` STRONGER: `S` can be empty. All else is the same.
- `S` may be empty.
- The inverse of `ι` is a projection to coordinates.

## Lemma 2.3

Printed text:

> Let $G\subset O(d)$ be a finite group. There are $c\in O(d)$ and a real number field $K$ such that all matrices $cgc^{-1}$, $g\in G$, have entries in $K$.

Status: proved. Lean: `NamelessShapes.lem_field`.

In `Statements.lean`:

```lean
theorem lem_field (d : ℕ) (G : Subgroup (orthogonalGroup (Fin d) ℝ)) [Finite G] :
    ∃ (c : orthogonalGroup (Fin d) ℝ) (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K ∧ ∀ g ∈ G, ∀ i j, (c * g * c⁻¹ : orthogonalGroup (Fin d) ℝ).1 i j ∈ K
```

Differences and notes:

- Reader: `lem_field` SAME.
- Holds in each dimension.
- The Lean proof uses an average over the group and a polar decomposition. The printed one uses characters.

## Lemma 3.1

Printed text:

> Let $M$ be a natural number. There is a $G$-carrier $X$ that does not depend on $y$, with $V_0$ the set of all vertices and with vertices in $K^d$. It has vertices $v_1,\dots,v_M$ such that no facet of $X$ contains two different elements of the set $\{gv_i:g\in G,\ 1\le i\le M\}$, and these $|G|M$ elements are different.

Status: proved. Lean: `NamelessShapes.lem_base`.

In `Statements.lean`:

```lean
theorem lem_base {d : ℕ} (hd : 4 ≤ d) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) (ρi : Function.Injective ρ) {ν : Type} (S : Set (ν → ℝ)) [MulAction G S]
    (κ : ℝ) (j : ν) (hj : ∀ x ∈ S, x j = κ) (hK : ∀ g (i k : Fin d), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ}) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : V → Fin d → ℝ) (v : Fin M → V), GCarrier ρ S pm (fun _ => X) Set.univ ∧ (∀ a k, X a k ∈ IntermediateField.adjoin ℚ {κ}) ∧
      Function.Injective (fun p : G × Fin M => pm p.1 (v p.2)) ∧ ∀ F, IsFacet X F → ∀ p q : G × Fin M, pm p.1 (v p.2) ∈ F → pm q.1 (v q.2) ∈ F → p = q
```

Differences and notes:

- Reader: `lem_base` SAME. `GCarrier` has the clauses (P1) to (P3) and (G1) to (G4), and the constant family `fun _ => X` says that the carrier does not depend on `y`.
- Stated under the standing reductions of the paper. `K` is the field of one constant coordinate of `S`.

## Lemma 3.2

Printed text:

> There is a $G$-carrier $X_y$ over $S$ with pairwise disjoint lists $e_j$, $j\in J$, of vertices outside $V_0$ such that $e_{hj}=he_j$, vertex by vertex, and such that $e_j$ is the list of the vertices of a facet of $X_y$ that is projectively equivalent to $F_j(y)$.

Status: proved. Lean: `NamelessShapes.lem_marks`.

In `Statements.lean`:

```lean
theorem lem_marks {D : ℕ} (hd : 4 ≤ D + 1) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed (D + 1) ≃ₗᵢ[ℝ] Ed (D + 1))) (ρi : Function.Injective ρ) {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hG : ∀ (g : G) i, Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 i) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (κ : ℝ) (j0 : ν) (hj : ∀ x ∈ S, x j0 = κ) (hK : ∀ g (i k : Fin (D + 1)), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ})
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ j, Finite (I j)] (φ : ∀ j, I j → Fin D → ℝ)
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) a) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin (D + 1) → ℝ) (V0 : Set V) (e : ∀ j, I j → V), GCarrier ρ S pm X V0 ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ j i, e j i ∉ V0) ∧
      (∀ h j i, e (h • j) i = pm h (e j (cast (eI h j) i))) ∧ ∀ y j, IsFacet (X y) (Set.range (e j)) ∧ FaceAs (F j y).1 (X y) (e j)
```

Differences and notes:

- Reader: `lem_marks` SAME, for the data as after the reductions of Section 3.2. The dimension `d` is `D + 1`.
- Stated under the standing reductions of the paper and the condition on reflections of Theorem D.
- The Lean proof puts all marked facets into one piece. The printed one uses one vertex for each orbit.

## Lemma 3.3

Printed text:

> The second formula in (3.6) does not depend on the choice of $g$. So $E^r_{gl}[gy](gx)=E^r_l[y](x)$ for all edges $l$ of $\Gamma_0$ and all $g\in G$.

Status: proved. Lean: `NamelessShapes.cuts_well_defined`.

In `Statements.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem cuts_well_defined (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) :
    (∀ v w, Eg X V0 v w → ∀ g : G, s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) → ∀ r y z,
      D.Eo (D.rep s(v, w)) r (g⁻¹ • y) (ac (ρ g⁻¹).1 z) = D.Ec ρ s(v, w) r y z) ∧
    ∀ v w, Eg X V0 v w → ∀ (g : G) (r : Idx n (turn G (D.rep s(g • v, g • w)))) (r' : Idx n (turn G (D.rep s(v, w)))), HEq r r' → ∀ y z,
      D.Ec ρ s(g • v, g • w) r (g • y) (ac (ρ g).1 z) = D.Ec ρ s(v, w) r' y z
```

Differences and notes:

- Reader: `cuts_well_defined` SAME: the first part says that the formula does not depend on `g`, the second part is the last sentence.
- The setting (carrier, slopes, cuts) is written as structures with the formulas of the paper.

## Lemma 3.4

Printed text:

> The integer $\omega$, the vectors $a^r_l$, the number $\kappa$ and the function $\varepsilon$ can be chosen such that the following holds.
>
> **(a)** $K_y$ is a $d$-polytope, and its face lattice does not depend on $y$. Its vertices are the vertices of $X_y$ outside $V_0$, near which $K_y=X_y$, and the vertices of the facets $Q_v=K_y\cap\{h_v=0\}$. The polytope $Q_v$ is simple, and its facets are given by exactly the forms in $I_v$. The $U_v[y]$ are pairwise disjoint $d$-polytopes with $U_v[y]\cap K_y=Q_v$, and all facet forms and cuts that are not in $I_v$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v[y]$.
>
> **(b)** For each $v\in V_0$ the family $\sigma_v[y]=(h_v[y];I_v[y])$, $y\in S$, is a family of stars that has hosts for each $N$.

Status: proved. Lean: `NamelessShapes.SameCuts.lemma_3_4_rational`, `NamelessShapes.lem_star`.

In `Statements.lean`:

```lean
variable {D : ℕ} {G Q A Φ st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)}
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
          Concl C Tb h (Pi.single 0 1) (fun y a => x y (.inl a)) th w κ fun y => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹
```

Differences and notes:

- `lemma_3_4_rational` in `SameCuts.lean` is the full printed lemma, for any `G`-carrier. Reader: SAME. Its Lean text is in the entry "Lemma 3.4 for a $G$-carrier" in the last part of this file.
- Reader: `lem_star` WEAKER: missing are the sentence that `K_y = X_y` near the vertices outside `V_0`, the sentence that the cells `U_v` are `d`-polytopes with `U_v ∩ K_y = Q_v`, and the form for a `G`-carrier. `lemma_3_4_rational` has all of them.
- Holds for all regular slopes in `[-1, 1]` and all regular forms with the values `-1` and `1` at the ends, which is more general than the print. The cuts are in the notation of the carrier.
- The depth in the Lean statement is one explicit function: `ε(y) = 1/(c(1 + |y|²)^m)` with natural numbers `c, m ≥ 1`. The conclusion is stated for this function. The library also has the statement for each regular positive function below a bound (`star` in `CutStarC.lean`).
- The integer `ω` in the form `h_v` is 40 in Lean.
- "Hosts" in (b) are hosts for each number `N`, with at least `N` vertices.

## Lemma 3.5

Printed text:

> Let $l$ be an edge of $\Gamma_0$, let $y',y''\in S$, and let $A$ be a linear bijection of $E$ such that $p[y'']\circ A\approx p[y']$ for each of the forms $p=H$, $H\supset l$, and $p=E^r_l$, $1\le r\le R$.
>
> **(a)** If $l$ is free, then $y''=y'$ and $A$ is a positive multiple of the identity.
>
> **(b)** If $l$ is a mirror edge with the reflection $s$, then either $y''=y'$ and $A$ is a positive multiple of the identity, or $y''=sy'$ and $A$ is a positive multiple of $s$.

Status: proved. Lean: `NamelessShapes.edge_knows`.

In `Statements.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem edge_knows (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (y' y'' : S) (A : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1))
    (hH : ∀ Z, Fc X Z → v ∈ Z → w ∈ Z → Ap (HF (X y'') Z ∘ₗ A.toLinearMap) (HF (X y') Z))
    (hE : ∀ r, Ap (D.Ec ρ s(v, w) r y'' ∘ₗ A.toLinearMap) (D.Ec ρ s(v, w) r y')) :
    ((∀ g : G, s(g • v, g • w) = s(v, w) → g = 1) → y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∧
    ∀ s : G, s ≠ 1 → s(s • v, s • w) = s(v, w) → (y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∨ (y'' = s • y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • ac (ρ s).1 z)
```

Differences and notes:

- Reader: `edge_knows` SAME, both parts, for each edge of the graph.
- No difference in content.

## Lemma 3.6

Printed text:

> Every realization $w$ of $P$ is equivalent to $P_y$ for exactly one $y\in S$.

Status: proved. Lean: `NamelessShapes.every_and_homeo`.

In `Statements.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem every_and_homeo (hm3 : 3 ≤ m) (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ D : CutData G X V0, ∀ N : ℕ, Nonempty (HostSys ρ D 40 N) ∧ ∀ H : HostSys ρ D 40 N, Nonempty (Glued H) ∧ ∀ P : Glued H, ∀ y0 : Basic E0 H0,
      (∀ w : Real (P.P y0), ∃! y, IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧
      ∃ Θ : Cls (P.P y0) ≃ₜ Basic E0 H0, (∀ (w : Real (P.P y0)) (y : Basic E0 H0), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y) ∧
        ∀ (g : G) (c : Cls (P.P y0)), Θ (PT4.W10.act (PT4.G.comb_symm (sg_comb C P hn g y0)) c) = g • Θ c
```

Differences and notes:

- Reader: `every_and_homeo` SAME: the clause with exactly one `y`. It also gives the cuts, the hosts and the polytopes.
- Lemmas 3.6 and 3.7 are one Lean theorem.
- It has no hypothesis from [MF]: the cuts, the hosts and the glued polytopes exist by proof.

## Lemma 3.7

Printed text:

> The map $\Theta\colon\mathcal M(P)\to S$ with $\Theta([w])=y$ for $w\sim P_y$ is a homeomorphism, and $\Theta(s(g)c)=g\,\Theta(c)$ for all classes $c$ and all $g\in G$.

Status: proved. Lean: `NamelessShapes.every_and_homeo`.

In `Statements.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem every_and_homeo (hm3 : 3 ≤ m) (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ D : CutData G X V0, ∀ N : ℕ, Nonempty (HostSys ρ D 40 N) ∧ ∀ H : HostSys ρ D 40 N, Nonempty (Glued H) ∧ ∀ P : Glued H, ∀ y0 : Basic E0 H0,
      (∀ w : Real (P.P y0), ∃! y, IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧
      ∃ Θ : Cls (P.P y0) ≃ₜ Basic E0 H0, (∀ (w : Real (P.P y0)) (y : Basic E0 H0), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y) ∧
        ∀ (g : G) (c : Cls (P.P y0)), Θ (PT4.W10.act (PT4.G.comb_symm (sg_comb C P hn g y0)) c) = g • Θ c
```

Differences and notes:

- Reader: `every_and_homeo` SAME: the homeomorphism and its equivariance.
- A part of the Lean theorem of Lemma 3.6.

## Lemma 4.1

Printed text:

> An automorphism of a polytope that preserves each face of one complete flag is the identity.

Status: proved. Lean: `NamelessShapes.automorphism_fixing_flag`.

In `Statements.lean`:

```lean
theorem automorphism_fixing_flag {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {F : Fin d → Set V} (hF : CompleteFlag v F)
    {σ : Equiv.Perm V} (hσ : IsCombIso v v σ) (hk : ∀ i, σ '' F i = F i) : σ = 1
```

Definition used:

```lean
structure CompleteFlag {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : Fin d → Set V) : Prop where
  face : ∀ i, IsFace v (F i)
  chain : StrictMono F
  nonempty : ∀ i, (F i).Nonempty
  proper : ∀ i, F i ≠ Set.univ
-- in Library.NamelessSpaces.FixedFlag
```

Differences and notes:

- Reader: `automorphism_fixing_flag` SAME.
- No difference in content.

## Step 4.a (three kinds of vertices)

Printed text:

> $\alpha$ maps the set of all cube vertices to itself and the set of all sides to itself.

Status: proved. Lean: `NamelessShapes.three_kinds`, `NamelessShapes.Remarks.steps_for_the_polytope`.

In `Statements.lean`:

```lean
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
theorem three_kinds {α : Equiv.Perm W} (hα : IsCombIso P P α) : α '' {w | L.Cube w} = {w | L.Cube w} ∧ α '' {w | L.Side w} = {w | L.Side w}
```

Definition used:

```lean
def Cube (w : W) : Prop := ∃ g u, H.cubeU u ∧ w = L.lg (g, u)
-- in Library.NamelessSpaces.FiveSteps
```

Definition used:

```lean
def Side (w : W) : Prop := ∃ g u, H.sideU u ∧ w = L.lg (g, u)
-- in Library.NamelessSpaces.FiveSteps
```

Differences and notes:

- Reader: `three_kinds` SAME, for each polytope with the hypotheses `Large` and `Facts`. `steps_ex` alone WEAKER: it says only that these two hypotheses hold for the glued polytope with large hosts, and none of the five steps. `steps_for_the_polytope` has the steps for this polytope.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

## Step 4.b (full facets and cycles)

Printed text:

> There is a $g\in G$ such that $s(g)^{-1}\alpha$ maps the sides $a_t$ of the host at $v_0$ to themselves, in their cyclic order up to a rotation or a reflection, and in the same way the sides $b_c$ of this host, and the cube vertices of this host to themselves.

Status: proved. Lean: `NamelessShapes.full_facets_and_cycles`, `NamelessShapes.Remarks.steps_for_the_polytope`.

In `Statements.lean`:

```lean
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
theorem full_facets_and_cycles {α : Equiv.Perm W} (hα : IsCombIso P P α) : ∃ g, L.Keeps ((L.act g)⁻¹ * α)
```

Differences and notes:

- Reader: `full_facets_and_cycles` and `full_facets_and_cycles_short` SAME, for each polytope with the hypotheses `Large` and `Facts`. `Keeps` is the conclusion: the sides `a_t` and the sides `b_c` go to themselves up to a rotation or a reflection of the order, and the cube vertices of the host go to themselves.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).
- Second proof: `PL.N2.Ex.Large.full_facets_and_cycles_short` in `ShortProofs/CubeCycles.lean`, with the same statement. It follows the printed proof. The test with five third sides is used from the start; the file proves that it is equivalent to the count of the common full facets.

## Step 4.c (the sides are fixed)

Printed text:

> $\alpha'$ fixes each side.

Status: proved. Lean: `NamelessShapes.sides_fixed`, `NamelessShapes.Remarks.steps_for_the_polytope`.

In `Statements.lean`:

```lean
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
theorem sides_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) ∧ ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j)
```

Differences and notes:

- Reader: `sides_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

## Step 4.d (the cube vertices are fixed)

Printed text:

> $\alpha'$ fixes each cube vertex.

Status: proved. Lean: `NamelessShapes.cube_fixed`, `NamelessShapes.Remarks.steps_for_the_polytope`.

In `Statements.lean`:

```lean
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
theorem cube_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : ∀ i t, α' (L.lg (1, .c i t)) = L.lg (1, .c i t)
```

Differences and notes:

- Reader: `cube_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

## Step 4.e (one flag is fixed)

Printed text:

> $\alpha'$ is the identity.

Status: proved. Lean: `NamelessShapes.flag_fixed`, `NamelessShapes.Remarks.steps_for_the_polytope`.

In `Statements.lean`:

```lean
variable {r : ℕ} {G W : Type} [Group G]
variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
variable (L : Large H G W P b)
variable {L}
variable [Finite W] (F : H.Facts b) (L)
theorem flag_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : α' = 1
```

Differences and notes:

- Reader: `flag_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

## Corollary 4.2

Printed text:

> Let $P$, $s$ and $\Theta$ be as in Theorem D. There is a homeomorphism $\Psi\colon\mathcal A(P)\to S\times\mathbb R^d$ whose first component is the map to $\mathcal M(P)\cong S$, and a renaming by $s(g)$ becomes the map $(y,u)\mapsto(gy,gu)$. In particular the space of realizations modulo all affine maps is homeomorphic to $(S\times\mathbb R^d)/G$, and it has $S/G$ as a strong deformation retract.

Status: proved. Lean: `NamelessShapes.Reflections.affine_classes`, `NamelessShapes.Reflections.affine_classes_printed`, `NamelessShapes.Reflections.pairOrbits_retract`.

In `AffineClasses.lean`:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
def AffEq (w w' : Realization v) : Prop := ∃ (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Fin d → ℝ), Function.Bijective L ∧ ∀ a, w'.1 a = L (w.1 a) + t
abbrev AffineSpace (v : V → Fin d → ℝ) : Type := Quot (AffEq (v := v))
theorem affine_classes {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) :
    ∃ Ψ : AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d), (∀ w, (Ψ (Quot.mk _ w)).1 = Θ (cls w)) ∧
      ∀ (h : G) (w w' : Realization v), IsRenamed (s h : Equiv.Perm V) w w' → Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2)
```

In `AffineClassesAll.lean`:

```lean
abbrev AffineSpace₀ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Type :=
  Quot fun w w' : Realization v => ∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Fin d → ℝ), Function.Bijective L ∧ ∀ a, w'.1 (σ a) = L (w.1 a) + t
abbrev PairOrbits {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) (S : Type) [MulAction G S] : Type :=
  Quot fun p q : S × EuclideanSpace ℝ (Fin d) => ∃ h : G, q = (h • p.1, ρ h p.2)
theorem affine_classes_printed {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) :
    ∃ (Ψ : AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d)) (Ψ₀ : AffineSpace₀ v ≃ₜ PairOrbits ρ S),
      (∀ w, (Ψ (Quot.mk _ w)).1 = Θ (cls w)) ∧
      (∀ (h : G) (w w' : Realization v), IsRenamed (s h : Equiv.Perm V) w w' → Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2)) ∧
      (∀ w, Ψ₀ (Quot.mk _ w) = Quot.mk _ (Ψ (Quot.mk _ w))) ∧
      ∃ (i : C(OrbitSpace G S, AffineSpace₀ v)) (r : C(AffineSpace₀ v, OrbitSpace G S)), (∀ w, r (Quot.mk _ w) = Quot.mk _ (Θ (cls w))) ∧ (∀ o, r (i o) = o) ∧
        Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id _) (i.comp r) (Set.range i))
theorem pairOrbits_retract {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) (S : Type) [TopologicalSpace S] [MulAction G S] :
    ∃ (i : C(OrbitSpace G S, PairOrbits ρ S)) (r : C(PairOrbits ρ S, OrbitSpace G S)), (∀ y, i (Quot.mk _ y) = Quot.mk _ (y, 0)) ∧ (∀ p, r (Quot.mk _ p) = Quot.mk _ p.1) ∧
      (∀ o, r (i o) = o) ∧ Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id _) (i.comp r) (Set.range i))
```

Differences and notes:

- Reader: `pairOrbits_retract` SAME as the end of the last sentence: `(S × ℝ^d)/G` has `S/G` as a strong deformation retract. `affine_classes` WEAKER: missing is the last sentence, which `affine_classes_printed` has.
- Reader: `affine_classes_printed` SAME, with the last sentence. `affine_classes` has the statement without the last sentence, and `pairOrbits_retract` is a step for that sentence.
- The hypotheses are the properties (i), (ii) and (iv) of Theorem D. `NamesDetermine` (in `ProjectiveStabilizer.lean`) is (iv), written with linear maps of `ℝ × ℝ^d`.

## Theorem 4.3

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge4$, let $K=\mathbb Q(\kappa_1)$ be a real number field, and let $G$ be a finite subgroup of $GL_d(K)$. Let $G$ act on a non-empty basic set $S$ by regular maps, such that no reflection in $G$ fixes a point of $S$. Let $J$, $\Phi_j$ and $F_j(y)$ be as in Theorem D, where the coordinates of the $F_j(y)$ are regular functions on $S$. For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$, realizations $W(y)$ in the classes $\Theta^{-1}(y)$, $y\in S$, and pairwise disjoint lists $e_j$, $j\in J$, of vertices of $P$ with the properties (i) to (iv) of Theorem D, where in (ii) the linear map $g$ takes the place of the isometry, and with the following properties.
>
> **(a)** The coordinates of $\Theta([w])$ and the constant $\kappa_1$ are regular in the coordinates of the realization $w$ of $P$. The coordinates of $W(y)$ are regular functions of the point $(y,\kappa_1)$ of the basic set $S\times\{\kappa_1\}$.
>
> **(b)** For each subfield $L$ of $\mathbb R$ and each $y\in S$ the class $\Theta^{-1}(y)$ is over $L$ if and only if $K(y)\subseteq L$. The same is true for its image in $\mathcal M_0(P)$, and $K(gy)=K(y)$ for all $g\in G$.
>
> **(c)** If the constant function $\kappa_1$ is regular on $S$, for example if $K=\mathbb Q$, then $\Theta$ is regular in both directions.

Status: proved. Lean: `NamelessShapes.Solution.theorem_4_3_print`, `NamelessShapes.Fields.theorem_F`, `NamelessShapes.Fields.fields_with_group`.

In `PrintedStatements.lean`:

```lean
def IsLinearReflection {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  A ≠ 1 ∧ ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∀ x : Fin d → ℝ, ∑ k, a k * x k = 0 → A x = x
def IsRegularInRealization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : Realization v → ℝ) : Prop :=
  ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
    f w = MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) p / MvPolynomial.aeval (fun a : V × Fin d => w.1 a.1 a.2) q
def IsRegularInBothDirections {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ k, IsRegularInRealization v fun w => (Θ (cls w)).1 k) ∧ ∃ W : S → Realization v, (∀ y, cls (W y) = Θ.symm y) ∧ ∀ a k, IsRegular fun y => (W y).1 a k
def Theorem_4_3_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (κ : ℝ), IsAlgebraic ℚ κ →
  ∀ A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), Function.Injective A → (∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ}) →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → (∀ (g : G) k, IsRegular fun y : S => (g • y : S).1 k) →
  (∀ g, IsLinearReflection (A g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧
    ((∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧ (∀ y, Θ (cls (W y)) = y) ∧
      ∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
    ((∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
      (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ VertexFixingIsIdentity v) ∧
    ((∀ k, IsRegularInRealization v fun w => (Θ (cls w)).1 k) ∧ IsRegularInRealization v (fun _ => κ) ∧
      ∀ a k, ∃ p q : MvPolynomial (ν ⊕ Unit) ℚ, ∀ y : S, MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) q ≠ 0 ∧
        (W y).1 a k = MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) p / MvPolynomial.aeval (Sum.elim y.1 fun _ => κ) q) ∧
    (∀ L : Subfield ℝ, (∀ w₀ : Realization v, (∃ w : Realization v, cls w = cls w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
      (∀ w₀ : Realization v, (∃ w : Realization v, cls₀ w = cls₀ w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
      ∀ (g : G) (y : S), (∀ k, (g • y : S).1 k ∈ L) ↔ ∀ k, y.1 k ∈ L) ∧
    ((IsRegular fun _ : S => κ) → IsRegularInBothDirections Θ)
```

In `PrintedSolution.lean`:

```lean
theorem theorem_4_3_print : Theorem_4_3_printed
```

In `Fields/HyperplaneElements.lean`:

```lean
def FixesHyperplane {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  A ≠ 1 ∧ ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∀ x : Fin d → ℝ, ∑ k, a k * x k = 0 → A x = x
```

In `Fields/TheoremF.lean`:

```lean
def IsRegularOfRealization {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : Realization v → ℝ) : Prop :=
  ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
    f w = aeval (fun a : V × Fin d => w.1 a.1 a.2) p / aeval (fun a : V × Fin d => w.1 a.1 a.2) q
theorem theorem_F {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hrd : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧
      -- (1)
      ((∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧ (∀ y, Θ (cls (W y)) = y) ∧
        ∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
      -- (2)
      ((∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
        (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ NamesDetermine v) ∧
      -- (3)
      ((∀ k, IsRegularOfRealization v fun w => (Θ (cls w)).1 k) ∧ IsRegularOfRealization v (fun _ => κ) ∧
        ∀ a k, ∃ p q : MvPolynomial (ν ⊕ Unit) ℚ, ∀ y : S, aeval (Sum.elim y.1 fun _ => κ) q ≠ 0 ∧ (W y).1 a k = aeval (Sum.elim y.1 fun _ => κ) p / aeval (Sum.elim y.1 fun _ => κ) q) ∧
      -- (4)
      (∀ L : Subfield ℝ, (∀ w₀ : Realization v, (∃ w : Realization v, cls w = cls w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
        (∀ w₀ : Realization v, (∃ w : Realization v, cls₀ w = cls₀ w₀ ∧ ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L ∧ ∀ k, (Θ (cls w₀)).1 k ∈ L) ∧
        ∀ (g : G) (y : S), (∀ k, (g • y : S).1 k ∈ L) ↔ ∀ k, y.1 k ∈ L) ∧
      -- (5)
      ((Challenge.IsRegular fun _ : S => κ) → IsRegularBothWays Θ)
```

In `Fields/FieldsWithGroup.lean`:

```lean
theorem fields_with_group (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty)
    (hG : ∀ (g : G) k, Challenge.IsRegular fun y : S => (g • y : S).1 k)
    (hκS : Challenge.IsRegular fun _ : S => κ) (hr : ∀ g, FixesHyperplane (A g) → ∀ y : S, g • y ≠ y) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsRegularBothWays Θ ∧ (∀ y, Θ (cls (W y)) = y) ∧ (∀ a k, Challenge.IsRegular fun y => (W y).1 a k) ∧
      (∀ g y a, A g ((W y).1 a) = (W (g • y)).1 ((s g : Equiv.Perm V) a)) ∧
      ∀ g (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
```

Differences and notes:

- Reader: `theorem_F` SAME. Its clause (iv) says more: it is for each linear map that has all vectors `(1, w_a)` as eigenvectors, with any eigenvalues (`NamesDetermine`), and not only for projective maps.
- Reader: `fields_with_group` STRONGER than the case of (c) with `J` empty: the hypothesis that `κ` is algebraic is not there, and the realizations with regular coordinates are the ones that the group moves.
- `theorem_4_3_print` is the printed form, with Mathlib, the definitions of `Challenge.lean` and four more definitions in `PrintedStatements.lean`. It was written after the reading and has no reading of its own. It has the text of `theorem_F` with two changes: the hypothesis $\Phi_{hj}=\Phi_j$ of Theorem D is there, and clause (iv) is `VertexFixingIsIdentity`, as in `Theorem_D_printed`. Lean derives it from `theorem_F`.
- The number `κ` is $\kappa_1$, a real algebraic number, and $K$ is `IntermediateField.adjoin ℚ {κ}`. The finite subgroup of $GL_d(K)$ is a finite group with an injective homomorphism `A` into the linear bijections of $\mathbb R^d$ whose matrices have entries in $K$. `IsLinearReflection` and `FixesHyperplane` are the word "reflection" of Section 4.3; no inner product is used.
- In (a), "regular in the coordinates of the realization" is `IsRegularInRealization`: one quotient of two polynomials with rational coefficients, whose denominator has no zero. The coordinates of `W(y)` are regular functions of the point $(y,\kappa_1)$, not of $y$ alone.
- In (b), $K(y)\subseteq L$ is: `κ` and all coordinates of $y$ are in `L`. The class is that of a realization `w₀`, and $y=\Theta([w_0])$. $K(gy)=K(y)$ is: for each `L`, the coordinates of $gy$ are in `L` if and only if those of $y$ are.
- The remark after the theorem that the group must act by regular maps in (c) has no Lean statement.
- The Lean proof finds the invariant polytope in another way than the print (`Fields/InvariantPolytope.lean`): its vertices are the images of the first unit vector under explicit reflections. The statements do not depend on this.

## Corollary 4.4

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge4$, let $K$ be a real number field, and let $G$ be a finite subgroup of $GL_d(K)$ that contains no reflection. For each $N$ there are a projectively unique $d$-polytope $P$ with more than $N$ vertices and with the least field of realization $K$, and an isomorphism $s\colon G\to\operatorname{Aut}(P)$. Some realization $w$ of $P$ has all its coordinates in $K$, and each $g\in G$ takes the vertex $w_a$ to the vertex $w_{s(g)a}$, for all names $a$.

Status: proved. Lean: `NamelessShapes.Solution.corollary_4_4_print`, `NamelessShapes.Fields.corollary_F1`, `NamelessShapes.Fields.one_point`, `NamelessShapes.Fields.fields_one_point`.

In `PrintedStatements.lean`:

```lean
def HasLeastField {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : Subfield ℝ) : Prop :=
  ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L
def Corollary_4_4_printed : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))), Function.Injective A →
    (∀ g k i, A g (Pi.single k 1) i ∈ K) → (∀ g, ¬ IsLinearReflection (A g)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ HasLeastField v K ∧
      ∃ w : Realization v, (∀ a k, w.1 a k ∈ K) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a)
```

In `PrintedSolution.lean`:

```lean
theorem corollary_4_4_print : Corollary_4_4_printed
```

In `Fields/OnePoint.lean`:

```lean
theorem corollary_F1 (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K]
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ K) (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧
      (∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L) ∧
      ∃ w : Realization v, (∀ a k, w.1 a k ∈ K) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a)
theorem one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧
      (∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L) ∧
      ∃ w : Realization v, (∀ L : Subfield ℝ, κ ∈ L → ∀ a k, w.1 a k ∈ L) ∧ ∀ g a, A g (w.1 a) = w.1 ((s g : Equiv.Perm V) a)
theorem fields_one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
    (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (hA : Function.Injective A) (hK : ∀ g k i, A g (Pi.single k 1) i ∈ IntermediateField.adjoin ℚ {κ})
    (hr : ∀ g, ¬ FixesHyperplane (A g)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ κ ∈ L
```

Differences and notes:

- Reader: `corollary_F1` SAME. `one_point` SAME, for $K=\mathbb Q(\kappa_1)$. `fields_one_point` is a part of `one_point`, without the realization that the group keeps.
- `corollary_4_4_print` is `corollary_F1` in the words of `PrintedStatements.lean`; Lean accepts one for the other after the definitions are unfolded. It was written after the reading and has no reading of its own.
- A real number field is a subfield `K` of `ℝ` of finite degree over `ℚ`. "Projectively unique" is `Subsingleton (ShapeSpace v)`: the space of the classes with names has at most one point, and it is not empty, because `v` is a realization. "The least field of realization $K$" is `HasLeastField v K`.

## Corollary 4.5

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $G$ be a finite group, let $K$ be a real number field, and let $d\ge\max(4,|G|-1)$. For each $N$ there is a projectively unique $d$-polytope with more than $N$ vertices, with an automorphism group isomorphic to $G$ and with the least field of realization $K$.

Status: proved. Lean: `NamelessShapes.Solution.corollary_4_5_print`, `NamelessShapes.Fields.corollary_F2`.

In `PrintedStatements.lean`:

```lean
def Corollary_4_5_printed : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ), max 4 (Nat.card G - 1) ≤ d → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧ HasLeastField v K
```

In `PrintedSolution.lean`:

```lean
theorem corollary_4_5_print : Corollary_4_5_printed
```

In `Fields/EveryGroup.lean`:

```lean
theorem corollary_F2 (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ K] (d : ℕ) (hd : 4 ≤ d) (hG : Nat.card G ≤ d + 1) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty (G ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L
```

Differences and notes:

- Reader: `corollary_F2` SAME. Its hypotheses `4 ≤ d` and `Nat.card G ≤ d + 1` are $d\ge\max(4,|G|-1)$.
- `corollary_4_5_print` has this inequality as printed. It was written after the reading and has no reading of its own. `HasLeastField` is in the entry for Corollary 4.4.
- The example of order five after the corollary has no Lean statement of its own. It is the case $|G|=5$, $d=4$, $K=\mathbb Q$ of the corollary.
- The Lean proof uses the functions on the group modulo the constants in place of the vectors with the sum of coordinates $0$ (`Fields/RationalMatrices.lean`).

## Corollary 4.6

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $r\ge3$, and let $K$ be a real number field. The least dimension of a projectively unique polytope with the least field of realization $K$ whose automorphism group contains $(\mathbb Z/2)^r$ is $r+1$. In dimension $r+1$ there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to $(\mathbb Z/2)^r$.

Status: proved. Lean: `NamelessShapes.Solution.corollary_4_6_print`, `NamelessShapes.Fields.corollary_F3`.

In `PrintedStatements.lean`:

```lean
def Corollary_4_6_printed : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (K : Subfield ℝ) [FiniteDimensional ℚ K],
    IsLeast {d : ℕ | ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ (∃ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ) ∧ HasLeastField v K} (r + 1) ∧
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧ HasLeastField v K
```

In `PrintedSolution.lean`:

```lean
theorem corollary_4_6_print : Corollary_4_6_printed
```

In `Fields/EveryGroup.lean`:

```lean
theorem corollary_F3 (r : ℕ) (hr : 3 ≤ r) (K : Subfield ℝ) [FiniteDimensional ℚ K] :
    IsLeast {d : ℕ | ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ (∃ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L} (r + 1) ∧
    ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) ∧
      ∀ L : Subfield ℝ, (∃ w : Realization v, ∀ a k, w.1 a k ∈ L) ↔ K ≤ L
```

Differences and notes:

- Reader: `corollary_F3` STRONGER than the first sentence of the corollary: it has a second part, on the polytopes of dimension `r + 1` with more than `N` vertices. This second part is the second sentence of the print, so the theorem says the same as the two sentences together.
- `corollary_4_6_print` is `corollary_F3` in the words of `PrintedStatements.lean`; Lean accepts one for the other after the definitions are unfolded. It was written after the reading and has no reading of its own. `HasLeastField` is in the entry for Corollary 4.4.
- $(\mathbb Z/2)^r$ is the group `Fin r → ℤˣ` of the lists of `r` signs. "Contains" is an injective homomorphism. "The least dimension is" is `IsLeast`. The lower bound is Corollary 8.8 (`least_dimension`), which needs no condition on the field.

## Corollary 5.1

Printed text:

> Let $d\ge4$, let $G\subset O(d)$ be a finite group that acts on a non-empty basic set $S$ by basic maps, and suppose (1.1). For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, with $s$, $\Theta$ and $W$ as in Theorem D(i) and (ii), and a vertex $a$ of $P$ with the following property for each subgroup $H\subseteq G$. The automorphisms of $P$ that preserve the set $U_H=\{s(h)a:h\in H\}$ are the elements of $s(H)$, and $\Theta$ induces a homeomorphism of the space of classes modulo these automorphisms onto $S/H$.

Status: proved. Lean: `NamelessShapes.Reflections.distinguished_vertices`, `NamelessShapes.Reflections.subgroup_quotient`, `NamelessShapes.Reflections.orbit_homeo`.

In `DistinguishedVertices.lean`:

```lean
theorem distinguished_vertices (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (h11 : ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (a : V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧ ∀ H : Subgroup G,
        (∀ g : G, (s g : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) a) '' H) = (fun h : G => (s h : Equiv.Perm V) a) '' H ↔ g ∈ H) ∧
        ∃ Ψ : (Quot fun c c' : ShapeSpace v => ∃ σ : Aut v, (σ : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) a) '' H) = (fun h : G => (s h : Equiv.Perm V) a) '' H ∧
            ∃ w w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' ∧ c = cls w ∧ c' = cls w') ≃ₜ OrbitSpace H S, ∀ c, Ψ (Quot.mk _ c) = Quot.mk _ (Θ c)
```

In `ReflectionFreeGroups.lean`:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G]
theorem subgroup_quotient {S : Type} [TopologicalSpace S] [MulAction G S] (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S)
    (E : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) (H : Subgroup G) :
    ∃ Ψ : (Quot fun c c' : ShapeSpace v => ∃ h ∈ H, ∃ w w' : Realization v, IsRenamed (s h : Equiv.Perm V) w w' ∧ c = cls w ∧ c' = cls w') ≃ₜ OrbitSpace H S,
      ∀ c, Ψ (Quot.mk _ c) = Quot.mk _ (Θ c)
theorem orbit_homeo [Finite V] {S : Type} [TopologicalSpace S] [MulAction G S] (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S)
    (E : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) :
    ∃ Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S, ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))
```

Differences and notes:

- Reader: the three theorems together cover the statement.

## Corollary 5.2

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge5$, let $f\colon S\to T$ be a regular map between non-empty basic sets, and let $N$ be a natural number. There are a $d$-polytope $P$ and a $(d-1)$-polytope $Q$, each with more than $N$ vertices and with no automorphism other than $1$, a marked facet $e$ of $P$ of the type of $Q$, and homeomorphisms $\Theta\colon\mathcal M(P)\to S$ and $\Psi\colon\mathcal M(Q)\to T$, regular in both directions, such that in every realization $w$ of $P$ the shape of the facet $e$ is the point $\Psi^{-1}(f(\Theta([w])))$ of $\mathcal M(Q)$. Since $\mathcal M_0(P)=\mathcal M(P)$ and $\mathcal M_0(Q)=\mathcal M(Q)$, the same holds for the shapes without names. For $d\le4$ the statement is false.

Status: proved. Lean: `NamelessShapes.RegularMaps.regular_maps_without_names`.

In `RegularMapsWithoutNames.lean`:

```lean
def IsRegularMap {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : S → T) : Prop := ∀ k, Challenge.IsRegular fun y => (f y).1 k
def IsRegularBothWays {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : ShapeSpace v ≃ₜ S) : Prop :=
  (∀ k, ∃ p q : MvPolynomial (V × Fin d) ℚ, ∀ w : Realization v, aeval (fun a : V × Fin d => w.1 a.1 a.2) q ≠ 0 ∧
      (Θ (cls w)).1 k = aeval (fun a : V × Fin d => w.1 a.1 a.2) p / aeval (fun a : V × Fin d => w.1 a.1 a.2) q) ∧
    ∃ W : S → Realization v, (∀ y, cls (W y) = Θ.symm y) ∧ ∀ a k, Challenge.IsRegular fun y => (W y).1 a k
def HasFaceShape {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) (c : ShapeSpace Q) : Prop :=
  (∃ F : Realization Q, IsMarkedFace F.1 w e) ∧ ∀ F : Realization Q, IsMarkedFace F.1 w e → cls F = c
def HasFaceShape₀ {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) (c : ShapeSpace₀ Q) : Prop :=
  (∃ F : Realization Q, IsMarkedFace F.1 w e) ∧ ∀ F : Realization Q, IsMarkedFace F.1 w e → cls₀ F = c
def EveryRegularMap (d : ℕ) : Prop :=
  ∀ (ν μ : Type) [Finite ν] [Finite μ] (S : Set (ν → ℝ)) (T : Set (μ → ℝ)), IsBasic S → S.Nonempty → IsBasic T → T.Nonempty → ∀ f : S → T, IsRegularMap f → ∀ N : ℕ,
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (r : ℕ) (Q : I → Fin r → ℝ) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S) (Ψ : ShapeSpace Q ≃ₜ T) (Θ₀ : ShapeSpace₀ P ≃ₜ S) (Ψ₀ : ShapeSpace₀ Q ≃ₜ T),
      (r + 1 = d ∧ IsPolytope P ∧ IsPolytope Q ∧ N < Fintype.card V ∧ N < Fintype.card I) ∧ (Aut P = ⊥ ∧ Aut Q = ⊥) ∧ IsFacet P (Set.range e) ∧
      (IsRegularBothWays Θ ∧ IsRegularBothWays Ψ) ∧ (∀ w : Realization P, HasFaceShape Q w.1 e (Ψ.symm (f (Θ (cls w))))) ∧
      (∀ w, Θ₀ (cls₀ w) = Θ (cls w)) ∧ (∀ w, Ψ₀ (cls₀ w) = Ψ (cls w)) ∧ ∀ w : Realization P, HasFaceShape₀ Q w.1 e (Ψ₀.symm (f (Θ₀ (cls₀ w))))
theorem regular_maps_without_names (d : ℕ) : EveryRegularMap d ↔ 5 ≤ d
```

Differences and notes:

- Reader: `regular_maps_without_names` SAME: the equivalence is the claim for `d ≥ 5` together with the last sentence of the print.
- `5 ≤ d` from right to left is the first part of the print; from left to right it is the last sentence, that the statement is false for `d ≤ 4`.
- `Θ` and `Ψ` are regular in both directions: `Θ([w])` is regular in the coordinates of `w`, and some choice of one realization in each class is regular on `S`.
- `HasFaceShape Q w e c` says that the list `e` is a marked face of `w` whose shape is the point `c` of the shape space of `Q`. A fixed list that is a facet of `P` is a facet of each realization of `P`.
- The equality of the spaces with and without names is the equality `Θ₀ (cls₀ w) = Θ (cls w)` for homeomorphisms `Θ₀` and `Θ`, and the same for `Ψ`.
- The print proves the case `d ≤ 4` with a space of two points: the shape space of a polytope of dimension at most 3 is connected. The Lean proof uses the same two points and the library theorem that such a polytope never has a shape space with exactly two points. It has no hypothesis.

## Theorem 6.1

Printed text:

> Let $B$ be a bounded semialgebraic set in $\mathbb R^m$. There are a finite simplicial complex $\mathcal K$ and a homeomorphism from $|\mathcal K|$ onto the closure of $B$ that takes each open simplex into $B$ or into the complement of $B$.

Status: proved. Lean: `NamelessShapes.Triangulation.theorem_6_1`.

In `Triangulation.lean`:

```lean
def Theorem_6_1 : Prop :=
  ∀ (m : ℕ) (B : Set (Fin m → ℝ)), Bornology.IsBounded B → IsRealSemialgebraic B →
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : space K ≃ₜ closure B), IsComplex K ∧
      ∀ F ∈ K, (∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∈ B) ∨ ∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∉ B
theorem theorem_6_1 : Theorem_6_1
```

Definitions used, in `Challenge.lean`:

```lean
def IsComplex {ι : Type} (K : Set (Finset ι)) : Prop :=
  ∀ F ∈ K, F.Nonempty ∧ ∀ F' : Finset ι, F' ⊆ F → F'.Nonempty → F' ∈ K
def space {ι : Type} [Fintype ι] (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∈ F ↔ x i ≠ 0}
def IsRealSemialgebraic {ν : Type} (B : Set (ν → ℝ)) : Prop :=
  ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ A ∈ F, ∃ E P : Finset (MvPolynomial ν ℝ), A = {x | (∀ f ∈ E, eval x f = 0) ∧ ∀ f ∈ P, 0 < eval x f}) ∧ B = ⋃₀ F
```

Differences and notes:

- The paper cites this theorem (Łojasiewicz 1964, Theorem 3) and does not prove it. The Lean proof has two parts. The triangulation of a compact semialgebraic set with finitely many closed semialgebraic subsets is a third-party proof,
  a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers); it is in `Library/ThirdParty/Semialgebraic/`. The step from closed sets to a set `B` that is not closed is in `Triangulation.lean`.
- A finite simplicial complex is an abstract complex on a finite vertex set. The open simplex of `F` is the set of the points of its space with the support `F`. "Semialgebraic" is over `ℝ`.
- The original theorem of Łojasiewicz says more than the printed Theorem 6.1: it treats finitely many sets at the same time, the complex lies in the same space as the set, the homeomorphism is semialgebraic, and it is an analytic
  isomorphism on each open simplex. These claims have no Lean proof here, and the paper does not use them.
- The library has a proposition `PT4.Cor.Lojasiewicz` (in `Library/NamelessSpacesExact/Main.lean`) with a complex in the same space `ℝ^m` as `B`. It is stronger than the printed theorem, and it has no proof here. Part (iv) of
  `NamelessShapes.thm_C` and of `Short4.A.thm_C_short` has it as a hypothesis. `Solution.theorem_A` does not use it.

## Example 6.2

Printed text:

> Not every semialgebraic set is a shape space, with or without names. Let $X$ be an open triangle together with one of its corners. The corner has no compact neighbourhood in $X$. So $X$ is not locally compact, and by Theorem A(iii) it is not homeomorphic to any $\mathcal M_0(P)$. It is not homeomorphic to any $\mathcal M(P)$ either, because basic sets are locally compact.

Status: proved. Lean: `NamelessShapes.Examples.example_6_2`.

In `ExampleNotLocallyCompact.lean`:

```lean
def triangleWithCorner (a b c : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | x = a ∨ ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r + s + t = 1 ∧ x = r • a + s • b + t • c}
def corner (a b c : Fin 2 → ℝ) : triangleWithCorner a b c := ⟨a, Or.inl rfl⟩
def Example_6_2 : Prop :=
  (∀ a b c : Fin 2 → ℝ, AffineIndependent ℝ ![a, b, c] →
    IsRealSemialgebraic (triangleWithCorner a b c) ∧
    (∀ N ∈ 𝓝 (corner a b c), ¬ IsCompact N) ∧
    ¬ LocallyCompactSpace (triangleWithCorner a b c) ∧
    ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v →
      IsEmpty (ShapeSpace₀ v ≃ₜ triangleWithCorner a b c) ∧ IsEmpty (ShapeSpace v ≃ₜ triangleWithCorner a b c)) ∧
  (∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), IsBasic S → LocallyCompactSpace S) ∧
  IsSemialgebraic (triangleWithCorner ![0, 0] ![1, 0] ![0, 1]) ∧ AffineIndependent ℝ ![(![0, 0] : Fin 2 → ℝ), ![1, 0], ![0, 1]]
theorem example_6_2 : Example_6_2
```

Differences and notes:

- The statement is for each open triangle and each choice of the corner: the first corner in the list `a`, `b`, `c` is the corner that belongs to `X`. A triangle is given by three affinely independent points of `ℝ²`.
- The paper does not say over which field `X` is semialgebraic. The Lean statement has it over `ℝ` for each triangle, and over `ℚ` for the triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`.
- That basic sets are locally compact is a clause of the statement.

## Corollary 6.3

Printed text:

> Let $X\subset\mathbb R^n$ be as in Theorem A(i), with the weak inequalities $g_1,\dots,g_k\ge0$, let $d\ge\max(4,k+1)$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism of $\{1,-1\}^k$ onto $\operatorname{Aut}(P)$ and a homeomorphism $\mathcal M_0(P)\cong X$ with this property. The stabilizer of a class with names over the point $x\in X$ consists of the $u\in\{1,-1\}^k$ with $g_j(x)=0$ for all $j$ with $u_j=-1$. Each class with names contains a realization on which its stabilizer acts by isometries.

Status: proved. Lean: `NamelessShapes.Reflections.symmetry_loci_printed`, `NamelessShapes.Reflections.symmetric_iff_fixed`, `NamelessShapes.Reflections.symmetry_loci`.

In `SymmetryLociAll.lean`:

```lean
theorem symmetry_loci_printed (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
    (hX : X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h}) (hn : X.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ w : Realization v,
        (∀ u : Fin k → ℤˣ, (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
        (∀ u : Fin k → ℤˣ, IsProjIso w.1 w.1 (s u : Equiv.Perm V) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
        ∃ w' : Realization v, cls w' = cls w ∧ ∀ u : Fin k → ℤˣ,
          (∃ r : O d, ∀ a, r (point (w'.1 a)) = point (w'.1 ((s u : Equiv.Perm V) a))) ↔ ∀ w₂, IsRenamed (s u : Equiv.Perm V) w w₂ → cls w₂ = cls w
theorem symmetric_iff_fixed {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (σ : Aut v) (w : Realization v) :
    IsProjIso w.1 w.1 σ.1 ↔ ∀ w' : Realization v, IsRenamed σ.1 w w' → cls w' = cls w
```

In `SymmetryLoci.lean`:

```lean
theorem symmetry_loci (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
    (hX : X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h}) (hn : X.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ (w : Realization v) (u : Fin k → ℤˣ), (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ ∀ j, u j ≠ 1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
      ∀ x : X, ∃ w : Realization v, Φ (cls₀ w) = x ∧ ∀ u : Fin k → ℤˣ, (∃ r : O d, ∀ a, r (point (w.1 a)) = point (w.1 ((s u : Equiv.Perm V) a))) ↔ ∀ j, u j ≠ 1 → aeval x.1 (g j) = 0
```

Differences and notes:

- Reader: `symmetric_iff_fixed` SAME as the sentence of Section 1.5 that an automorphism comes from a projective symmetry exactly for the classes that it fixes. `symmetry_loci` WEAKER: missing is that each class, not only one over each point `x`, has a realization on which its stabilizer acts by isometries. `symmetry_loci_printed` has it.
- Reader: `symmetry_loci_printed` SAME. `symmetry_loci` is a weaker form: it gives such a realization in one class over each `x`.
- `symmetric_iff_fixed` is a step: an automorphism is a projective symmetry of `w` if and only if it fixes the class of `w`.

## Text after Corollary 6.3

Printed text:

> So the loci of symmetric shapes can be prescribed. Let $Z\subseteq X$ be the set of zeros of a polynomial $f$ with rational coefficients, where $X$ is a non-empty basic set. We add the inequality $f^2\ge0$. It holds everywhere, so it does not change $X$, but by Corollary 6.3 the symmetric classes are those over its zeros. This gives a $4$-polytope with two automorphisms and $\mathcal M_0(P)\cong X$, whose classes over $Z$ are the symmetric ones. With the inequalities $f_i^2\ge0$ for $k$ polynomials $f_1,\dots,f_k$ we prescribe $k$ loci at the same time, for each dimension $d\ge\max(4,k+1)$. For example, let $X$ be the circle $x_1^2+x_2^2=1$. Take $f=1$, or the product of the polynomials $(x_1-p_1)^2+(x_2-p_2)^2$ for three rational points $p$ of $X$, or $f=0$. Then there are $4$-polytopes with two automorphisms and $\mathcal M_0(P)\cong X$ for which, in this order, no class, exactly three classes, or all classes are symmetric.

Status: proved. Lean: `NamelessShapes.Reflections.prescribed_zero_sets`, `NamelessShapes.Reflections.prescribed_zero_set`, `NamelessShapes.Reflections.circle_examples`.

In `SymmetryLociAll.lean`:

```lean
def symmetricClasses {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Set (ShapeSpace₀ v) := {c | ∃ w : Realization v, cls₀ w = c ∧ ∃ σ ∈ Aut v, σ ≠ 1 ∧ IsProjIso w.1 w.1 σ}
def planeCircle : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}
theorem prescribed_zero_sets (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (X : Set (Fin n → ℝ)) (hX : IsBasic X) (hn : X.Nonempty) (f : Fin k → MvPolynomial (Fin n) ℚ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (w : Realization v) (u : Fin k → ℤˣ), IsProjIso w.1 w.1 (s u : Equiv.Perm V) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (f j) = 0
theorem prescribed_zero_set (d n : ℕ) (hd : 4 ≤ d) (X : Set (Fin n → ℝ)) (hX : IsBasic X) (hn : X.Nonempty) (f : MvPolynomial (Fin n) ℚ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧
      ∀ c, c ∈ symmetricClasses v ↔ aeval (Φ c).1 f = 0
theorem circle_examples (d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ symmetricClasses v = ∅) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ (symmetricClasses v).ncard = 3) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ symmetricClasses v = Set.univ)
```

Differences and notes:

- Reader: `prescribed_zero_sets` SAME as the words "for each dimension `d ≥ max(4, k+1)`".
- Reader: `prescribed_zero_sets` SAME: `k` sets of zeros at the same time. `prescribed_zero_set` STRONGER: one polynomial, for each `d ≥ 4` and more than `N` vertices. `circle_examples` STRONGER in the same way: no class, exactly three classes, or all classes. It does not name the polynomials of the text; `prescribed_zero_set` gives them.

## Example 6.4

Printed text:

> The dimension of the space is no obstacle in dimension $4$. A closed ball of any dimension is given by the one inequality $1-\sum x_i^2\ge0$. So for each $n\ge0$ it is homeomorphic to $\mathcal M_0(P)$ for a $4$-polytope $P$.

Status: proved. Lean: `NamelessShapes.Reflections.closed_ball`.

In `ReflectionFreeGroups.lean`:

```lean
theorem closed_ball (n d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
```

Differences and notes:

- Reader: STRONGER: each `d ≥ 4` and more than `N` vertices.

## Example 6.5

Printed text:

> Let the group with two elements act on the sphere $S^n\subset\mathbb R^{n+1}$ by $x\mapsto-x$. Theorem C gives a $4$-polytope $P$ with exactly two automorphisms for which $\mathcal M(P)$ is homeomorphic to $S^n$ and $\mathcal M_0(P)$ to the real projective space of dimension $n$. The other automorphism acts on $S^n$ by $x\mapsto-x$, which has no fixed point. Hence no class with names is symmetric here, and the map $\mathcal M(P)\to\mathcal M_0(P)$ that forgets the names is a double covering.

Status: proved. Lean: `NamelessShapes.Reflections.sphere_double_covering`, `NamelessShapes.Reflections.free_covering`.

In `SphereCovering.lean`:

```lean
theorem sphere_double_covering (n d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧
      ∃ (Θ : ShapeSpace v ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (Θ₀ : ShapeSpace₀ v ≃ₜ Quot fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => y = x ∨ (y : EuclideanSpace ℝ (Fin (n + 1))) = -x),
        (∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
        (∀ σ ∈ Aut v, σ ≠ 1 → ∀ w w' : Realization v, IsRenamed σ w w' → (Θ (cls w') : EuclideanSpace ℝ (Fin (n + 1))) = -Θ (cls w)) ∧
        (∀ σ ∈ Aut v, σ ≠ 1 → ∀ w : Realization v, ¬ IsProjIso w.1 w.1 σ) ∧
        ∃ p : ShapeSpace v → ShapeSpace₀ v, (∀ w, p (cls w) = cls₀ w) ∧ IsCoveringMap p ∧ ∀ c, Nat.card (p ⁻¹' {c}) = 2
theorem free_covering {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] [Finite G] {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [MulAction G S]
    (cs : ∀ g : G, Continuous fun y : S => g • y) (free : ∀ (g : G) (y : S), g • y = y → g = 1) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S)
    (h : ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) :
    ∃ p : ShapeSpace v → ShapeSpace₀ v, (∀ w, p (cls w) = cls₀ w) ∧ IsCoveringMap p ∧ ∀ c, Nat.card (p ⁻¹' {c}) = Nat.card G
```

Differences and notes:

- Reader: `free_covering` STRONGER than the last sentence: each free action of a finite group on a locally compact Hausdorff space gives a covering with `|G|` sheets.
- Reader: `sphere_double_covering` SAME, with the double covering; it holds for each `d ≥ 4` and with more than `N` vertices. `free_covering` is its step for each free action.

## Theorem 6.6

Printed text:

> Let a finite group $A$ act on a basic set $S$ by basic maps. The orbits of the points whose stabilizers have odd order form an open subset of $S/A$, and this subset is homeomorphic to a basic set.

Status: proved. Lean: `NamelessShapes.Reflections.odd_part_basic`.

In `OddStabilizers.lean`:

```lean
variable {A ν : Type} [Group A] [Finite A] [Finite ν] {S : Set (ν → ℝ)} [MulAction A S]
theorem odd_part_basic (hA : ∀ g : A, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) :
    IsOpen {c : MulAction.orbitRel.Quotient A S | ∀ y : S, Quotient.mk _ y = c → Odd (Nat.card (MulAction.stabilizer A y))} ∧
    ∃ (κ : Type) (_ : Fintype κ) (R : Set (κ → ℝ)), PT4.G.Basic R ∧ Nonempty ({c : MulAction.orbitRel.Quotient A S | ∀ y : S, Quotient.mk _ y = c → Odd (Nat.card (MulAction.stabilizer A y))} ≃ₜ R)
```

Differences and notes:

- Reader: covered. The set can be empty, in the text and in Lean.

## Corollary 6.7

Printed text:

> Let $P$ be a polytope of any dimension.
>
> **(i)** The images in $\mathcal M_0(P)$ of the classes in $\mathcal M(P)$ whose stabilizers in $\operatorname{Aut}(P)$ have odd order form an open subset of $\mathcal M_0(P)$ that is homeomorphic to a basic set.
>
> **(ii)** If the order of $\operatorname{Aut}(P)$ is odd, then for each $e\ge4$ there is an $e$-polytope $P'$ such that $\mathcal M(P')$ and $\mathcal M_0(P')$ are homeomorphic to $\mathcal M_0(P)$.

Status: proved. Lean: `NamelessShapes.Reflections.odd_part_shape`, `NamelessShapes.Reflections.odd_group`.

In `OddStabilizers.lean`:

```lean
theorem odd_part_shape {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) :
    IsOpen {c : Cls0 v | ∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w)))} ∧
    ∃ (κ : Type) (_ : Fintype κ) (R : Set (κ → ℝ)), PT4.G.Basic R ∧ Nonempty ({c : Cls0 v | ∀ w, cl0 w = c → Odd (Nat.card (MulAction.stabilizer (combAut v) (cl w)))} ≃ₜ R)
theorem odd_group {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) (ho : Odd (Nat.card (Aut v))) (e : ℕ) (he : 4 ≤ e) :
    ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin e → ℝ), Challenge.IsPolytope v' ∧ Nonempty (ShapeSpace v' ≃ₜ ShapeSpace₀ v) ∧ Nonempty (ShapeSpace₀ v' ≃ₜ ShapeSpace₀ v)
```

Differences and notes:

- Reader: `odd_part_shape` SAME as part (i): the stabilizers of the classes over one point are conjugate, so "all classes over the point" and "one class over the point" say the same.
- Reader: covered. `odd_part_shape` is (i) and `odd_group` is (ii).
- The set in `odd_part_shape` has the classes without names for which every class with names over it has a stabilizer of odd order. The classes with names over one class without names form one orbit of `Aut(P)`, so their stabilizers are conjugate, and this is the printed set.

## Example 7.1

Printed text:

> The simplest case is the interval $[0,1]$, or $[0,1)$. By Theorem B it is the shape space of no polytope with names. The proof of Theorem A(i) shows how it occurs without names. Write $[0,1)$ as $\{x:x\ge0,\ x<1\}$. The space with names is the parabola arc $\{(x,z):z^2=x,\ x<1\}$, an open interval. The group with two elements acts by $z\mapsto-z$. The polytope has exactly two automorphisms. For $d=4$ the matrix $\rho=\mathrm{diag}(-1,-1,1,1)$, by which this proof represents the group, takes the chosen realization $W(x,z)$ to $W(x,-z)$, and the vertices are permuted by the second automorphism. For $z\ne0$ these are two classes with names and one class without names. For $z=0$ the realization $W(0,0)$ has the symmetry $\rho$. The end point $0$ of $[0,1)$ is thus the class of a symmetric polytope.
>
> The closed interval occurs in the same way (Figure 15). Write $[-1,1]$ as $\{x:1-x^2\ge0\}$. The space with names is the circle $x^2+z^2=1$, and both end points are classes of symmetric polytopes. The group with two elements can also act on the circle by $(x,z)\mapsto(-x,-z)$. By Theorem C this action occurs too. Then the space without names is again a circle, and no realization has a projective symmetry that moves a vertex.
>
> Two kinds of reflections must be kept apart. The map $(x,z)\mapsto(x,-z)$ is a reflection of the *space of shapes*. The matrix $\rho$, which acts on the *polytopes*, is a rotation of $\mathbb R^4$ and not a reflection. Condition (1.1) and Theorem E are about reflections of the second kind only.
>
> Caption of Figure 15: A circle becomes an interval. Theorem A(i) with the inequality $1-x^2\ge0$ gives a $4$-polytope with exactly two automorphisms, $1$ and $-1$. Its shape space with names is a circle (left). The second automorphism exchanges the upper half (solid) and the lower half (dashed), as the double arrows show. It fixes two classes, the black points on the dotted axis. So the shape space without names is a closed interval (right), and its end points are the classes with a symmetric realization.
> 

Status: proved. Lean: `NamelessShapes.Examples.example_7_1`, `NamelessShapes.Examples.closed_interval`, `NamelessShapes.Examples.closed_interval_in_the_same_way`, `NamelessShapes.Examples.antipodal_circle`.

In `ExampleInterval.lean`:

```lean
def arc : Set (Fin 2 → ℝ) := {y | y 1 ^ 2 = y 0 ∧ y 0 < 1}
def flip (y : arc) : arc := ⟨![y.1 0, -y.1 1], by
  have h := y.2
  exact ⟨by simpa using h.1, by simpa using h.2⟩⟩
def vertexPoint : arc := ⟨![0, 0], by simp [arc]⟩
structure IsIntervalPolytope {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ arc) (Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1) (W : arc → Realization v) : Prop where
  /-- The polytope has exactly two automorphisms, the identity and `σ`. -/
  ne_one : σ ≠ 1
  automorphisms : ∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  /-- `W y` is in the class of `y` and depends continuously on `y`. -/
  continuous : Continuous W
  inClass : ∀ y, Θ (cls (W y)) = y
  /-- The second automorphism acts on the space with names by `z ↦ -z`. -/
  action : ∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = flip (Θ (cls w))
  /-- To forget the names is the map `(x, z) ↦ x`. -/
  forget : ∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0
  /-- `diag(-1, -1, 1, 1)` takes the vertex `a` of `W(x, z)` to the vertex `σ a` of `W(x, -z)`. -/
  matrix : ∀ (y : arc) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (flip y)).1 (σ a) k
  /-- For `z ≠ 0` the realizations `W(x, z)` and `W(x, -z)` are in two classes with names and in one class without names, and this class without names consists of these two classes. -/
  two_classes : ∀ y : arc, y.1 1 ≠ 0 → cls (W y) ≠ cls (W (flip y)) ∧ cls₀ (W y) = cls₀ (W (flip y)) ∧
    ∀ w : Realization v, cls₀ w = cls₀ (W y) ↔ cls w = cls (W y) ∨ cls w = cls (W (flip y))
  /-- `diag(-1, -1, 1, 1)` is a symmetry of `W(0, 0)`. -/
  symmetric : ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W vertexPoint).1 a k = (W vertexPoint).1 (σ a) k
  /-- The end point `0` of `[0, 1)` is the class of `W(0, 0)`. -/
  endPoint : (Θ₀ (cls₀ (W vertexPoint)) : ℝ) = 0
def Example_7_1 : Prop :=
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Icc (0 : ℝ) 1) ∧ IsEmpty (ShapeSpace v ≃ₜ Ico (0 : ℝ) 1)) ∧
  (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Icc (0 : ℝ) 1)) ∧
  IsBasic arc ∧ Nonempty (arc ≃ₜ Ioo (-1 : ℝ) 1) ∧ {x : ℝ | 0 ≤ x ∧ x < 1} = Ico 0 1 ∧
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ arc) (Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1) (W : arc → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ IsIntervalPolytope v σ Θ Θ₀ W
theorem example_7_1 : Example_7_1
```

In `CircleExample.lean`:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}
def upsideDown (y : circle) : circle := ⟨![y.1 0, -y.1 1], by have := circle_eq y; show y.1 0 ^ 2 + (-y.1 1) ^ 2 = 1; rw [neg_sq]; exact this⟩
def antipode (y : circle) : circle := ⟨![-y.1 0, -y.1 1], by have := circle_eq y; show (-y.1 0) ^ 2 + (-y.1 1) ^ 2 = 1; rw [neg_sq, neg_sq]; exact this⟩
def endPoint (u : ℤˣ) : circle := ⟨![((u : ℤ) : ℝ), 0], by show ((u : ℤ) : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1; rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩
theorem closed_interval : {x : ℝ | 0 ≤ 1 - x ^ 2} = Icc (-1) 1 ∧ ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle) (Θ₀ : ShapeSpace₀ v ≃ₜ Icc (-1 : ℝ) 1) (W : circle → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Continuous W ∧ (∀ y, Θ (cls (W y)) = y) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = upsideDown (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → (cls w' = cls w ↔ Θ (cls w) = endPoint 1 ∨ Θ (cls w) = endPoint (-1))) ∧
    (∀ w : Realization v, (∃ τ : Equiv.Perm V, τ ≠ 1 ∧ IsProjIso w.1 w.1 τ) ↔ Θ (cls w) = endPoint 1 ∨ Θ (cls w) = endPoint (-1)) ∧
    ∀ u : ℤˣ, (Θ₀ (cls₀ (W (endPoint u))) : ℝ) = ((u : ℤ) : ℝ) ∧ ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W (endPoint u)).1 a k = (W (endPoint u)).1 (σ a) k
theorem antipodal_circle (d : ℕ) (hd : 4 ≤ d) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle) (Θ₀ : ShapeSpace₀ v ≃ₜ circle),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = antipode (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w)).1 = ![(Θ (cls w)).1 0 ^ 2 - (Θ (cls w)).1 1 ^ 2, 2 * (Θ (cls w)).1 0 * (Θ (cls w)).1 1]) ∧
    ∀ (w : Realization v) (τ : Equiv.Perm V), IsProjIso w.1 w.1 τ → ∀ a, τ a = a
```

In `ClosedIntervalSameWay.lean`:

```lean
theorem closed_interval_in_the_same_way (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle)
    (Θ₀ : ShapeSpace₀ v ≃ₜ Icc (-1 : ℝ) 1) (W : circle → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Continuous W ∧ (∀ y, Θ (cls (W y)) = y) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = upsideDown (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0) ∧
    (∀ (y : circle) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (upsideDown y)).1 (σ a) k) ∧
    (∀ y : circle, y.1 1 ≠ 0 → cls (W y) ≠ cls (W (upsideDown y)) ∧ cls₀ (W y) = cls₀ (W (upsideDown y)) ∧
      ∀ w : Realization v, cls₀ w = cls₀ (W y) ↔ cls w = cls (W y) ∨ cls w = cls (W (upsideDown y))) ∧
    ∀ u : ℤˣ, (Θ₀ (cls₀ (W (endPoint u))) : ℝ) = ((u : ℤ) : ℝ) ∧
      ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W (endPoint u)).1 a k = (W (endPoint u)).1 (σ a) k
```

Differences and notes:

- `example_7_1` is the first paragraph. The second paragraph and Figure 15 are the two theorems of `CircleExample.lean` and the theorem of `ClosedIntervalSameWay.lean`. The third paragraph explains the two kinds of reflections and has no theorem.
- Reader: `closed_interval` SAME as the first three sentences of the second paragraph and the caption of Figure 15. That `ρ` takes `W(x, z)` to `W(x, -z)` is stated at the two end points only; the text says "in the same way" there, and the next theorem has it at each point.
- Reader: `closed_interval_in_the_same_way` SAME as the second paragraph up to "both end points are classes of symmetric polytopes": one polytope has exactly two automorphisms, `ρ` takes `W(x, z)` to `W(x, -z)` for each point of the circle, and for `z ≠ 0` these are two classes with names and one class without names. It has more than `N` vertices for each `N`, which the print does not say.
- Reader: `antipodal_circle` STRONGER than the last three sentences: each `d ≥ 4`, more than `N` vertices, and the map that forgets the names is `(x, z) ↦ (x² - z², 2xz)`.
- "The shape space of no polytope with names" is stated for polytopes of each dimension.
- That `[0,1]` occurs without names is stated for `d = 4`. The paper does not name the dimension.
- For each `N` one `4`-polytope with more than `N` vertices has all the properties of `IsIntervalPolytope`. The matrix of the paper is for `d = 4`.
- A point of the arc is a function `y` on `{0, 1}` with `x = y 0` and `z = y 1`.
- The sentence that the proof of Theorem A (i) shows how the interval occurs is not a mathematical claim. The construction is the last part of the statement.

## Theorem 8.1

Printed text:

> Let $P$, $T$, $w$ and $s$ be as in Theorem E, and let the component of $[w]$ in $\mathcal M(P)$ be compact. Then one of the following holds.
>
> **(i)** There is a facet $A$ with $s(A)\ne A$ such that each vertex is in $A$ or in $s(A)$, and $s$ preserves every facet other than $A$ and $s(A)$.
>
> **(ii)** There is a vertex $a$ with $s(a)\ne a$ such that each facet contains $a$ or $s(a)$, and $s$ fixes every vertex other than $a$ and $s(a)$.
>
> In both cases $s$ fixes each class in each compact component of $\mathcal M(P)$.

Status: proved. Lean: `NamelessShapes.Reflections.theorem_E_sharp`.

In `ReflectionsCompact.lean`:

```lean
theorem theorem_E_sharp (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      ((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ ∧ ∀ Z, PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) ∨
        ∃ a, s a ≠ a ∧ (∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b) ∧
      ∀ w' w'' : Real v, IsCompact (connectedComponent (cl w')) → IsRenamed s w' w'' → cl w'' = cl w')
```

Differences and notes:

- Reader: covered; the theorem contains Theorem E. `combAut v` is the group of the automorphisms, and `cl w` is the class of `w`.

## Corollary 8.2

Printed text:

> Let $S$ be compact, and let $P$, $s$, $\Theta$, $W$ have the properties (i) and (ii) of Theorem D, for a finite group $G\subset O(d)$ that acts on $S$. A reflection in $G$ that fixes one point of $S$ fixes all points of $S$.

Status: proved. Lean: `NamelessShapes.Reflections.reflection_acts_trivially`.

In `ReflectionsCompact.lean`:

```lean
theorem reflection_acts_trivially {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (hv : IsPolytope v) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → Real v) (H : IsEquivariant ρ v s Θ W) (g : G) (hg : IsReflection (ρ g)) (y₀ : S) (h₀ : g • y₀ = y₀) (y : S) : g • y = y
```

Differences and notes:

- Reader: STRONGER: `S` is any compact space, and `G` need not be finite. `IsEquivariant ρ v s Θ W` is the pair of the properties (i) and (ii) of Theorem D.

## Corollary 8.3

Printed text:

> Let $d\ge4$, and let a finite group $G\subset O(d)$ act faithfully by basic maps on a non-empty compact basic set $S$. There are $P$, $s$, $\Theta$ and $W$ with the properties (i) and (ii) of Theorem D if and only if (1.1) holds.

Status: proved. Lean: `NamelessShapes.Reflections.compact_condition`.

In `ReflectionFreeGroups.lean`:

```lean
theorem compact_condition (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (hK : IsCompact S) (hf : ∀ g : G, (∀ y : S, g • y = y) → g = 1) :
    (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) ↔
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsPolytope v ∧ IsEquivariant ρ v s Θ W
```

Differences and notes:

- Reader: SAME. The hypothesis `hf` says that the action is faithful, and the left side of the equivalence is (1.1).

## Corollary 8.4

Printed text:

> Let $d\ge3$, and let $P$ be a $d$-polytope for which $\mathcal M(P)$ is compact. Then no realization of $P$ is mapped to itself by all signed permutations of the coordinates.

Status: proved. Lean: `NamelessShapes.Reflections.no_signed_permutations`, `NamelessShapes.Reflections.cube_not_compact`.

In `SignedPermutations.lean`:

```lean
theorem no_signed_permutations {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (hK : CompactSpace (ShapeSpace v)) (w : Realization v) : ¬ SignedPermutationsKeep w.1
theorem cube_not_compact {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Realization v) (hK : IsCompact (connectedComponent (cls w))) {c : ℝ} (c0 : 0 < c)
    (hR : Set.range w.1 = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)} ∨ Set.range w.1 = {x | ∀ i, x i = c ∨ x i = -c}) : False
```

Differences and notes:

- Reader: `no_signed_permutations` SAME. `SignedPermutationsKeep` is defined in `CrossPolytopeOrCube.lean`.
- `cube_not_compact` is the step for the cross-polytope and the cube, for a class in a compact component.

## Lemma 8.5

Printed text:

> Let $w$ be a realization of a $d$-polytope $P$, and let $\Gamma\subseteq\operatorname{Aut}(P)$ be isomorphic to $(\mathbb Z/2)^m$ and fix the class $[w]\in\mathcal M(P)$. Then there is a realization $w'\sim w$ on which each $\gamma\in\Gamma$ acts by a change of signs: for each $\gamma$ there is a diagonal matrix $\chi(\gamma)$ with entries $\pm1$ and $w'_{\gamma a}=\chi(\gamma)w'_a$ for all names $a$. The map $\chi$ is an injective homomorphism. In particular $m\le d$.

Status: proved. Lean: `NamelessShapes.Reflections.diagonal_lemma`.

In `DiagonalLemma.lean`:

```lean
theorem diagonal_lemma {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Realization v) {m : ℕ} (φ : (Fin m → ℤˣ) →* Equiv.Perm V) (inj : Function.Injective φ) (hφ : ∀ u, IsProjIso w.1 w.1 (φ u)) :
    (∀ u, φ u ∈ Aut v) ∧
    (∃ (w' : Realization v) (χ : (Fin m → ℤˣ) →* (Fin d → ℤˣ)), cls w' = cls w ∧ Function.Injective χ ∧ ∀ u a i, w'.1 (φ u a) i = ((χ u i : ℤ) : ℝ) * w'.1 a i) ∧ m ≤ d
```

Differences and notes:

- Reader: SAME, with the last sentence on `χ`. That the group fixes the class is written as: each `φ u` is a projective map of `w` to itself. By `symmetric_iff_fixed` this is the same.

## Theorem 8.6

Printed text:

> Let $d\ge3$, let $P$ be a $d$-polytope, and let $\Gamma\subseteq\operatorname{Aut}(P)$ be isomorphic to $(\mathbb Z/2)^d$. Then $\Gamma$ fixes no class that lies in a compact component of $\mathcal M(P)$.

Status: proved. Lean: `NamelessShapes.Reflections.rank_bound`.

In `RankBound.lean`:

```lean
variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
theorem rank_bound (hd : 3 ≤ d) (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) (φ : (Fin d → ℤˣ) →* Equiv.Perm V) (hφ : Function.Injective φ)
    (h : ∀ u, IsProjIso w.1 w.1 (φ u)) : False
```

Differences and notes:

- Reader: SAME. The hypothesis `h` says that the group fixes the class of `w`.

## Corollary 8.7

Printed text:

> Let $d\ge3$, and let a $d$-polytope $P$ have a finite and odd number of classes with names. Then $\operatorname{Aut}(P)$ has no subgroup isomorphic to $(\mathbb Z/2)^d$.

Status: proved. Lean: `NamelessShapes.Reflections.odd_classes`.

In `RankBound.lean`:

```lean
variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
theorem odd_classes (hd : 3 ≤ d) (hv : IsPolytope v) [Finite (Cls v)] (ho : Odd (Nat.card (Cls v))) (φ : (Fin d → ℤˣ) →* combAut v) : ¬ Function.Injective φ
```

Differences and notes:

- Reader: SAME.

## Corollary 8.8

Printed text:

> Let $r\ge3$. The least dimension of a projectively unique polytope whose automorphism group contains $(\mathbb Z/2)^r$ is $r+1$. In dimension $r+1$ there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to $(\mathbb Z/2)^r$.

Status: proved. Lean: `NamelessShapes.Reflections.least_dimension`.

In `RankBound.lean`:

```lean
theorem least_dimension (r : ℕ) (hr : 3 ≤ r) :
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), Challenge.IsPolytope v → Subsingleton (ShapeSpace v) → ∀ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ → r + 1 ≤ d) ∧
      ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ Challenge.IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v)
```

Differences and notes:

- Reader: SAME. A projectively unique polytope is one with one class: `Subsingleton (ShapeSpace v)`.

## Theorem 8.9

Printed text:

> Let $P$ be a $4$-polytope, and let an affine reflection take the set of the vertices of a realization $w$ of $P$ onto itself. If the component of $[w]$ in $\mathcal M(P)$ is compact, then $P$ is projectively unique, and $P$ has at most nine vertices. The product of two triangles shows that nine is attained.

Status: proved. Lean: `AuditExtra.Solution.Theorem_8_9`, `NamelessShapes.Reflections.mirror_compact_four`, `NamelessShapes.Reflections.nine_attained`.

In `AuditExtra/Challenge.lean`, proved in `AuditExtra/Solution.lean`:

```lean
def IsProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop := ∃ c : ShapeSpace v, ∀ c' : ShapeSpace v, c' = c
def planeProduct {I J : Type} (p : I → Fin 2 → ℝ) (q : J → Fin 2 → ℝ) : I × J → Fin 4 → ℝ :=
  fun x => ![p x.1 0, p x.1 1, q x.2 0, q x.2 1]
def HasMirrorInCompactComponent {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∃ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)),
    IsAffineReflection T ∧ T '' Set.range w.1 = Set.range w.1 ∧ IsCompact (connectedComponent (cls w))
def Theorem_8_9 : Prop :=
  (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ), IsPolytope v → HasMirrorInCompactComponent v → IsProjectivelyUnique v ∧ Nat.card V ≤ 9) ∧
  (∀ p q : Fin 3 → Fin 2 → ℝ, IsPolytope p → IsPolytope q →
    IsPolytope (planeProduct p q) ∧ Nat.card (Fin 3 × Fin 3) = 9 ∧ HasMirrorInCompactComponent (planeProduct p q))
```

In `MirrorDimensionFour.lean`:

```lean
def tri : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
def triTri (p : Fin 3 × Fin 3) : Fin 4 → ℝ := ![tri p.1 0, tri p.1 1, tri p.2 0, tri p.2 1]
theorem mirror_compact_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : IsPolytope v) (w : Realization v) (T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) (hK : IsCompact (connectedComponent (cls w))) :
    ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ Fintype.card V ≤ 9
theorem nine_attained : IsPolytope triTri ∧ Fintype.card (Fin 3 × Fin 3) = 9 ∧ ProjectivelyUnique triTri ∧ Nat.card (ShapeSpace triTri) = 1 ∧
    ∃ T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), IsAffineReflection T ∧ T '' Set.range triTri = Set.range triTri
```

Differences and notes:

- `AuditExtra.Solution.Theorem_8_9` has the whole printed statement. Two AI readers compared it with the print, without its proof: MATCH and MATCH (`Readings/main-statements/`, item I011). Its last clause is for the product of every two triangles.
- `mirror_compact_four` and `nine_attained` are the two theorems from which it is proved. `nine_attained` is about one triangle; an affine map carries it to all pairs of triangles.
- The introduction prints this theorem too, without a number and in the same words ("mirrors").
- Reader: `mirror_compact_four` SAME as the first two sentences, `nine_attained` SAME as the last one.
- "Projectively unique" is stated in both senses of the paper: each isomorphism of the face lattice to that of a polytope comes from a projective map, and the shape space with names has one point.
- `triTri` is the product of the triangle `(0,0), (1,0), (0,1)` with itself. All triangles are affinely equivalent.
- The Lean proof is not the printed one: it uses escaping paths of the slack matrix (`Library/MirrorCompact/`), and the paper uses the section with the mirror, the theorem of Steinitz and cohomology with compact support.

## Corollary 8.10

Printed text:

> Let a finite group $G\subset O(4)$ act by basic maps, faithfully or not, on a non-empty compact basic set $S$, and let $N\ge9$. There are a $4$-polytope $P$ with more than $N$ vertices and $s$, $\Theta$, $W$ with the properties (i) and (ii) of Theorem D if and only if (1.1) holds.

Status: proved. Lean: `NamelessShapes.Reflections.compact_condition_four`, `NamelessShapes.Reflections.no_reflection_four`.

In `MirrorDimensionFour.lean`:

```lean
theorem compact_condition_four (G : Type) [Group G] [Finite G] (ρ : G →* O 4) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (hK : IsCompact S) (N : ℕ) (hN : 9 ≤ N) :
    (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) ↔
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
        N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W
theorem no_reflection_four {G : Type} [Group G] (ρ : G →* O 4) {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
    (hv : IsPolytope v) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (hN : 9 < Fintype.card V)
    (g : G) (hg : IsReflection (ρ g)) (y : S) : g • y ≠ y
```

Differences and notes:

- Reader: `compact_condition_four` SAME. The left side of the equivalence is (1.1). The action need not be faithful, so there is no hypothesis on it.
- Reader: `no_reflection_four` STRONGER than the "only if" half: `S` is any compact space, `G` need not be finite, and the homomorphism to `O(4)` need not be injective.

## Theorem 8.11

Printed text:

> Let $d\ge5$, let $S$ be a non-empty basic set, let $\rho\in O(d)$ be a reflection, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices whose automorphisms are exactly $1$ and one element $s\ne1$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$ and realizations $W(y)$ in the class $\Theta^{-1}(y)$, continuous in $y\in S$, such that $$\rho(W(y)_a)=W(y)_{s(a)}\qquad\text{for all }y\in S\text{ and all names }a.$$ In particular $s$ fixes each class in $\mathcal M(P)$. For $d=4$, compact $S$ and $N\ge9$ there are no such $P$, $s$, $\Theta$ and $W$.

Status: proved. Lean: `NamelessShapes.Reflections.mirror_fixes_shapes`, `NamelessShapes.Reflections.mirror_fixes_shapes_not_four`.

In `MirrorFixesShapes.lean`:

```lean
theorem mirror_fixes_shapes (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (hn : S.Nonempty) (r : O d) (hr : IsReflection r) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧ Continuous W ∧ (∀ y, cls (W y) = Θ.symm y) ∧
      (∀ y a, r (point ((W y).1 a)) = point ((W y).1 (s a))) ∧ ∀ w w' : Realization v, IsRenamed s w w' → cls w' = cls w
theorem mirror_fixes_shapes_not_four (S : Type) [TopologicalSpace S] [CompactSpace S] [Nonempty S] (N : ℕ) (hN : 9 ≤ N) :
    ¬ ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : Equiv.Perm V) (r : O 4) (_ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsReflection r ∧ ∀ y a, r (point ((W y).1 a)) = point ((W y).1 (s a))
```

Differences and notes:

- Reader: `mirror_fixes_shapes` SAME as the theorem without its last sentence. The last clause says that `s` fixes each class.
- Reader: `mirror_fixes_shapes_not_four` STRONGER than the last sentence: `S` is any non-empty compact space, and nothing is assumed on the automorphisms, on the classes of the `W(y)` or on the continuity of `W`.
- The proof is the printed one with another family `F(y)`: the paper moves some vertices of a cyclic polytope, and the file takes wedges over a polygon. The steps on the wedge are in `MirrorWedge.lean`.

## Corollary 8.12

Printed text:

> Let $d\ge5$, let $\rho\in O(d)$ be a reflection, and let $N$ be a natural number.
>
> (a) Let the group $\{1,\rho\}$ act trivially on a non-empty basic set $S$. There are a $d$-polytope $P$ with more than $N$ vertices and $s$, $\Theta$, $W$ with the properties (i) and (ii) of Theorem D, although (1.1) does not hold.
>
> (b) There is a projectively unique $d$-polytope with more than $N$ vertices that has exactly two automorphisms and that $\rho$ maps to itself.
>
> A projectively unique $4$-polytope that an affine reflection maps to itself has at most nine vertices.

Status: proved. Lean: `NamelessShapes.Reflections.mirror_trivial_action`, `NamelessShapes.Reflections.mirror_unique`, `NamelessShapes.Reflections.mirror_unique_four`.

In `MirrorFixesShapes.lean`:

```lean
theorem mirror_trivial_action (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (hn : S.Nonempty) (N : ℕ) [MulAction ℤˣ S] (ht : ∀ (g : ℤˣ) (y : S), g • y = y)
    (ρ : ℤˣ →* O d) (hρ : IsReflection (ρ (-1))) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W
theorem mirror_unique (d : ℕ) (hd : 5 ≤ d) (r : O d) (hr : IsReflection r) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧
      s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧ ∀ a, r (point (v a)) = point (v (s a))
theorem mirror_unique_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) (T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range v = Set.range v) : Fintype.card V ≤ 9
```

Differences and notes:

- Reader: all three SAME, as (a), (b) and the last sentence.
- (a): the group `{1, ρ}` is written as `ℤˣ = {1, -1}` with a homomorphism to `O(d)` that takes `-1` to the reflection. That (1.1) does not hold is no clause of its own: the action is trivial and `S` is not empty, so the reflection fixes a point.
- In the last sentence the affine reflection may be oblique. "Maps the polytope to itself" is stated for the set of the vertices.

## Theorem 8.13

Printed text:

> Let $P$ be a $d$-polytope, $d\ge1$, let $T$ be an affine reflection that takes the set of vertices of a realization $w$ of $P$ onto itself, and let $s\in\operatorname{Aut}(P)$ be the automorphism with $T(w_a)=w_{s(a)}$. Then (i) or (ii) of Theorem 8.1 holds for $s$, or there is a homeomorphism $c$ from $\mathbb R$ onto a closed subset of $\mathcal M(P)$ with $$c(0)=[w],\qquad s\,c(t)=c(-t)\quad\text{for all }t\in\mathbb R .$$

Status: proved. Lean: `NamelessShapes.Reflections.reversed_line`.

In `ReversedLine.lean`:

```lean
def IsExchange {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) : Prop :=
  (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ ∧ ∀ Z, IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) ∨
    ∃ a, s a ≠ a ∧ (∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b
theorem reversed_line (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsExchange v s ∨
      ∃ c : ℝ → ShapeSpace v, Topology.IsClosedEmbedding c ∧ c 0 = cls w ∧ ∀ t (x x' : Realization v), cls x = c t → IsRenamed s x x' → cls x' = c (-t))
```

Differences and notes:

- Reader: SAME. `IsExchange v s` is "(i) or (ii) of Theorem 8.1", and a homeomorphism onto a closed subset is `Topology.IsClosedEmbedding`. `x` and `x'` are realizations with `[x] = c(t)` and `x' = s x`, so the last clause is `s c(t) = c(-t)`.
- Lean also states that `s` is the only permutation with `T(w_a) = w_(s(a))` and that it is an automorphism. `d ≥ 1` is no hypothesis, because it follows from the existence of `T`.
- The Lean proof is not the printed one: it moves slack matrices and gives one closed embedding of the product of the set of the fixed classes and `ℝ` (`PT4.Fl.nTop`); the paper uses the ratios of cycles.

## Corollary 8.14

Printed text:

> Let a finite group $G\subset O(d)$ act on $S$, let a reflection $g\in G$ fix a point $y$ of $S$, and let $P$, $s$, $\Theta$, $W$ have the properties (i) and (ii) of Theorem D. Then (i) or (ii) of Theorem 8.1 holds for $s(g)$, or there is a homeomorphism $c$ from $\mathbb R$ onto a closed subset of $S$ with $c(0)=y$ and $g\,c(t)=c(-t)$ for all $t$. In the last case $y$ is the only point of $c(\mathbb R)$ that $g$ fixes.

Status: proved. Lean: `NamelessShapes.Reflections.reversed_line_equivariant`.

In `ReversedLine.lean`:

```lean
theorem reversed_line_equivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (hv : IsPolytope v) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (g : G) (hg : IsReflection (ρ g)) (y : S) (hy : g • y = y) :
    IsExchange v (s g : Equiv.Perm V) ∨ ∃ c : ℝ → S, Topology.IsClosedEmbedding c ∧ c 0 = y ∧ (∀ t, g • c t = c (-t)) ∧ ∀ t, g • c t = c t → c t = y
```

Differences and notes:

- Reader: SAME. The hypotheses are more general: `S` is any topological space, `G` need not be finite, and `ρ` need not be injective. The last clause is the sentence on the only fixed point.

## Corollary 8.15

Printed text:

> Let $n\ge3$, let a finite group $G$ act on a compact space $S$, and let $\theta\colon G\to\mathrm{Dih}(n)$ be a homomorphism. Let $P$ be a $4$-polytope with more than nine vertices, $s\colon G\to\operatorname{Aut}(P)$ an isomorphism and $\Theta\colon\mathcal M(P)\to S$ a homeomorphism with $\Theta(s(g)c)=g\,\Theta(c)$. Let $e=(e_k)_{k\in\mathbb Z/n}$ be a list of vertices of $P$ with $s(g)e_k=e_{\theta(g)k}$ that in every realization $w$ is a marked face with the shape $p(\Theta[w])$, for convex $n$-gons $p(y)$, $y\in S$, with the vertices $p(y)_k$ in cyclic order.
>
> Exactly two facets $A$ and $B$ of $P$ contain $e$. Let $\chi(g)=-1$ if $s(g)$ exchanges $A$ and $B$, and $\chi(g)=1$ if not. Then $\chi\colon G\to\{1,-1\}$ is a homomorphism, $(\theta,\chi)$ is injective, and for each $g\ne1$ that fixes a point of $S$
>
> (a) $\theta(g)\ne1$, and
>
> (b) if $\theta(g)$ is a reflection of the $n$-gon, then $\chi(g)=-1$.
>
> In particular, an automorphism other than $1$ that fixes a class moves some vertex of the marked polygon.

Status: proved. Lean: `NamelessShapes.KeptPolygon.kept_polygon`.

In `KeptPolygon.lean`:

```lean
def dact (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun g := match g with
    | .r i => Equiv.addRight i
    | .sr i => (Equiv.neg _).trans (Equiv.addRight (-i))
  map_one' := Equiv.ext fun k => add_zero k
  map_mul' g h := by
    ext1 k
    rcases g with i | i <;> rcases h with j | j <;> simp <;> ring
def IsPolygon (n : ℕ) (F : ZMod n → Fin 2 → ℝ) : Prop := NamelessShapes.Challenge.IsPolytope F ∧ ∀ k, NamelessShapes.Challenge.IsFace F {k, k + 1}
theorem kept_polygon {G : Type} [Group G] {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hF : ∀ y, IsPolygon n (p y)) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : NamelessShapes.Challenge.IsPolytope v) (hV : 9 < Fintype.card V)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (heq : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w))
    (e : ZMod n → V) (hth : ∀ g k, (s g : Equiv.Perm V) (e k) = e (dact n (th g) k)) (hm : ∀ w : Realization v, IsMarkedFace (p (Θ (cls w))) w.1 e) :
    ∃ χ : G →* ℤˣ,
      (∃ A B, A ≠ B ∧ (∀ F, (NamelessShapes.Challenge.IsFacet v F ∧ Set.range e ⊆ F) ↔ (F = A ∨ F = B)) ∧
        ∀ g, (χ g = 1 ∧ (s g : Equiv.Perm V) '' A = A ∧ (s g : Equiv.Perm V) '' B = B) ∨ (χ g = -1 ∧ (s g : Equiv.Perm V) '' A = B ∧ (s g : Equiv.Perm V) '' B = A)) ∧
      Function.Injective (fun g => (th g, χ g)) ∧
      ∀ g, g ≠ 1 → ∀ y : S, g • y = y → th g ≠ 1 ∧ ∀ i, th g = .sr i → χ g = -1
```

Differences and notes:

- Reader: SAME. That `G` is finite follows from the isomorphism with `Aut(P)`, and that it acts by continuous maps follows from the equation for `Θ`, so neither is a hypothesis.
- `Dih(n)` is `DihedralGroup n` of Mathlib, and `dact` is its action on the names: `r i` is `k ↦ k + i`, and the reflection `sr i` is `k ↦ -k - i`.
- The last printed sentence has no clause of its own. It is the clause `th g ≠ 1`, because the vertices `e_k` are different and `n ≥ 3`.

## Theorem 8.16

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $n\ge3$, let a finite group $G$ act by basic maps on a non-empty basic set $S$, and let $\theta\colon G\to\mathrm{Dih}(n)$ be a homomorphism. For $y\in S$ let $p(y)$ be a convex $n$-gon in the plane with the vertices $p_k(y)$, $k\in\mathbb Z/n$, in cyclic order. Suppose that $y\mapsto(p_k(y))_{k\in\mathbb Z/n}$ is a basic map from $S$ to $\mathbb R^{2n}$ and that for all $g\in G$ and $y\in S$ a projective map takes $p(y)$ to $p(gy)$ and each vertex $p_k(y)$ to $p_{\theta(g)k}(gy)$. Consider the following two conditions.
>
> (a) For each $N$ there are a $4$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$ with $\Theta(s(g)c)=g\,\Theta(c)$, and a list $e=(e_k)_{k\in\mathbb Z/n}$ of vertices of $P$ with $s(g)e_k=e_{\theta(g)k}$, such that in every realization $w$ of $P$ the list $e$ is a marked face with the shape $p(\Theta([w]))$.
>
> (b) There is a homomorphism $\chi\colon G\to\{1,-1\}$ such that $(\theta,\chi)$ is injective and such that each $g\ne1$ that fixes a point of $S$ has the following two properties: $\theta(g)\ne1$; and if $\theta(g)$ is a reflection of the $n$-gon, then $\chi(g)=-1$.
>
> Then (b) implies (a). If $S$ is compact, the two conditions are equivalent, and it is enough to have (a) for one $N\ge9$.

Status: proved. Lean: `NamelessShapes.KeptExact.kept_if`, `NamelessShapes.KeptExact.kept_iff`.

In `KeptExact.lean`:

```lean
def PreservedPolygon {G : Type} [Group G] (S : Type) [TopologicalSpace S] [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n) (p : S → ZMod n → Fin 2 → ℝ) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (e : ZMod n → V),
    N < Fintype.card V ∧ NamelessShapes.Challenge.IsPolytope v ∧ (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
      (∀ g k, (s g : Equiv.Perm V) (e k) = e (dact n (th g) k)) ∧ ∀ w : Realization v, IsMarkedFace (p (Θ (cls w))) w.1 e
def Condition {G : Type} [Group G] (S : Type) [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n) : Prop :=
  ∃ χ : G →* ℤˣ, Function.Injective (fun g => (th g, χ g)) ∧ ∀ g, g ≠ 1 → ∀ y : S, g • y = y → th g ≠ 1 ∧ ∀ i, th g = .sr i → χ g = -1
theorem kept_if {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hS : IsBasic S) (ne : S.Nonempty) (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (q : ZMod n × Fin 2) => p y q.1 q.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g)))
    (cd : Condition (G := G) S th) (N : ℕ) : PreservedPolygon (G := G) S th p N
theorem kept_iff {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hS : IsBasic S) (ne : S.Nonempty) (cS : IsCompact S) (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (q : ZMod n × Fin 2) => p y q.1 q.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g))) :
    ((∀ N, PreservedPolygon (G := G) S th p N) ↔ Condition (G := G) S th) ∧ ((∃ N, 9 ≤ N ∧ PreservedPolygon (G := G) S th p N) ↔ Condition (G := G) S th)
```

Differences and notes:

- Reader: `kept_if` SAME, `kept_iff` SAME. `kept_if` is the clause "(b) implies (a)", for each `N` and for `S` compact or not; `kept_iff` has the two clauses for compact `S`.
- `PreservedPolygon S th p N` is condition (a) for one number `N`, and `Condition S th` is condition (b).
- `IsPolygon` and `dact` are those of Corollary 8.15: the points are the vertices of a convex polygon and each set `{k, k+1}` is an edge; the reflections of the `n`-gon are the elements `sr i`.
- The hypothesis `hS` is printed; the Lean proof does not use it.
- The Lean proof takes other weights than the print. The sentences after the proof (the exchange of the two facets and the example with two elements) have no theorem of their own.

## Lemma 8.17

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $p(y)$, $y\in S$, be as in Theorem 8.16. There are convex $n$-gons $q(y)$ with the vertices $q_k(y)\in\mathbb R^2$, $k\in\mathbb Z/n$, whose coordinates are basic maps on $S$, such that $q(y)$ is projectively equivalent to $p(y)$, vertex by vertex, and
> $$
> q_{\theta(g)k}(gy)=t(\theta(g))\,q_k(y)\qquad(g\in G,\ k\in\mathbb Z/n,\ y\in S).
> $$

Status: proved. Lean: `NamelessShapes.KeptExact.normal_form`.

In `KeptLemmas.lean`:

```lean
noncomputable def regPoint (n : ℕ) (k : ZMod n) : Fin 2 → ℝ := ![Real.cos (2 * Real.pi * k.val / n), Real.sin (2 * Real.pi * k.val / n)]
theorem normal_form {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (a : ZMod n × Fin 2) => p y a.1 a.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g))) :
    ∃ (t : DihedralGroup n → Matrix.orthogonalGroup (Fin 2) ℝ) (q : S → ZMod n → Fin 2 → ℝ), (∀ σ k, (t σ).1 *ᵥ regPoint n k = regPoint n (dact n σ k)) ∧
      IsBasicMap (fun (y : S) (a : ZMod n × Fin 2) => q y a.1 a.2) ∧ (∀ y, IsPolygon n (q y)) ∧ (∀ y, NamelessShapes.Challenge.IsProjIso (p y) (q y) (Equiv.refl _)) ∧
      ∀ (g : G) k y, q (g • y) (dact n (th g) k) = (t (th g)).1 *ᵥ q y k
```

Differences and notes:

- Reader: `normal_form` STRONGER: `S` is any subset of `ℝ^ν` on which the group acts by basic maps; it need not be a basic set, and it can be empty. The rest agrees.
- `regPoint n k` is the point `u_k = (cos 2πk/n, sin 2πk/n)`, and `t` is the map `σ ↦ t(σ) ∈ O(2)` with `t(σ) u_k = u_(σk)`; both are defined in the text before the lemma.
- "As in Theorem 8.16" are the hypotheses `hG`, `hn`, `hp`, `hF`, `eqv`. That `S` is a basic set and not empty is not needed.
- `IsProjIso (p y) (q y) (Equiv.refl _)` says "projectively equivalent, vertex by vertex". All coordinates of `q` together are one basic map.

## Lemma 8.18

Printed text (from a longer edition that is not public; the paper does not have this statement):

> There is a $G$-carrier $X_y$ over $S$ with vertices $e_k$, $k\in\mathbb Z/n$, outside $V_0$ such that $ge_k=e_{\theta(g)k}$ and $(X_y)_{e_k}=(q_k(y),0,0)$, and with two facets $A$ and $B$ such that $A\cap B=\{e_k:k\in\mathbb Z/n\}$.

Status: proved. Lean: `NamelessShapes.KeptExact.carrier_of_polygons`, `NamelessShapes.KeptExact.alpha_apply`.

In `KeptCarrier.lean`:

```lean
noncomputable def tt : DihedralGroup n × ℤˣ → Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
  | (.r i, e) => BM (cu i) (-su i) (su i) (cu i) (sa e) (sb e)
  | (.sr i, e) => BM (cu i) (-su i) (-su i) (-cu i) (sa e) (sb e)
noncomputable def rho : DihedralGroup n × ℤˣ →* Matrix.orthogonalGroup (Fin (3 + 1)) ℝ where
  toFun w := ⟨tt w, tt_orth w⟩
  map_one' := Subtype.ext tt_one
  map_mul' w w' := Subtype.ext (tt_mul w w')
```

In `KeptLemmas.lean`:

```lean
noncomputable def turnM : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℝ
  | .r i => !![cu i, -su i; su i, cu i]
  | .sr i => !![cu i, -su i; -su i, -cu i]
theorem alpha_apply {n : ℕ} [NeZero n] (σ : DihedralGroup n) (e : ℤˣ) (x : Fin 2 → ℝ) (a b : ℝ) :
    ((rho (σ, e)).1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ ![x 0, x 1, a, b] = ![(turnM σ *ᵥ x) 0, (turnM σ *ᵥ x) 1, if e = 1 then a else b, if e = 1 then b else a]
theorem carrier_of_polygons {G ν : Type} [Group G] [Finite G] {S : Set (ν → ℝ)} [MulAction G S] {n : ℕ} [NeZero n] (hn : 3 ≤ n) (th : G →* DihedralGroup n) (ch : G →* ℤˣ) (hi : Function.Injective fun g => (th g, ch g))
    (q : S → ZMod n → Fin 2 → ℝ) (hq : ∀ y, IsPolygon n (q y)) (rq : ∀ k i, NamelessShapes.Challenge.IsRegular fun y => q y k i) (eq : ∀ (g : G) k y, q (g • y) (dact n (th g) k) = turnM (th g) *ᵥ q y k) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin 4 → ℝ) (V0 : Set V) (e : ZMod n → V) (A B : Set V),
      GCarrier (isoM (rho.comp (th.prod ch))) S pm X V0 ∧ Function.Injective e ∧ (∀ k, e k ∉ V0) ∧ (∀ g k, pm g (e k) = e (dact n (th g) k)) ∧ (∀ y k, X y (e k) = ![q y k 0, q y k 1, 0, 0]) ∧
      (∀ y, NamelessShapes.Challenge.IsFacet (X y) A ∧ NamelessShapes.Challenge.IsFacet (X y) B) ∧ A ∩ B = Set.range e
```

Differences and notes:

- Reader: `carrier_of_polygons` STRONGER: `S` is any subset of `ℝ^ν` with any action of the group, and of condition (b) only the clause that `(θ, χ)` is injective is used. `alpha_apply` SAME as the display before the lemma that defines `α(g)`.
- The polygons `q(y)` are those of the text at this place: convex, with regular coordinates and with the equation of Lemma 8.17. `GCarrier` is the word "G-carrier", with the clauses (P1) to (P3) and (G1) to (G4), as in Lemma 3.4.
- The group acts on `ℝ⁴` by `α(g)`: `alpha_apply` writes out `rho (θ(g), χ(g))`, which is `t(θ(g))` on the first two coordinates and keeps or exchanges the last two. `turnM σ` is the matrix of `t(σ)` (`turnM_u`, `turnM_orth`).
- Of condition (b) only the clause that `(θ, χ)` is injective is needed here. That no reflection of the group fixes a point of `S` is `kept_nofix` in `KeptCarrier.lean`.
- `S` is any set of points on which the coordinates of `q` are regular; the text has a closed set there.

## Theorem 8.19

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $P$ be a $d$-polytope, $d\ge1$, and let $s\in\operatorname{Aut}(P)$ be the automorphism by which an affine reflection permutes the vertices of some realization of $P$. Suppose that neither (i) nor (ii) of Theorem 8.1 holds for $s$. Let $\mathcal M(P)^s$ be the set of the classes that $s$ fixes. There is a homeomorphism $F$ from $\mathcal M(P)^s\times\mathbb R$ onto a closed subset of $\mathcal M(P)$ with
> $$
> F(c,0)=c,\qquad s\,F(c,t)=F(c,-t)\qquad(c\in\mathcal M(P)^s,\ t\in\mathbb R).
> $$

Status: proved. Lean: `NamelessShapes.Reflections.reversed_lines_fixed`.

In `ReversedLinesFixedShapes.lean`:

```lean
def FixedShapes {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) : Set (ShapeSpace v) :=
  {c | ∀ x x' : Realization v, cls x = c → IsRenamed s x x' → cls x' = c}
theorem reversed_lines_fixed (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (s : Equiv.Perm V) (hs : ∀ a, T (w.1 a) = w.1 (s a)) (hE : ¬ IsExchange v s) :
    s ∈ Aut v ∧ ∃ F : FixedShapes v s × ℝ → ShapeSpace v, Topology.IsClosedEmbedding F ∧ (∀ c, F (c, 0) = c.1) ∧
      ∀ c t (x x' : Realization v), cls x = F (c, t) → IsRenamed s x x' → cls x' = F (c, -t)
```

Differences and notes:

- Reader: `reversed_lines_fixed` SAME.
- The remark after the theorem has no Lean statement. It says that, for the map $F$ of the printed proof, the line $t\mapsto F([w],t)$ through the class of the given realization is the line $[w^{e^t}]$ of the proof of Theorem 8.13, up to the sign of $t$. The Lean theorem says that there is a map $F$ with the printed properties; it does not describe the map. The remark is not a part of the numbered statement.
- `w` is the realization and `T` the affine reflection of the first sentence. That `s` is an automorphism is a part of the conclusion. `IsExchange v s` is "(i) or (ii) of Theorem 8.1", as in Theorem 8.13.
- `FixedShapes v s` is the set of the classes that `s` fixes, with the topology of a subspace. A homeomorphism onto a closed subset is `Topology.IsClosedEmbedding`.
- `d ≥ 1` is no hypothesis: it follows, because there is an affine reflection.
- The last clause is "s F(c,t) = F(c,-t)": if `x` is a realization with the class `F (c, t)` and `x'` is `x` with the names changed by `s`, then the class of `x'` is `F (c, -t)`.

## A sentence after Theorem E

Printed text:

> In Section 8 we prove Theorem E and show by the group of the cube that (1.1) cannot be dropped in any dimension $d\ge4$.

Status: proved. Lean: `NamelessShapes.condition_needed`; in `Challenge.lean`: `Condition_needed`.

In `Challenge.lean`:

```lean
def Condition_needed : Prop := ∀ d : ℕ, 4 ≤ d → ¬ StatementD d False
```

In `Statements.lean`:

```lean
variable {V : Type} {d : ℕ}
theorem condition_needed {d : ℕ} (hd : 4 ≤ d) : ¬ GroupFacesNoRef d
```

Differences and notes:

- Reader: `condition_needed` and `Solution.condition_is_needed` STRONGER: already the theorem with regular coordinates and without property (iv) is false without (1.1), for each `d ≥ 4`.
- The Lean theorem says so for each `d ≥ 4`, with the example of the paper: all signed permutations and a space of one point.

## Text after Corollary 1.3

Printed text:

> For $k=1$ this gives projectively unique polytopes. For example, let $G$ be the group of the $12$ rotations of a regular tetrahedron, acting on $\mathbb R^3\times\mathbb R$. There are infinitely many projectively unique $4$-polytopes whose automorphisms are exactly these $12$ maps.

Status: proved. Lean: `NamelessShapes.Remarks.tetrahedral_infinitely_many`, `NamelessShapes.Remarks.tetRot_card`, `NamelessShapes.Remarks.unique_of_card_one`.

In `RemarkTetrahedral.lean`:

```lean
def ProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ), IsPolytope w → ∀ σ : V ≃ W, IsCombIso v w σ → IsProjIso v w σ
theorem unique_of_card_one {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (h : Nat.card (ShapeSpace v) = 1) : ProjectivelyUnique v
def q : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
noncomputable def vtx (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := point ![q i 0, q i 1, q i 2, 0]
noncomputable def axis : EuclideanSpace ℝ (Fin 4) := point ![0, 0, 0, 1]
def tetRot : Subgroup (O 4) where
  carrier := {g | g '' Set.range vtx = Set.range vtx ∧ g axis = axis ∧ LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1}
-- the first field of the subgroup; the other fields are proofs
theorem tetRot_card : Nat.card tetRot = 12
def IsTetrahedral {V : Type} (v : V → Fin 4 → ℝ) : Prop :=
  IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ (∃ s : tetRot ≃* Aut v, ∀ (g : tetRot) (a : V), (g : O 4) (point (v a)) = point (v ((s g : Equiv.Perm V) a))) ∧
    ∀ T : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4), T '' Set.range (fun a => point (v a)) = Set.range (fun a => point (v a)) ↔ ∃ g : tetRot, ∀ x, T x = (g : O 4) x
theorem tetrahedral_infinitely_many : Nat.card tetRot = 12 ∧ ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (v : ∀ n, V n → Fin 4 → ℝ), (∀ n, IsTetrahedral (v n)) ∧
    ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (v m) (v n) σ
```

Differences and notes:

- `unique_of_card_one`: a polytope with one projective class with names is projectively unique. That such polytopes exist is Corollary 1.3 with `k = 1`.
- `tetRot` is the group `G` as a subgroup of `O(4)`, and `tetRot_card` says that it has `12` elements.
- "Infinitely many" is a sequence of polytopes, no two of them with isomorphic face lattices. "Exactly these `12` maps" is meant for one realization: each map of `G` permutes its vertices, and each automorphism comes from exactly one map of `G`.

## Text after Corollary 1.3: infinitely many for each group

Printed text:

> So for groups without reflections Corollary 1.3 adds to [CLS21, Corollary 1.2] that the polytopes can be chosen projectively unique, with as many vertices as we want.

Status: proved. Lean: `NamelessShapes.Remarks.infinitely_many`.

In `InfinitelyManyForEachGroup.lean`:

```lean
def IsUniqueWithGroup {d : ℕ} (G : Subgroup (O d)) {V : Type} (v : V → Fin d → ℝ) : Prop :=
  IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ (∃ s : G ≃* Aut v, ∀ (g : G) (a : V), (g : O d) (point (v a)) = point (v ((s g : Equiv.Perm V) a))) ∧
    ∀ T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), T '' Set.range (fun a => point (v a)) = Set.range (fun a => point (v a)) ↔ ∃ g : G, ∀ x, T x = (g : O d) x
theorem infinitely_many {d : ℕ} (hd : 4 ≤ d) (G : Subgroup (O d)) [Finite G] (hG : ∀ g ∈ G, ¬ IsReflection g) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (v : ∀ n, V n → Fin d → ℝ), (∀ n, IsUniqueWithGroup G (v n)) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (v m) (v n) σ
```

Differences and notes:

- Reader: STRONGER: the isometries in `G` induce the automorphisms, and `G` is the group of all affine symmetries. "Infinitely many" is a sequence of polytopes, no two of them with isomorphic face lattices.
- "With as many vertices as we want" is the theorem `many` in the same file: for each `N` there is such a polytope with more than `N` vertices. The comparison with the cited corollary is not a mathematical claim. `ProjectivelyUnique` is defined in the entry before.

## Text after Theorem E: the two alternatives are polar

Printed text:

> The two alternatives are polar to each other: a facet of $P$ is a vertex of the polar polytope.

Status: proved. Lean: `NamelessShapes.Remarks.alternatives_polar`, `NamelessShapes.Remarks.polar_exists`, `NamelessShapes.Remarks.polar_polytope`.

In `PolarAlternatives.lean`:

```lean
variable {V : Type} [Finite V] {d : ℕ}
def IsPolar (v : V → Fin d → ℝ) (p : Fin d → ℝ) (u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ) : Prop :=
  ∀ A a, ∑ k, u A k * (v a k - p k) ≤ 1 ∧ (∑ k, u A k * (v a k - p k) = 1 ↔ a ∈ A.1)
def FacetCase {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) : Prop := ∃ A, Challenge.IsFacet v A ∧ s '' A ≠ A ∧ ∀ a, a ∈ A ∨ a ∈ s '' A
def VertexCase {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) : Prop := ∃ a, s a ≠ a ∧ ∀ Z, Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z
theorem polar_exists {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} (hp : p ∈ interior (convexHull ℝ (range v))) : ∃! u, IsPolar v p u
theorem polar_polytope {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} {u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ} (hu : IsPolar v p u) :
    Challenge.IsPolytope u ∧ convexHull ℝ (range u) = {y | ∀ x ∈ convexHull ℝ (range v), ∑ k, y k * (x k - p k) ≤ 1} ∧
      ∀ F : Set {A : Set V // Challenge.IsFacet v A}, Challenge.IsFacet u F ↔ ∃ a, F = {A | a ∈ A.1}
theorem alternatives_polar {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} {u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ} (hu : IsPolar v p u) (s : Aut v) :
    ∃! t : Equiv.Perm {A : Set V // Challenge.IsFacet v A}, (∀ A, (t A).1 = (s : Equiv.Perm V) '' A.1) ∧ t ∈ Aut u ∧ (FacetCase v s ↔ VertexCase u t) ∧ (VertexCase v s ↔ FacetCase u t)
```

Differences and notes:

- Reader: `alternatives_polar` STRONGER: it is for each automorphism `s`, not only for one that comes from a reflection. `polar_exists` and `polar_polytope` SAME.
- `FacetCase` is (i) and `VertexCase` is (ii). The polar polytope is taken with respect to an interior point `p`; the text names no point. The facets of `P` are the names of its vertices.

## Text after Theorem E: the cross-polytope and the cube

Printed text:

> The cross-polytope has the property (ii) for the reflections in the coordinate hyperplanes, and the cube has the property (i).

Status: proved. Lean: `NamelessShapes.Remarks.cross_polytope`, `NamelessShapes.Remarks.cube`.

In `CubeAndCrossPolytope.lean`:

```lean
variable {V : Type} [Finite V] {d : ℕ}
noncomputable def mirrorMap (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.id - (2 : ℝ) • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single i 1)
theorem cross_polytope (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c) {w : V → Fin d → ℝ} (inj : Function.Injective w) (hR : range w = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)}) :
    Challenge.IsPolytope w ∧ ∀ i : Fin d, IsAffineReflection (mirrorMap i).toAffineMap ∧ ∃ s : Equiv.Perm V, (∀ a, mirrorMap i (w a) = w (s a)) ∧ s ∈ Aut w ∧ VertexCase w s
theorem cube (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c) {w : V → Fin d → ℝ} (inj : Function.Injective w) (hR : range w = {x | ∀ i, x i = c ∨ x i = -c}) :
    Challenge.IsPolytope w ∧ ∀ i : Fin d, IsAffineReflection (mirrorMap i).toAffineMap ∧ ∃ s : Equiv.Perm V, (∀ a, mirrorMap i (w a) = w (s a)) ∧ s ∈ Aut w ∧ FacetCase w s
```

Differences and notes:

- Reader: SAME, both theorems, for each `d ≥ 1`. The vertices are `±c e_i` and `(±c, …, ±c)` with `c > 0`, and `mirrorMap i` is the reflection in the hyperplane `x_i = 0`.

## Abstract and Section 1.1: shape spaces with names are the basic sets

Printed text:

> With labels one gets, again up to homeomorphism, exactly the non-empty real solution sets of finitely many polynomial equations and strict inequalities with rational coefficients, by earlier work.
>
> The normal form of slack matrices [Dob14, GMTW19] shows that $\mathcal M(P)$ is homeomorphic to a *basic set*, that is, to the set of real solutions of finitely many polynomial equations and strict inequalities with rational coefficients. [...] In [MF] we show the converse, in a strong form: each non-empty basic set is the shape space of a $d$-polytope, for each $d\ge4$ [MF, Theorem A].

Status: proved. Lean: `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets`, `NamelessShapes.PrintedSentences.spaces_with_names`.

In `ShapeSpacesAndBasicSets.lean`:

```lean
theorem shape_spaces_are_basic_sets :
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v →
      ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), IsBasic S ∧ S.Nonempty ∧ Nonempty (ShapeSpace v ≃ₜ S)) ∧
    ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ S)
theorem spaces_with_names (X : Type) [TopologicalSpace X] :
    (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace v)) ↔
      ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)), IsBasic S ∧ S.Nonempty ∧ Nonempty (X ≃ₜ S)
```

Differences and notes:

- Reader: FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 4).
- `shape_spaces_are_basic_sets` has the two halves: each polytope of each dimension has a shape space with names that is homeomorphic to a non-empty basic set; each non-empty basic set occurs for each `d ≥ 4`, with more than `N` vertices for each `N`. `spaces_with_names` is the word "exactly".
- The paper cites both halves. Here they have proofs, because the library contains the theorems of [MF] that the paper uses.

## A sentence of the abstract: actions of finite groups

Printed text:

> Every action of a finite group by polynomial maps with rational coefficients on one of the above solution sets is, up to homeomorphism, the action of the automorphism group of some polytope on its realization space.

Status: proved. Lean: `NamelessShapes.Remarks.polynomial_action`.

In `BasicMaps.lean`:

```lean
def ActsByPolynomials (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G S] : Prop :=
  ∀ g : G, ∃ p : ν → MvPolynomial ν ℚ, ∀ (y : S) i, ((g • y : S) : ν → ℝ) i = aeval (y : ν → ℝ) (p i)
theorem polynomial_action {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hG : ActsByPolynomials G S)
    (d : ℕ) (hd : 4 ≤ d) (hGd : Nat.card G < d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)
```

Differences and notes:

- Reader: `polynomial_action` STRONGER: one polytope for each `d ≥ 4` with `d > |G|` and each `N`.
- The Lean theorem says more: it holds for each `d ≥ 4` with `|G| < d` and for each `N`. The printed sentence says that one polytope exists.
- The "realization space" of the abstract is the shape space with names. "Is, up to homeomorphism, the action" is: there is a homeomorphism from the shape space with names to `S` that takes the action of the group of automorphisms to the action of `G`.

## Text after Theorem A

Printed text:

> If $\dim\mathcal K\le3$, the polytope in (ii) can be taken of dimension $4$.

Status: proved. Lean: `NamelessShapes.Remarks.dimension_four`, `NamelessShapes.Remarks.dimension_four_complex`, `NamelessShapes.Remarks.dimension_four_space`.

In `DimensionFour.lean`:

```lean
variable {ι : Type}
variable [Fintype ι]
theorem dimension_four (K L : Set (Finset ι)) (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) (hne : space K ≠ space L) (h3 : ∀ F ∈ K, F ∉ L → F.card ≤ 4) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ)))
theorem dimension_four_complex (K L : Set (Finset ι)) (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) (hne : space K ≠ space L) (h3 : ∀ F ∈ K, F.card ≤ 3 + 1) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ)))
theorem dimension_four_space (X : Type) [TopologicalSpace X] [Nonempty X] (hX : ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ))))
    (h3 : ∀ f : (Fin 4 → ℝ) → X, ¬ IsEmbedding f) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X)
```

Differences and notes:

- Reader: `dimension_four_complex` SAME as the sentence "If dim K ≤ 3, the polytope in (ii) can be taken of dimension 4". `dimension_four` STRONGER: only the simplices outside `L` need dimension at most `3`. `dimension_four_space` DIFFERENT: its hypothesis is on the space (no embedding of `ℝ⁴`), and the paper does not print this form.
- `dimension_four` reads the dimension on the space: each simplex of `K` that is not in `L` has at most `4` vertices. `K` itself can have a larger dimension. `dimension_four_complex` is the case of a complex `K` of dimension at most `3`.
- `dimension_four_space` is the form for a topological space `X`. Its hypothesis is that `ℝ⁴` has no embedding in `X`. For the spaces `|K| - |L|` this is the same as "dimension at most `3`"; the Lean statement does not contain this fact.
- The file has one more theorem, `dimension_four_shape`. The paper does not print it, so it is not listed.

## Text after Theorem A: finite graphs and closed surfaces

Printed text:

> In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a $4$-polytope. The same holds for every closed surface, because closed surfaces can be triangulated by a theorem of Radó [Rad25, §3].

Status: proved for finite graphs; for closed surfaces proved relative to a cited hypothesis, the theorem of Radó (named hypothesis `rado`). Lean: `NamelessShapes.Remarks.closed_surface` (closed surfaces), `NamelessShapes.Remarks.finite_graph` with `NamelessShapes.Remarks.finite_graph_is_complex` (finite graphs; the case of a complex of dimension at most `1` is also in `NamelessShapes.Triangulation.theorem_A_full`).

In `ClosedSurfaces.lean`:

```lean
structure IsClosedSurface (X : Type) [TopologicalSpace X] : Prop where
  nonempty : Nonempty X
  hausdorff : T2Space X
  compact : CompactSpace X
  plane : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))
def SurfacesAreTriangulable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsClosedSurface X → ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)), IsComplex K ∧ (∀ F ∈ K, F.card ≤ 2 + 1) ∧ Nonempty (X ≃ₜ space K)
theorem closed_surface (rado : SurfacesAreTriangulable) (X : Type) [TopologicalSpace X] (hX : IsClosedSurface X) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X)
```

In `FiniteGraphs.lean`:

```lean
abbrev GraphPieces (V E : Type) : Type := (Σ _ : V, Unit) ⊕ (Σ _ : E, unitInterval)
inductive Glue (s t : E → V) : GraphPieces V E → GraphPieces V E → Prop
  | start (e : E) : Glue s t (.inr ⟨e, 0⟩) (.inl ⟨s e, ()⟩)
  | finish (e : E) : Glue s t (.inr ⟨e, 1⟩) (.inl ⟨t e, ()⟩)
def GraphSpace (s t : E → V) : Type := Quot (Glue s t)
theorem finite_graph_is_complex {V E : Type} [Fintype V] [Fintype E] (s t : E → V) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)), IsComplex K ∧ (∀ F ∈ K, F.card ≤ 1 + 1) ∧ Nonempty (GraphSpace s t ≃ₜ space K)
theorem finite_graph {V E : Type} [Fintype V] [Fintype E] [Nonempty V] (s t : E → V) (N : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (v : V' → Fin 4 → ℝ), N < Fintype.card V' ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ GraphSpace s t)
```

Differences and notes:

- Reader: `SurfacesAreTriangulable` SAME as the cited theorem that closed surfaces can be triangulated. It is a definition, used as a hypothesis, and not a theorem.
- Closed surfaces: `closed_surface` has the published theorem that closed surfaces can be triangulated as the named hypothesis `rado`: a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`. Source: T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3, which the paper cites here; see also A. Hatcher, *The Kirby torus trick for surfaces*, arXiv:1312.3518v3. It has no Lean proof here.
- Reader: `closed_surface` WEAKER than the sentence, only because of this hypothesis. The conclusion is at least the printed one: more than `N` vertices, and the surface can have more than one component.
- Finite graphs: `finite_graph` is the printed sentence for each finite graph with vertices `V`, edges `E` and end points `s e`, `t e` of the edge `e`. Loops, multiple edges, vertices without an edge and more than one component are allowed; "non-empty" means that `V` is not empty. The space of the graph is the quotient of the disjoint union of the vertices and one interval `[0,1]` for each edge, with the quotient topology. The number `N` is not in the print.
- `finite_graph_is_complex`: two new vertices on each edge make the graph a complex of dimension at most `1`. The rest is the case `n = 1`, `L` empty, `d = 4` of part (ii) of `theorem_A_full` (see Theorem A), in the form `dimension_four_complex` of the entry before.
- Reader: `finite_graph` STRONGER: loops and multiple edges are allowed, and the polytope has more than `N` vertices for each `N`. `finite_graph_is_complex` STRONGER: it is for all finite multigraphs; it has no printed statement of its own.

## Caption of Figure 1

Printed text:

> For the $4$-polytope that the proof of Theorem A gives for the star with three legs, the shape space with names is a star with six legs (left). The polytope has one automorphism other than the identity, written $-1$. It exchanges opposite legs, which are drawn in one line style, and fixes only the centre. Hence the shape space without names is a star with three legs (right). The open circles are not in the spaces. By Theorem B the space on the right is the shape space of no polytope with names.

Status: proved. Lean: `NamelessShapes.Figure.figure_one`, `NamelessShapes.Figure.figure_one_of_proof`, `NamelessShapes.Figure.proof_polytope`, `NamelessShapes.Figure.open_circles`, `NamelessShapes.Figure.drawing_opposite`, `NamelessShapes.Figure.graph_star`, `NamelessShapes.Figure.cover_star`, `NamelessShapes.Figure.cover_basic`, `NamelessShapes.Figure.cover_orbits`.

In `FigureOne.lean`:

```lean
def pt {m : ℕ} (k : Fin m) (t : Ico (0 : ℝ) 1) : Star m := Quot.mk _ (k, t)
def centre : Star 6 := pt 0 o
def legs {m n : ℕ} (f : Fin m → Fin n) : Star m → Star n :=
  Quot.map (fun p => (f p.1, p.2)) (by
    rintro p q (rfl | h)
    exacts [Or.inl rfl, Or.inr h])
def opposite : Star 6 → Star 6 := legs fun k => k + 3
def fold : Star 6 → Star 3 := legs ![0, 1, 2, 0, 1, 2]
noncomputable def drawing : Star 6 → ℂ :=
  Quot.lift (fun p => ((p.2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 + p.1.val * (Real.pi / 3) : ℝ) : ℂ) * Complex.I)) (by
    rintro p q (rfl | ⟨h, h'⟩)
    · rfl
    · simp only [h, h', Complex.ofReal_zero, zero_mul])
def graph : Set (Finset (Fin 4)) := {F | F.Nonempty ∧ ∃ i, F ⊆ {0, i}}
def ends : Set (Finset (Fin 4)) := {F | ∃ i, i ≠ 0 ∧ F = {i}}
def σ₂ (x : Fin 4 → ℝ) : ℝ := ∑ F ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ F, x i
def cover : Set (Fin 4 ⊕ Unit → ℝ) :=
  {y | ∑ i, y (.inl i) = 1 ∧ (∀ F : Finset (Fin 4), F.Nonempty → F ∉ graph → ∏ i ∈ F, y (.inl i) = 0) ∧
    0 < ∑ F with F ∈ graph ∧ F ∉ ends, (∏ i ∈ F, y (.inl i)) ^ 2 ∧ y (.inr ()) ^ 2 = σ₂ fun i => y (.inl i)}
abbrev Tripod : Type := (space graph \ space ends : Set (Fin 4 → ℝ))
def proj (y : cover) : Tripod := ⟨fun i => y.1 (.inl i), (mem_tripod _).2 ⟨((mem_cover _).1 y.2).1, ((mem_cover _).1 y.2).2.1⟩⟩
noncomputable def leg (k : Fin 6) (t : Ico (0 : ℝ) 1) : cover :=
  ⟨Sum.elim (edge (c6 k) t) fun _ => (e6 k : ℝ) * √((1 - t) * t), by
    have h := (mem_tripod _).1 (edge_mem _ (c6_ne k) t)
    refine (mem_cover _).2 ⟨h.1, h.2, ?_⟩
    show ((e6 k : ℝ) * √((1 - t) * t)) ^ 2 = edge (c6 k) t 0 * (edge (c6 k) t 1 + edge (c6 k) t 2 + edge (c6 k) t 3)
    have e : (e6 k : ℝ) ^ 2 = 1 := by
      have : ∀ k, e6 k ^ 2 = 1 := by decide
      exact_mod_cast this k
    rw [edge_sum _ (c6_ne k), mul_pow, e, one_mul, Real.sq_sqrt (mul_nonneg (sub_pos.2 t.2.2).le t.2.1)]
    rfl⟩
structure IsProofPolytope {V : Type} (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover) : Prop where
  polytope : IsPolytope v
  action : ∀ w w' : Realization v, IsRenamed (s (-1) : Equiv.Perm V) w w' → Θ (cls w') = turn (Θ (cls w))
structure IsFigureOne {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3) : Prop where
  /-- The polytope has one automorphism other than the identity. -/
  ne_one : σ ≠ 1
  automorphisms : ∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  /-- It exchanges opposite legs. -/
  exchanges : ∀ w w' : Realization v, IsRenamed σ w w' → Θ₆ (cls w') = opposite (Θ₆ (cls w))
  /-- It fixes only the centre. -/
  fixes : ∀ w w' : Realization v, IsRenamed σ w w' → (cls w' = cls w ↔ Θ₆ (cls w) = centre)
  /-- To forget the names is to identify opposite legs. -/
  forget : ∀ w : Realization v, Θ₃ (cls₀ w) = fold (Θ₆ (cls w))
theorem figure_one :
    (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ) ∧
    (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), IsProofPolytope v s Θ →
      ∃ (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3), IsFigureOne v (s (-1) : Equiv.Perm V) Θ₆ Θ₃) ∧
    ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Star 3)
theorem figure_one_of_proof {V : Type} [Finite V] {v : V → Fin 4 → ℝ} {s : ℤˣ ≃* Aut v} {Θ : ShapeSpace v ≃ₜ cover} (h : IsProofPolytope v s Θ) :
    ∃ (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3), IsFigureOne v (s (-1) : Equiv.Perm V) Θ₆ Θ₃
theorem proof_polytope (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ
theorem open_circles {m : ℕ} (k : Fin m) (p : Star m) : ¬ Filter.Tendsto (fun t : Ico (0 : ℝ) 1 => pt k t) (Filter.comap (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) (𝓝 1)) (𝓝 p)
theorem drawing_opposite (p : Star 6) : drawing (opposite p) = -drawing p
theorem graph_star : Nonempty ((space graph \ space ends : Set (Fin 4 → ℝ)) ≃ₜ Star 3)
theorem cover_star : ∃ H : Star 6 ≃ₜ cover, ∀ k t, H (pt k t) = leg k t
theorem cover_basic : IsBasic cover
theorem cover_orbits : ∃ H : OrbitSpace ℤˣ cover ≃ₜ Tripod, ∀ y : cover, H (Quot.mk _ y) = proj y
```

Differences and notes:

- `figure_one` has all mathematical sentences of the caption except the one on the open circles. "The polytope that the proof gives" is each polytope with the data of the proof (`IsProofPolytope`), because the proof makes choices; `proof_polytope` says that there are such polytopes with more than `N` vertices, for each `N`.
- `open_circles` says more than the caption: in a star with any number of legs no leg has a limit at its open end.
- `drawing_opposite` says that "opposite" agrees with the picture. It does not say that the drawing is an embedding.
- `graph_star`, `cover_star`, `cover_basic` and `cover_orbits` are the steps of the printed proofs for this star: the star is `|K| - |L|`, the set of the proof is a basic set and a star with six legs, and to forget the names is to divide by the sign of `z`.
- Sizes and line styles of the drawing have no Lean statement.

## Caption of Figure 16

Printed text:

> One-sided stretching of a pentagon that is symmetric with respect to the dotted line. The part below the line is stretched by the factor $\lambda$. The faces do not change. The edge $C$ is a crossing facet, and $A$, $s(A)$ are a plus and a minus facet. For $\lambda\to\infty$ the classes of the pentagons $w^\lambda$ leave each compact subset of the shape space with names.

Status: proved. Lean: `NamelessShapes.Remarks.pentagon`.

In `PentagonStretching.lean`:

```lean
noncomputable def pent (l : ℝ) : Fin 5 → Fin 2 → ℝ := ![![-1.4, 0], ![-0.5, 0.9], ![1, 0.6], ![1, -0.6 * l], ![-0.5, -0.9 * l]]
noncomputable def flip2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]
def swap5 : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
theorem pentagon : Challenge.IsPolytope (pent 1) ∧
    (IsAffineReflection flip2.toAffineMap ∧ (∀ x, flip2 x = x ↔ x 1 = 0) ∧ (∀ i, flip2 (pent 1 i) = pent 1 (swap5 i)) ∧ swap5 ∈ Aut (pent 1)) ∧
    (Challenge.IsFacet (pent 1) {1, 2} ∧ (∀ i ∈ ({1, 2} : Set (Fin 5)), 0 < pent 1 i 1)) ∧
    (swap5 '' {1, 2} = {3, 4} ∧ Challenge.IsFacet (pent 1) {3, 4} ∧ ∀ i ∈ ({3, 4} : Set (Fin 5)), pent 1 i 1 < 0) ∧
    (Challenge.IsFacet (pent 1) {2, 3} ∧ 0 < pent 1 2 1 ∧ pent 1 3 1 < 0) ∧
    (∀ l i, pent l i = if 0 ≤ pent 1 i 1 then pent 1 i else ![pent 1 i 0, l * pent 1 i 1]) ∧
    ∃ W : Ici (1 : ℝ) → Realization (pent 1), (∀ l, (W l).1 = pent l) ∧ Continuous W ∧ ∀ K : Set (ShapeSpace (pent 1)), IsCompact K → ∃ L : ℝ, ∀ l : Ici (1 : ℝ), L ≤ l → cls (W l) ∉ K
```

Differences and notes:

- Reader: SAME. The points `pent 1` are the vertices in the drawing, `pent l` is `w^λ` with `λ = l`, and `swap5` is `s`. `A` is `{1, 2}`, `s(A)` is `{3, 4}` and `C` is `{2, 3}`.
- "The faces do not change" is the clause that each `pent l` with `l ≥ 1` is a realization of the pentagon with the same names.

## Section 1.3: polynomial maps are basic

Printed text:

> Basic maps are defined in Section 2.2; polynomial maps with rational coefficients are examples.

Status: proved. Lean: `NamelessShapes.Remarks.polynomial_isBasicMap`.

In `BasicMaps.lean`:

```lean
theorem polynomial_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : IsBasic S) (p : μ → MvPolynomial ν ℚ) :
    IsBasicMap fun (y : S) j => aeval (y : ν → ℝ) (p j)
```

Differences and notes:

- A map with polynomial components with rational coefficients on a basic set is a basic map.

## Text after Theorem C

Printed text:

> The action need not be faithful: with the trivial action on a point we get a polytope whose realizations are all projectively equivalent and whose group is $G$.

Status: proved. Lean: `NamelessShapes.Remarks.trivial_action_on_a_point`.

In `BasicMaps.lean`:

```lean
theorem trivial_action_on_a_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (hG : ∃ ρ : G →* O (d - 1), Function.Injective ρ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (G ≃* Aut v) ∧ (∀ w w' : Realization v, IsProjIso w.1 w'.1 (Equiv.refl V)) ∧ ProjectivelyUnique v
```

Differences and notes:

- The Lean theorem says more: it holds for each `N`, and the polytope is unique also for isomorphisms that change the names. `G` is as in Theorem C.

## Section 1.4: the stretching path

Printed text:

> The conclusion of Theorem D can fail if a reflection in $G$ fixes a point $y$ of $S$. By part (ii) of that theorem the realization $W(y)$ would be symmetric with respect to a hyperplane. Such a polytope can be stretched on one side of the hyperplane. The resulting path in $\mathcal M(P)$ leaves every compact set, unless the face lattice satisfies one of the two conditions below.

Status: proved. Lean: `NamelessShapes.Remarks.stretching_path`.

In `StretchingPath.lean`:

```lean
theorem stretching_path {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T) (hs : T '' range w.1 = range w.1) :
    ∃ s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧
      ∃ (b : ℝ) (a : Fin d → ℝ) (W : Ici (1 : ℝ) → Realization v), a ≠ 0 ∧ (∀ x, b + ∑ k, a k * x k = 0 → T x = x) ∧
        (∀ l i, (W l).1 i = if 0 ≤ b + ∑ k, a k * w.1 i k then w.1 i else w.1 i + (((l : ℝ) - 1) / 2) • (w.1 i - T (w.1 i))) ∧
        W ⟨1, le_refl (1 : ℝ)⟩ = w ∧ Continuous W ∧ Continuous (fun l => cls (W l)) ∧
        ((∃ A, Challenge.IsFacet v A ∧ Challenge.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = univ) ∨ (∃ a, s a ≠ a ∧ ∀ Z, Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨
          ∀ K : Set (ShapeSpace v), IsCompact K → ∃ L : ℝ, ∀ l : Ici (1 : ℝ), L ≤ l → cls (W l) ∉ K)
```

Differences and notes:

- Reader: `stretching_path` SAME as this sentence: the path leaves every compact set, or the face lattice satisfies one of the conditions (i) and (ii) of Theorem E.
- The path exists for each polytope. The exception "unless the face lattice satisfies one of the two conditions" is an exception to "leaves every compact set" only.
- The two conditions are (i) and (ii) of Theorem E. "Leaves every compact set" is: for each compact set the path is outside it from some factor on.
- The Lean theorem says more: affine reflections that are not orthogonal are allowed too. The second printed sentence is property (ii) of Theorem D and is not stated again. The first one is `condition_is_needed`.
- `NamelessShapes.Remarks.one_sided_stretching` in `OneSidedStretching.lean` is a step. It says less: it gives no path in the cases (i) and (ii).

## Section 1.5: automorphisms that come from symmetries

Printed text:

> The difference is visible for a single automorphism. It comes from a projective symmetry exactly for the classes that it fixes. These can be all classes, some of them, or none, and Theorem C prescribes which.

Status: proved. Lean: `NamelessShapes.Remarks.comes_from_symmetry_iff`, `NamelessShapes.Remarks.all_some_none`, `NamelessShapes.Remarks.prescribed`.

In `AutomorphismsFromSymmetries.lean`:

```lean
def HasOneSwap (N : ℕ) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) : Prop :=
  N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Nonempty (ShapeSpace v ≃ₜ circle)
theorem comes_from_symmetry_iff {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Aut v) (w : Realization v) :
    IsProjIso w.1 w.1 (σ : Equiv.Perm V) ↔ ∀ w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' → cls w' = cls w
theorem all_some_none (N : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ ∀ w : Realization v, IsProjIso w.1 w.1 σ) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ (∃ w : Realization v, IsProjIso w.1 w.1 σ) ∧ ∃ w : Realization v, ¬ IsProjIso w.1 w.1 σ) ∧
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V), HasOneSwap N v σ ∧ ∀ w : Realization v, ¬ IsProjIso w.1 w.1 σ
theorem prescribed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] {S : Type} [TopologicalSpace S] [MulAction G S] (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S)
    (E : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) (g : G) (w : Realization v) :
    IsProjIso w.1 w.1 (s g : Equiv.Perm V) ↔ g • Θ (cls w) = Θ (cls w)
```

Differences and notes:

- Reader: SAME, all three theorems. `comes_from_symmetry_iff` is the second sentence of the quote. `all_some_none` has three `4`-polytopes, one for each case of the third sentence. In all three the shape space with names is a circle, which the text does not say.
- `prescribed` is the last clause. Its hypotheses on `s` and `Θ` are the conclusion of Theorem C.

## Section 1.7: the group of the signs and the weak inequalities

Printed text:

> The group $\{1,-1\}^k$ embeds in $O(k+1)$ without reflections, and this is the reason for the bound $d\ge k+1$. For (ii) it is therefore important to describe $|\mathcal K|-|\mathcal L|$ by few weak inequalities. [...] So the elementary symmetric functions of higher degree vanish there. Besides the sum, only those of the degrees $2,\dots,\dim\mathcal K+1$ remain. We require that these $\dim\mathcal K$ functions are non-negative. Together with the equations of $|\mathcal K|$, these inequalities can take the place of the conditions $x_i\ge0$.

Status: proved. Lean: `NamelessShapes.Remarks.signs_embed`, `NamelessShapes.Remarks.signs_embed_explicit`, `Short4.A.dg_inj`, `Short4.A.dg_prod`, `Short4.A.sg_noref`, `Short4.A.complex_system`.

In `SignsWithoutReflections.lean`:

```lean
theorem signs_embed (k : ℕ) : ∃ f : (Fin k → ℤˣ) →* O (k + 1), Function.Injective f ∧ ∀ u, ¬ IsReflection (f u)
theorem signs_embed_explicit {k n : ℕ} (h : k + 1 ≤ n) : ∃ f : (Fin k → ℤˣ) →* O n, Function.Injective f ∧ (∀ u, ¬ IsReflection (f u)) ∧
    ∀ u x (i : Fin n), f u x i = (if h : i.1 < k then ((u ⟨i.1, h⟩ : ℤ) : ℝ) else if i.1 = k then ((∏ j, u j : ℤˣ) : ℤ) else 1) * x i
```

In `ShortProofs/WeakSystems.lean`:

```lean
def dg (k n : ℕ) : (Fin k → ℤˣ) →* (Fin n → ℤˣ) where
  toFun u i := if h : i.1 < k then u ⟨i, h⟩ else if i.1 = k then ∏ j, u j else 1
  map_one' := by ext i; by_cases h : i.1 < k <;> by_cases h' : i.1 = k <;> simp [h, h']
  map_mul' u w := by ext i; by_cases h : i.1 < k <;> by_cases h' : i.1 = k <;> simp [h, h', Finset.prod_mul_distrib]
theorem dg_inj {k n : ℕ} (h : k ≤ n) : Function.Injective (dg k n)
theorem dg_prod {k n : ℕ} (h : k + 1 ≤ n) (u : Fin k → ℤˣ) : ∏ i, dg k n u i = 1
theorem sg_noref {n : ℕ} {u : Fin n → ℤˣ} (h : ∏ i, u i = 1) : ¬ IsMirror (PT4.Cor.sg n u)
theorem complex_system {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ) (hK : Cx K) (hL : Cx L) (hdim : ∀ F ∈ K, F.card ≤ n + 1) : Sol (cE K) (cg n) (cP K L) = Sp K \ Sp L
```

Differences and notes:

- Reader: `complex_system` SAME as the sentence that version 1 had in the place of the last four: "The elementary symmetric functions need only $\dim\mathcal K$ of them." `dg_inj`, `dg_prod` and `sg_noref` each WEAKER than the sentence on the embedding: each is one step (the map is injective, the product of its signs is `1`, such a sign change is not a reflection). `signs_embed_explicit` has the whole sentence.
- `signs_embed` is the first clause. `signs_embed_explicit` gives the diagonal map of the proof and each `O(n)` with `n ≥ k + 1`. That this is the reason for the bound is a comment, not a claim.
- `dg_inj` alone says less: it is injective into the lists of signs, not into the isometries. `dg_prod` and `sg_noref` are the clauses that the product of all signs is `1` and that no such map is a reflection.
- `complex_system` is what the last four sentences say together: `|K| - |L|` is given by equations, one strict inequality and `n` weak ones, where `n` bounds the dimension of `K`.

## Section 2.1: the automorphisms act by homeomorphisms

Printed text:

> It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\mathcal M(P)$ by homeomorphisms.

Status: proved. Lean: `NamelessShapes.Remarks.aut_acts_by_homeomorphisms`, `NamelessShapes.Solution.names_equivalence`, `NamelessShapes.Solution.no_names_equivalence`, `NamelessShapes.Solution.exists_renamed`, `NamelessShapes.Solution.equivariant_iff`.

In `SmallClaims.lean`:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
theorem aut_acts_by_homeomorphisms (v : V → Fin d → ℝ) : ∃ (_ : MulAction (Aut v) (Realization v)) (_ : MulAction (Aut v) (ShapeSpace v)),
    (∀ (σ : Aut v) (w : Realization v), IsRenamed (σ : Equiv.Perm V) w (σ • w)) ∧ (∀ (σ : Aut v) (w : Realization v), σ • cls w = cls (σ • w)) ∧
      (∀ σ : Aut v, IsHomeomorph fun w : Realization v => σ • w) ∧ ∀ σ : Aut v, IsHomeomorph fun c : ShapeSpace v => σ • c
```

Differences and notes:

- Reader: four theorems of `Solution.lean` belong to the definitions of Section 2.1. `names_equivalence`, `no_names_equivalence` and `exists_renamed` SAME as the facts that the definitions use: the two relations between realizations are equivalence relations, and an automorphism renames a realization in exactly one way. `equivariant_iff` SAME as property (i) of Theorem D, written in two ways.
- The Lean theorem says more: each automorphism acts on the space of realizations by a homeomorphism too, and `v` is not assumed to be a polytope.

## Section 2.1: the form of a facet

Printed text:

> A *form of a facet* of a polytope is a form that is non-negative on the polytope and $0$ exactly on this facet; it is unique up to a positive factor.

Status: proved. Lean: `NamelessShapes.Remarks.facet_form_unique`.

In `SmallClaims.lean`:

```lean
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
theorem facet_form_unique [Finite V] (hv : IsPolytope v) {Z : Set V} (hZ : IsFacet v Z) {b b' : ℝ} {a a' : Fin d → ℝ} (h : ∀ i, 0 ≤ b + ∑ k, a k * v i k) (hz : Z = {i | b + ∑ k, a k * v i k = 0})
    (h' : ∀ i, 0 ≤ b' + ∑ k, a' k * v i k) (hz' : Z = {i | b' + ∑ k, a' k * v i k = 0}) : ∃ c : ℝ, 0 < c ∧ b' = c * b ∧ ∀ k, a' k = c * a k
```

Differences and notes:

- A form is an affine function `b + ∑ a_k x_k`. "Non-negative" and "`0` exactly on this facet" are said of the vertices. This is the same, because the polytope is their convex hull.

## Section 2.1: the classes without names and the action, in the definitions of `Challenge.lean`

Printed text:

> They are *equivalent without names* if this holds after some bijection of the names, $A\hat w_a=c_a\hat w'_{\beta(a)}$. The sets of classes are $\mathcal M(P)$ and $\mathcal M_0(P)$, both with the quotient topology of $\mathrm{Real}(P)$. [...] It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\mathcal M(P)$ by homeomorphisms.

Status: proved. Lean: `NamelessShapes.DefinitionTies.topology_unlabeled`, `NamelessShapes.DefinitionTies.same_class_unlabeled`, `NamelessShapes.DefinitionTies.clause_is_printed`.

In `DefinitionTies.lean`:

```lean
theorem topology_unlabeled (v : V → Fin d → ℝ) : (inferInstance : TopologicalSpace (ShapeSpace₀ v)) =
    TopologicalSpace.coinduced (cls₀ : Realization v → ShapeSpace₀ v) (TopologicalSpace.induced Subtype.val Pi.topologicalSpace)
theorem same_class_unlabeled {v : V → Fin d → ℝ} (w w' : Realization v) : cls₀ w = cls₀ w' ↔ ∃ σ : V ≃ V, IsProjIso w.1 w'.1 σ
theorem clause_is_printed {v : V → Fin d → ℝ} {G S : Type} [Group G] [MulAction G S] (s : G ≃* PT4.Grp.combAut v) (Θ : ShapeSpace v → S) :
    (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ↔
      ∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c
```

Differences and notes:

- These theorems test the definitions of `Challenge.lean`; they are not claims of the paper.
- Reader: `topology_unlabeled` and `same_class_unlabeled` FAITHFUL (AI reader, did not see the proof; `Readings/definition-ties/READING.md`, verdicts 1 and 2). `clause_is_printed` FAITHFUL ON A SMALLER SCOPE (verdict 3): it fixes the action on the classes as the printed one; it does not say that the action is by homeomorphisms. That is `aut_acts_by_homeomorphisms` in the entry on Section 2.1, second paragraph.
- `topology_unlabeled`: the topology of `ShapeSpace₀ v` is the quotient topology of the subspace topology of the product topology on the lists of points. It is true by the definitions.
- `same_class_unlabeled`: two realizations have the same class without names if and only if they are equivalent without names. So the quotient identifies no further points.
- `clause_is_printed`: the clause of Theorems C and D that is written for realizations is the printed formula $\Theta(s(g)c)=g\,\Theta(c)$ for all classes $c$. It is `equivariant_iff` of `Solution.lean` in the words of `Challenge.lean`. `PT4.Grp.combAut v` and `PT4.G.Cls v` are the library names of `Aut v` and `ShapeSpace v`.

## Section 2.2: regular maps and the square root

Printed text:

> Regular maps are basic. So is $y\mapsto\sqrt y$ on $\{y>0\}$.

Status: proved. Lean: `NamelessShapes.Remarks.regular_isBasicMap`, `NamelessShapes.Remarks.sqrt_isBasicMap`.

In `BasicMaps.lean`:

```lean
def positive : Set (Fin 1 → ℝ) := {y | 0 < y 0}
theorem regular_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : IsBasic S) {f : S → μ → ℝ} (hf : ∀ j, Challenge.IsRegular fun y => f y j) : IsBasicMap f
theorem sqrt_isBasicMap : IsBasicMap fun (y : positive) (_ : Fin 1) => √((y : Fin 1 → ℝ) 0)
```

Differences and notes:

- One theorem for each sentence.

## Section 2.2: the map $e$ in the definition of a basic map

Printed text:

> The map $e$ must record these choices continuously. We need this because we later replace $S$ by such a basic set (Section 3.2). The projection from this basic set to $S$ is then a homeomorphism. Its inverse adds to each point the values of $e$ and $f$; if a choice could jump, this inverse would not be continuous.

Status: proved. Lean: `NamelessShapes.DefinitionTies.graph_homeo`, `NamelessShapes.DefinitionTies.abs_not_basic`.

In `DefinitionTies.lean`:

```lean
theorem graph_homeo {ν μ : Type} {S : Set (ν → ℝ)} {f : S → μ → ℝ} (h : IsBasicMap f) :
    ∃ (κ : Type) (_ : Finite κ) (e : S → κ → ℝ) (B : Set (ν ⊕ (κ ⊕ μ) → ℝ)) (H : S ≃ₜ B), Continuous e ∧ IsBasic B ∧
      (∀ y, (H y).1 = Sum.elim y.1 (Sum.elim (e y) (f y))) ∧ ∀ b : B, (H.symm b).1 = fun i => b.1 (.inl i)
abbrev line : Set (Fin 1 → ℝ) := univ
def absMap (y : line) (_ : Fin 1) : ℝ := |y.1 0|
theorem abs_not_basic : ¬ IsBasicMap absMap
```

Differences and notes:

- These theorems test the definition `IsBasicMap` of `Challenge.lean`.
- Reader: `graph_homeo` FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/definition-ties/READING.md`, verdict 4): it is for some auxiliary map $e$ that the definition allows, not for each one. The example with the square roots and the remark on choices that jump are not in it. `abs_not_basic` was not compared with a text.
- `graph_homeo`: for a basic map $f$ the map $y\mapsto(y,e(y),f(y))$ is a homeomorphism from $S$ onto a basic set, and its inverse is the projection.
- `abs_not_basic`: the function $y\mapsto|y|$ on the line is continuous, but it is not a basic map. This is not a claim of the paper.

## Text after Lemma 2.2

Printed text:

> A regular function $f$ on $S$ becomes the regular function $f\circ\iota^{-1}$ on $\hat S$. Since $\kappa_1$ is a coordinate, each polynomial with coefficients in the field $\mathbb Q(\kappa_1)$ is on $\hat S$ equal to a polynomial with rational coefficients.

Status: proved. Lean: `NamelessShapes.Remarks.model_with_functions`.

In `BasicMaps.lean`:

```lean
theorem model_with_functions {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hG : ActsByBasicMaps G S) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : S ≃ₜ T), IsBasic T ∧ IsClosed T ∧ (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ ((∀ k : ν, Challenge.IsRegular fun x : T => (ι.symm x).1 k) ∧ ∃ j, ∀ x ∈ T, x j = κ₁) ∧
      (∀ f : S → ℝ, Challenge.IsRegular f → Challenge.IsRegular fun x : T => f (ι.symm x)) ∧
      (∀ p : MvPolynomial (Fin n) ℝ, (∀ m, p.coeff m ∈ IntermediateField.adjoin ℚ {κ₁}) → ∃ q : MvPolynomial (Fin n) ℚ, ∀ x ∈ T, eval x p = aeval x q) ∧
      ∀ (g : G) (x : Fin n → ℝ), ∑ i, x ((π g).symm i) ^ 2 = ∑ i, x i ^ 2
```

Differences and notes:

- The theorem states Lemma 2.2 again with the two sentences for the same model. It has one more clause: a permutation of the coordinates does not change the sum of their squares.

## Section 2.4: stars near a good star

Printed text:

> All stars near a good star are good, and so is the image of a good star under a rational linear bijection of $E$, also after its forms $p_i$ are multiplied by positive rational numbers [MF, Proposition A.2(ii)].

Status: proved. Lean: `NamelessShapes.StrongGoodStars.step_4_a_strong`; `MarkedFacets.LargeLayouts.proposition_A_2_ii`, in `Library/LargeLayout/Hosts.lean`.

In `StrongGoodStars.lean`:

```lean
def Serves (r : ℕ) {I : Type} (ε : ℝ) (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∃ f k N0 : ℕ, 1 ≤ f ∧ ∀ N, N0 ≤ N → ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N < Fintype.card U ∧
      ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U), IsLargeLayout (fun φ => ∃ o, φ = .inl o) Z N k f a b s s'
theorem step_4_a_strong {r : ℕ} {I : Type} [Fintype I] {h : Fin (r + 3 + 2) → ℝ} {p : I → Fin (r + 3 + 2) → ℝ} :
    (∀ ε : ℝ, 0 < ε → Serves r ε h p → ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < ε / 2) → (∀ i j, |p' i j - p i j| < ε / 2) → HasHostsOfEveryLargeSize r h' p' ∧ Serves r (ε / 2) h' p') ∧
    (HasHostsOfEveryLargeSize r h p → ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) →
      ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) → HasHostsOfEveryLargeSize r h' p')
```

Differences and notes:

- Reader: `step_4_a_strong` SAME as the present sentence, both parts.
- Reader: `step_4_a_strong` is the same as this sentence, with the number `ε/2` of Step 4.a of [MF]. The factors are at the forms `p_i` only, as printed here.
- `Serves r ε h0 p0` is the property of the number `ε` in the definition of "hosts of every large size", with `d = r + 4`.
- The paper cites this sentence from [MF]. The Lean theorem is `MarkedFacets.LargeLayouts.proposition_A_2_ii` in `Library/LargeLayout/Hosts.lean`: it is Proposition A.2 (ii) of [MF]. "Good" has the printed meaning there: hosts of every large size, with a large layout (L1) to (L8). The form `h` can change too.
- `LargeLayoutHosts.lean` in this folder imports `Library/LargeLayout/Hosts.lean`, so `check.sh NamelessShapes` checks the theorem too.
- `Library/NamelessSpaces/StarExists.lean` (`own_open`, `own_tr`) has similar theorems with another meaning of the word good: hosts from one explicit list of vectors. They are not listed for this sentence.

## Section 2.4: the other results on good stars

Printed text:

> Such a star is also good in the first sense, because its hosts have more than $N_*$ vertices for every large integer $N_*$. By [MF, Proposition A.2(i)] the host theorem above holds in this sense.
>
> [...] It remains to check that the arguments of [MF, Steps 4.a and 4.e] apply with this stronger notion of a good star. [...] The two statements above, on stars near a good star and on images, take its place. [...] Its proof uses only the host theorem, with functions $c_i$ that are not constant, Step 4.a and an intersection of finitely many open dense sets. We carry out this argument for our cuts, and with the stronger notion, in the proof of Lemma 3.4. We use no other result of [MF] on good stars.

Status: proved. Lean: `NamelessShapes.StrongGoodStars.good_stars_strong`, `NamelessShapes.LargeLayoutHosts.good_vectors_large`, `NamelessShapes.LargeLayoutHosts.good_lists_large`.

In `StrongGoodStars.lean`:

```lean
theorem good_stars_strong (r : ℕ) :
    -- such a star is also good in the first sense
    (∀ (I : Type) (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p → IsGood r h p) ∧
    -- the host theorem
    (∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) (c : (I → Fin (r + 3 + 2) → ℝ) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
      IsStar (r + 3) (form h) (fun i => form (p0 i + c p0 i • h)) → ∀ O ∈ 𝓝 p0, ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ p ∈ O', HasHostsOfEveryLargeSize r h fun i => p i + c p i • h) ∧
    -- all stars near a good star are good, and so is the image under a rational linear bijection, also with positive rational factors
    (∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p →
      (∃ δ : ℝ, 0 < δ ∧ ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < δ) → (∀ i j, |p' i j - p i j| < δ) → HasHostsOfEveryLargeSize r h' p') ∧
      ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) →
        ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) → HasHostsOfEveryLargeSize r h' p')
```

In `LargeLayoutHosts.lean`:

```lean
variable {rr : ℕ} {μ : Type} [Fintype μ]
variable {q : Fin (rr + 3) → Fin (rr + 3) → Fin ((rr + 3) + 1)} {ω : ℝ} [hw0 : Fact (0 < ω)]
variable {G N L B : Type} {C : Comb (rr + 3) G N L B}
theorem good_vectors_large [Finite G] [Finite L] {a : Fin 3 ⊕ μ → Fin (rr + 3) → ℝ} (ha : CornerOK a) {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ r s, l < a r s) (hω : ((rr + 3 : ℕ) : ℝ) + 1 < l * ((ω : ℝ) - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ T : L → (Fin 3 ⊕ μ) → Fin (rr + 3) → ℚ, (∀ e r s, |(T e r s : ℝ) - a r s| < ρ) ∧ (∀ e, Tw l fun r s => (T e r s : ℝ)) ∧ (∀ e s, (T e (.inl 0) s : ℝ) - 2 * T e (.inl 1) s + T e (.inl 2) s ≠ 0) ∧
      ∀ v, MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (hw (rr + 3) ω) (LSR (C.q v) fun i r s => (T (C.ed v i) r s : ℝ))
theorem good_lists_large {G L : Type} [Finite G] [Finite L] (μ : L → Type) [∀ l, Fintype (μ l)] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin ((rr + 3) + 1)) (q : ∀ v, J v → Fin (rr + 3) → Fin ((rr + 3) + 1)) (ed : ∀ v, J v → L)
    (Q : ∀ v, PT4.Jc.QPJ (ax v) (q v)) (ei : ∀ v, Function.Injective (ed v)) (δ : ℝ) (α0 : (l : L) → (Fin 3 ⊕ μ l) → Fin (rr + 3) → ℝ) (hα : ∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) (W) (hW : W ∈ 𝓝 α0) :
    ∃ T ∈ W, (∀ l r i, ∃ x : ℚ, (x : ℝ) = T l r i) ∧ ∀ v, MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (PT4.Dm.Ct.hz (rr + 3)) (PL.N2.St.LSD (q v) fun a => T (ed v a))
```

Differences and notes:

- Reader: the three theorems are WEAKER than the paragraph one by one, and together they have all of it: `good_stars_strong` lacks Step 4.e, which `good_vectors_large` and `good_lists_large` have, and these two lack the sentences that `good_stars_strong` has.
- Reader: `good_stars_strong` WEAKER than the whole paragraph: each of its three parts is the same as its printed sentence (such a star is good in the first sense; the host theorem; the stars near such a star and the images). It does not have Step 4.e. `good_vectors_large` WEAKER than the whole paragraph: it is Step 4.e of [MF], for hosts of every large size. `good_lists_large` WEAKER in the same way: the form of Step 4.e that Lemma 3.4 uses, with omega = 40.
- The paragraph is covered by `good_stars_strong` together with `good_vectors_large`. No theorem has both in one statement.
- `HasHostsOfEveryLargeSize` is the stronger sense of the word good, and `IsGood` is the first sense. `good_vectors_large` is in the notation of [MF], and `good_lists_large` is the form for the carriers of this paper.
- The last two sentences of the quote are newer than this reading. For the cuts of this paper the argument is `good_lists_large`; that no other result of [MF] on good stars is used is a remark on the printed proof and has no theorem.
- The sentence before them says which facts the proof of Step 4.e uses. The proofs of the two theorems follow it: the first comment of `LargeLayoutHosts.lean` has them in words.

## Section 3.2: bounded coordinates

Printed text:

> $|gy|=|y|\qquad(g\in G,\ y\in S),$ and polynomials with coefficients in $K$ are regular on $S$.
>
> $b(y)=(b_1,\dots,b_{n+1})(y)=\frac{(y,1)}{1+|y|^2}\in[-1,1]^{n+1}$. The point $y$ is determined by $b(y)$, and $b_{n+1}(gy)=b_{n+1}(y)$.

Status: proved. Lean: `NamelessShapes.Remarks.bounded_coordinates`, `NamelessShapes.Remarks.model_with_functions`.

In `StepsForTheHosts.lean`:

```lean
theorem bounded_coordinates {n : ℕ} : (∀ (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ), nsq (fun i => y (π i)) = nsq y ∧ bb (fun i => y (π i)) none = bb y none) ∧
    (∀ (y : Fin n → ℝ) i, bb y i ∈ Set.Icc (-1 : ℝ) 1) ∧ Function.Injective (bb : (Fin n → ℝ) → Option (Fin n) → ℝ)
```

Differences and notes:

- `bounded_coordinates` has the clauses on `b(y)` and on `|y|`; `g` acts by a permutation of the coordinates. `model_with_functions` (statement above) has the clause on the polynomials.
- That one may conjugate `G` first is Lemma 2.3; it is not a clause here.

## Section 3.2: repeated pyramids

Printed text:

> We may also assume that all $\Phi_j$ have dimension $d-1$. To see this, we take repeated pyramids over the polytopes $F_j(y)$, with the apexes at unit vectors in new coordinates. The apexes are constant, so the coordinates of the pyramids are again regular. Condition (1.2) holds for them too, because the same apexes are used along each orbit of places. A face of a facet is a face, so the original polytopes are still shapes of faces.

Status: proved. Lean: `NamelessShapes.Remarks.pyramids_again`, `NamelessShapes.Remarks.facets_suffice`, `NamelessShapes.Remarks.face_of_marked_face`, `NamelessShapes.Remarks.marked_face_of_pyramid`, `NamelessShapes.Remarks.pyrs_step`, `PT4.Dma.pyr_up`.

In `PyramidsOverMarkedFaces.lean`:

```lean
def pyrs {I : Type} {r : ℕ} (D : ℕ) (F : I → Fin r → ℝ) : I ⊕ Fin (D - r) → Fin D → ℝ
  | .inl i, a => if h : a.1 < r then F i ⟨a.1, h⟩ else 0
  | .inr k, a => if a.1 = r + k.1 then 1 else 0
def FacetStatementD (d : ℕ) (condition : Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ρ : G →* O d), Function.Injective ρ →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], IsBasic S → S.Nonempty → ActsByBasicMaps G S →
  (condition → ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) →
  ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j + 1 = d) → (∀ j, IsPolytope (φ j)) →
  ∀ F : ∀ j, S → Realization (φ j), (∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a) →
  ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
  (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) →
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
    N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
    (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧
    ∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)
theorem pyramids_again {G : Type} [Group G] {ν : Type} {S : Set (ν → ℝ)} [MulAction G S] {J : Type} [MulAction G J] {I : J → Type} [∀ j, Finite (I j)] {r : J → ℕ} {φ : ∀ j, I j → Fin (r j) → ℝ} {D : ℕ}
    (hr : ∀ j, r j ≤ D) (hφ : ∀ j, IsPolytope (φ j)) (F : ∀ j, S → Realization (φ j)) (hF : ∀ j i a, Challenge.IsRegular fun y : S => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j) (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) :
    (∀ j, IsPolytope (pyrs D (φ j))) ∧ ∃ F' : ∀ j, S → Realization (pyrs D (φ j)), (∀ j y, (F' j y).1 = pyrs D (F j y).1) ∧ (∀ j i a, Challenge.IsRegular fun y : S => (F' j y).1 i a) ∧
      ∃ eI' : ∀ (h : G) (j : J), (I (h • j) ⊕ Fin (D - r (h • j))) = (I j ⊕ Fin (D - r j)), (∀ h j i, cast (eI' h j) (.inl i) = .inl (cast (eI h j) i)) ∧
        (∀ h j i, pyrs D (φ (h • j)) i = pyrs D (φ j) (cast (eI' h j) i)) ∧ ∀ h j y i, (F' (h • j) (h • y)).1 i = (F' j y).1 (cast (eI' h j) i)
theorem facets_suffice (d : ℕ) (condition : Prop) (H : FacetStatementD d condition) : StatementD d condition
theorem face_of_marked_face {I V : Type} [Finite V] {r d : ℕ} {Q : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : IsMarkedFace Q w e) (Z : Set I) : IsFace Q Z ↔ IsFace w (e '' Z)
theorem marked_face_of_pyramid {I V : Type} [Finite V] {r D d : ℕ} (h : r ≤ D) {F : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I ⊕ Fin (D - r) → V} (k : IsMarkedFace (pyrs D F) w e) :
    IsMarkedFace F w fun i => e (.inl i)
variable {I : Type} {r D : ℕ}
theorem pyrs_step (h : r ≤ D) (F : I → Fin r → ℝ) : (∃ σ : Option (I ⊕ Fin (D - r)) ≃ I ⊕ Fin (D + 1 - r), ∀ x, pyrs (D + 1) F (σ x) = pyr (pyrs D F) x) ∧
    ∃ σ : I ≃ I ⊕ Fin (r - r), ∀ i, pyrs r F (σ i) = F i
```

In `Library/FacesAnyDim/Exact.lean`:

```lean
theorem pyr_up {ν : Type} {S : Set (ν → ℝ)} (r : ℕ) {I : Type} [Finite I] {g : I → Fin r → ℝ} (hg : IsPolytope g) (F : S → Real g) (hF : ∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F y).1 i a) (k : ℕ) :
    ∃ (I' : Type) (_ : Finite I') (g' : I' → Fin (r + k) → ℝ) (F' : S → Real g') (b : I → I'), IsPolytope g' ∧ (∀ i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F' y).1 i a) ∧ ∀ y, FaceAs (F y).1 (F' y).1 b
```

Differences and notes:

- Reader: `pyr_up` WEAKER: missing are the group (the pyramids satisfy (1.2) again) and the position of the apexes. `pyramids_again` has both, and `facets_suffice` is the reduction.
- The five theorems of `PyramidsOverMarkedFaces.lean` give the sentence together: the construction (`pyrs_step`), "the coordinates of the pyramids are again regular" and "Condition (1.2) holds for them too" (`pyramids_again`), "A face of a facet is a face" (`face_of_marked_face`, `marked_face_of_pyramid`) and "We may also assume" (`facets_suffice`).
- `facets_suffice` is an implication, as the printed reduction is: if the statement of Theorem D holds for all data with marked faces of dimension `d - 1`, then it holds for all data. It does not prove Theorem D.
- `FacetStatementD` is `StatementD` of `Challenge.lean` with one change: `r j + 1 = d` in the place of `r j < d`.
- `pyr_up` is the library step for one family without a group. Alone it says less than the sentence.

## Section 3.3: the element that keeps an edge

Printed text:

> By (G1) an element $g\ne1$ that preserves an edge exchanges its ends, so there is at most one such element for each edge.

Status: proved. Lean: `PL.N2.mirror`, `PL.N2.turn_eq`.

In `Library/NamelessSpaces/CutEdges.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem mirror (C : Carrier ρ X V0) {v w : V} (e : Eg X V0 v w) {s : G} (s1 : s ≠ 1) (h : s(s • v, s • w) = s(v, w)) : s • v = w ∧ s • w = v ∧ s * s = 1
theorem turn_eq (C : Carrier ρ X V0) {p : V × V} (e : Eg X V0 p.1 p.2) {h : G} (h1 : h ≠ 1) (hk : s(h • p.1, h • p.2) = s(p.1, p.2)) : turn G p = some h
```

Differences and notes:

- Reader: `mirror` STRONGER than the first clause: the element also has the square `1`. `turn_eq` SAME as the second clause, that there is at most one such element.
- `mirror`: an element other than `1` that keeps an edge exchanges its ends. `turn_eq`: there is at most one, since each one is the chosen element `turn`.

## Section 3.4: the facet forms

Printed text:

> [...] This is a form of the facet [MF, Step 2.d], and it is regular in $y$. An isometry $g$ changes $\delta_c$ by the factor $\det g$, so $H_{gF}[gy](gx)=H_F[y](x)$. In the following we drop the index and call these the facet forms $H$.

Status: proved. Lean: `PL.N2.HF_form`, `PL.N2.HF_smul`, `PL.N2.Gl.HF_reg`.

In `Library/NamelessSpaces/CutForms.lean`:

```lean
variable {m : ℕ} {V : Type}
variable [Fintype V] {x : V → Fin (m + 1) → ℝ}
theorem HF_form (hx : IsPolytope x) {Z : Set V} (hZ : IsFacet x Z) : (∀ i ∈ Z, HF x Z (hom x i) = 0) ∧ ∀ i, i ∉ Z → 0 < HF x Z (hom x i)
```

In `Library/NamelessSpaces/CutEdges.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem HF_smul (C : Carrier ρ X V0) (g : G) (y : S) (Z : Set V) (z : Eh (m + 1)) : HF (X (g • y)) ((g • ·) '' Z) (ac (ρ g).1 z) = HF (X y) Z z
```

In `Library/NamelessSpaces/GlueData.lean`:

```lean
variable {n : ℕ} {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
theorem HF_reg {m : ℕ} {V : Type} [Fintype V] {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} (hX : ∀ a k, Reg E0 H0 fun y => X y a k) (Z : Set V) {z : Basic E0 H0 → Eh (m + 1)}
    (z1 : Reg E0 H0 fun y => (z y).1) (z2 : ∀ k, Reg E0 H0 fun y => (z y).2 k) : Reg E0 H0 fun y => HF (X y) Z (z y)
```

Differences and notes:

- Reader: `HF_form` SAME: a form of the facet. `HF_smul` STRONGER and `HF_reg` STRONGER: they hold for each set of names, and `HF_reg` also at a point that moves regularly with `y`.
- `HF_form`: `H_F` is `0` on the facet and positive at the other vertices. `HF_reg`: it is regular in `y`. `HF_smul`: `H_{gF}[gy](gx) = H_F[y](x)`. The last two say more than the print: they hold for each set of names.

## Section 3.4: the slopes

Printed text:

> The list $\eta_l=(\eta_1,\dots,\eta_R)$ of regular functions $S\to[-1,1]$ is as follows. [...] So on a mirror edge all slopes satisfy (3.1). Since $s$ has no fixed point on $S$, for each $y$ some $o_i(y)$ is not $0$.

Status: proved. Lean: `PL.N2.slo_odd`, `PL.N2.oo_ne`, `PL.N2.Gl.slo_abs`, `NamelessShapes.SlopesAndTable.slopes_regular`.

In `Library/NamelessSpaces/CutEdges.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}
variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem slo_odd {t : Option G} {s : G} (ht : t = some s) (ss : s * s = 1) (r : Idx n t) (y : S) : slo t r (s • y) = - slo t r y
theorem oo_ne (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {p : V × V} (e : Eg X V0 p.1 p.2) (y : S) (g : G) (h : turn G p = some g) :
    ∃ i, oo g (some i) y ≠ 0
```

In `Library/NamelessSpaces/GlueDatC.lean`:

```lean
variable {n : ℕ} {G : Type} [Group G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
theorem slo_abs (t : Option G) (r : Idx n t) (y : Basic E0 H0) : |slo t r y| ≤ 1
```

In `SlopesAndTable.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
theorem slopes_regular (hG : ∀ g : G, ∃ π : Equiv.Perm (Fin n), ∀ (y : Basic E0 H0) i, (g • y).1 i = y.1 (π i)) (t : Option G) (r : Idx n t) :
    (Reg E0 H0 fun y : Basic E0 H0 => slo t r y) ∧ ∀ y : Basic E0 H0, slo t r y ∈ Set.Icc (-1 : ℝ) 1
```

Differences and notes:

- Reader: `slo_odd` SAME as (3.1) for the slopes of a mirror edge, `oo_ne` SAME as "some `o_i(y)` is not `0`", `slo_abs` SAME as the bound `|η_r| ≤ 1`.
- `slo_odd`: the slopes of a mirror edge are odd. It has the hypothesis `s s = 1`, which `PL.N2.mirror` gives. `oo_ne`: some `o_i(y)` is not `0`. `slo_abs`: all slopes lie in `[-1,1]`.
- Reader: `slopes_regular` SAME. It says that each slope is a regular function with values in `[-1,1]`. The hypothesis `hG` says that each `g` permutes the coordinates of `ℝ^n`, as after the reductions of Section 3.2.

## Section 3.4: the functions $\tau_l$ and $\varepsilon$

Printed text:

> For an edge $l$ of $\Gamma_0$ with the ends $v,w$, in this order, at the point $y$ let
>
> $$\tau_l[y](x)=\frac{2\langle x-\frac12(v+w),\,w-v\rangle}{|w-v|^2},\qquad\text{so }\tau_l(v)=-1,\ \tau_l(w)=1 .$$
>
> [...] $\varepsilon(y)=(C(1+|y|^2)^m)^{-1}$ with integers $C,m$. [...] By (3.2) $\varepsilon(gy)=\varepsilon(y)$.

Status: proved. Lean: `NamelessShapes.SlopesAndTable.ends_and_epsilon`.

In `SlopesAndTable.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem ends_and_epsilon (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) :
    (∀ v w, Eg X V0 v w → ∀ y, ta (X y v) (X y w) (1, X y v) = -1 ∧ ta (X y v) (X y w) (1, X y w) = 1) ∧ ∀ (g : G) (y : Basic E0 H0), D.ep (g • y) = D.ep y
```

Differences and notes:

- Reader: `ends_and_epsilon` SAME.
- `ta v w` is `τ_l` for the edge with the ends `v, w`, and `D.ep` is `ε`. The hypothesis `hn` is `|gy| = |y|`, from the reductions of Section 3.2.

## Section 3.4: the corner vectors

Printed text:

> there are for each $R\ge4$ vectors $a^1,\dots,a^R\in\mathbb Q^{d-1}$ with positive entries such that the polyhedron $\{z\ge0,\ \langle a^r,z\rangle\ge1\}$ is simple and each of its $d-1+R$ inequalities gives a facet. [...] The properties of the vectors persist under sufficiently small changes. For each number $R$ of cuts that occurs we fix such vectors and call them the *start values*. For the chosen edges $l$ we choose vectors $a^r_l$, $1\le r\le R$, near the start values, with the entries $a^r_{l,H}$ indexed by the $d-1$ facets $H$ that contain $l$. After a small change we also have
>
> $$\tag{3.5} a^{r_1}_{l,H}-2a^{r_2}_{l,H}+a^{r_3}_{l,H}\ne0\qquad\text{for all }H\supset l,$$
>
> for the first three slopes $0,\frac14,\frac12$ of a free edge and for the slopes $0,\frac12o_i,o_i$ of a mirror edge, $1\le i\le n$.

Status: proved. Lean: `NamelessShapes.CutVectors.cut_vectors`, `NamelessShapes.CutVectors.corner_vectors_persist`.

In `CutVectors.lean`:

```lean
variable {D : ℕ} {ι : Type} [Fintype ι]
def cutPolyhedron (a : ι → Fin D → ℝ) : Set (Fin D → ℝ) := {z | (∀ s, 0 ≤ z s) ∧ ∀ r, 1 ≤ ∑ s, a r s * z s}
def Tight (a : ι → Fin D → ℝ) (z : Fin D → ℝ) : Fin D ⊕ ι → Prop := Sum.elim (fun s => z s = 0) fun r => ∑ s, a r s * z s = 1
def linearPart (a : ι → Fin D → ℝ) : Fin D ⊕ ι → Fin D → ℝ := Sum.elim (fun s => Pi.single s 1) a
def IsSimpleList (a : ι → Fin D → ℝ) : Prop := ∀ z ∈ cutPolyhedron a, LinearIndepOn ℝ (linearPart a) {c | Tight a z c}
def AllFacets (a : ι → Fin D → ℝ) : Prop := ∀ c, ∃ z ∈ cutPolyhedron a, Tight a z c ∧ ∀ c', c' ≠ c → ¬ Tight a z c'
theorem cut_vectors (D : ℕ) (hD : 2 ≤ D) (ι : Type) [Fintype ι] (hι : 3 ≤ Fintype.card ι) :
    ∃ (a : ι → Fin D → ℚ) (δ : ℝ), 0 < δ ∧ ∀ α : ι → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) →
      (∀ r s, 0 < α r s) ∧ IsSimpleList α ∧ AllFacets α ∧ ∀ r₁ r₂ r₃, r₁ ≠ r₃ → ∀ s, α r₁ s - 2 * α r₂ s + α r₃ s ≠ 0
```

In `CornerVectorsNear.lean`:

```lean
theorem corner_vectors_persist (a : ι → Fin D → ℝ) (hp : ∀ r s, 0 < a r s) (hs : IsSimpleList a) (hf : AllFacets a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ι → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → (∀ r s, 0 < α r s) ∧ IsSimpleList α ∧ AllFacets α
```

Differences and notes:

- `corner_vectors_persist` is the sentence "The properties of the vectors persist under sufficiently small changes": for every list with positive entries, a simple polyhedron and a facet for each inequality there is `δ > 0` such that all lists within `δ` have the same three properties. The entries can be real, and there is no lower bound for `D` or for the number of cuts.
- Reader, for `corner_vectors_persist`: STRONGER: one `δ` serves for all lists near the given list, and the positive entries, "simple" and "each inequality gives a facet" all persist. The entries can be real, and the dimension and the number of vectors are any finite numbers; the paper has rational vectors with `d - 1` entries, `d ≥ 4` and `R ≥ 4`. This reading was for this sentence only: it does not cover that such vectors exist, nor (3.5); see `cut_vectors`.
- Reader, for `cut_vectors`: STRONGER: one rational start list for each number `R ≥ 3` of cuts, such that all lists near it have positive entries, a simple polyhedron, a facet for each inequality, and (3.5) for all triples of cuts with `r₁ ≠ r₃`, not only for the listed slopes.
- `cut_vectors` is about this one start list. That an arbitrary list with the first property has (3.5) after a small change is not stated. `D` is `d - 1`.

## Section 3.4: a cut takes the edge off

Printed text:

> On the edge $l$ the forms $H\supset l$ are $0$. So there $E^r_l[y]$ is $-\varepsilon(y)(1+\kappa\eta_r(y)\tau_l[y])<0$, and the condition $E^r_l[y]\ge0$ cuts the edge off.

Status: proved. Lean: `NamelessShapes.Remarks.cut_on_a_chosen_edge`, `NamelessShapes.Remarks.cut_on_the_edge`.

In `CutsOnTheEdge.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem cut_on_a_chosen_edge (C : Carrier ρ X V0) (D : CutData G X V0) {p : V × V} (e : Eg X V0 p.1 p.2) (r : Idx n (turn G p)) (y : Basic E0 H0) {x : Fin (m + 1) → ℝ} (hx : x ∈ segment ℝ (X y p.1) (X y p.2)) :
    D.Eo p r y (1, x) = -(D.ep y * (1 + D.κ * slo (turn G p) r y * ta (X y p.1) (X y p.2) (1, x))) ∧ D.Eo p r y (1, x) < 0
theorem cut_on_the_edge (C : Carrier ρ X V0) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (r : Idx n (turn G (D.rep s(v, w)))) (y : Basic E0 H0) {x : Fin (m + 1) → ℝ} (hx : x ∈ segment ℝ (X y v) (X y w)) :
    D.Ec ρ s(v, w) r y (1, x) < 0
```

Differences and notes:

- `cut_on_a_chosen_edge` gives the printed value and its sign on the whole chosen edge. `cut_on_the_edge` says more: the sign on each edge of the graph.

## Text after Lemma 3.3

Printed text:

> $K_y=X_y\cap\{\text{all }E^r_l[y]\ge0\}\cap\{\text{all }h_v[y]\ge0\}$ and $U_v[y]=\{h_v[y]\le0,\ p\ge0\text{ for all }p\in I_v\}$. So $gK_y=K_{gy}$ and $gU_v[y]=U_{gv}[gy]$.

Status: proved. Lean: `NamelessShapes.Remarks.sets_carried_around`.

In `StepsForTheHosts.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
def KK (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) (y : Basic E0 H0) : Set (Fin (m + 1) → ℝ) :=
  {x | x ∈ convexHull ℝ (Set.range (X y)) ∧ (∀ v w, Eg X V0 v w → ∀ r, 0 ≤ D.Ec ρ s(v, w) r y (1, x)) ∧ ∀ v ∈ V0, 0 ≤ hv D ω v y (1, x)}
def UU (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) (v : V) (y : Basic E0 H0) : Set (Fin (m + 1) → ℝ) :=
  {x | hv D ω v y (1, x) ≤ 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, x)}
theorem sets_carried_around (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) (ω : ℕ) (g : G) (y : Basic E0 H0) :
    ((ρ g).1 *ᵥ ·) '' KK ρ D ω y = KK ρ D ω (g • y) ∧ ∀ v ∈ V0, ((ρ g).1 *ᵥ ·) '' UU ρ D ω v y = UU ρ D ω (g • v) (g • y)
```

Differences and notes:

- Both equations are for the sets, for each `v` in `V_0` and each natural number `ω`.

## Lemma 3.4 for a $G$-carrier

Printed text:

> Let $\kappa\in(0,1)$ be rational and $\varepsilon(y)=(C(1+|y|^2)^m)^{-1}$ with integers $C,m$. Both are chosen below. [...]
>
> The integer $\omega$, the vectors $a^r_l$, the number $\kappa$ and the function $\varepsilon$ can be chosen such that the following holds.
>
> **(a)** $K_y$ is a $d$-polytope, and its face lattice does not depend on $y$. Its vertices are the vertices of $X_y$ outside $V_0$, near which $K_y=X_y$, and the vertices of the facets $Q_v=K_y\cap\{h_v=0\}$. The polytope $Q_v$ is simple, and its facets are given by exactly the forms in $I_v$. The $U_v[y]$ are pairwise disjoint $d$-polytopes with $U_v[y]\cap K_y=Q_v$, and all facet forms and cuts that are not in $I_v$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v[y]$.
>
> **(b)** For each $v\in V_0$ the family $\sigma_v[y]=(h_v[y];I_v[y])$, $y\in S$, is a family of stars that has hosts for each $N$.

Status: proved. Lean: `NamelessShapes.SameCuts.lemma_3_4_rational`, `NamelessShapes.CarrierStars.lemma_3_4`, `NamelessShapes.CarrierStars.datX_table`.

In `SameCuts.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
def RationalCuts (D : CutData G X V0) : Prop :=
  (∃ x : ℚ, D.κ = x) ∧ (∀ p r Z, ∃ x : ℚ, D.a p r Z = x) ∧
    ∀ v w, Eg X V0 v w → ∀ r Z, Fc X Z → (D.rep s(v, w)).1 ∈ Z → (D.rep s(v, w)).2 ∈ Z → 0 < D.a (D.rep s(v, w)) r Z
def RegularCoefficients (φ : Basic E0 H0 → Dual ℝ (Eh (m + 1))) : Prop :=
  Reg E0 H0 (fun y => φ y (1, 0)) ∧ ∀ k, Reg E0 H0 fun y => φ y (0, Pi.single k 1)
theorem lemma_3_4_rational (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) :
    ∃ (D : CutData G X V0) (ω : ℕ), RationalCuts D ∧ (∀ v ∈ V0, RegularCoefficients (hv D ω v) ∧ ∀ p ∈ IN D v, RegularCoefficients (fm ρ D p)) ∧ ClaimsAB ρ D ω
```

In `CarrierStars.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
def AllForms (D : CutData G X V0) : Set (FN D) := {p | match p with
  | .inl Z => Fc X Z
  | .inr q => ∃ v w, Eg X V0 v w ∧ q.1 = s(v, w)}
def ClaimsAB (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (D : CutData G X V0) (ω : ℕ) : Prop :=
      -- (a) the polytope `K_y`
      (∃ (N : Type) (_ : Fintype N) (pt : N → V) (x : Basic E0 H0 → {a : V // a ∉ V0} ⊕ N → Fin (m + 1) → ℝ),
        (∀ y, IsPolytope (x y) ∧ convexHull ℝ (Set.range (x y)) = KK ρ D ω y) ∧
        (∀ y y', IsCombIso (x y) (x y') (Equiv.refl _)) ∧
        (∀ y a, x y (.inl a) = X y a.1) ∧
        (∀ i, pt i ∈ V0) ∧ (∀ y, ∀ v ∈ V0, ∀ j, hv D ω v y (1, x y j) = 0 ↔ ∃ i, j = .inr i ∧ pt i = v) ∧
        ∀ y, ∀ v ∈ V0, IsFacet (x y) {j | hv D ω v y (1, x y j) = 0}) ∧
      (∀ y, ∀ a, a ∉ V0 → ∀ᶠ z in nhds (X y a), (z ∈ KK ρ D ω y ↔ z ∈ convexHull ℝ (Set.range (X y)))) ∧
      -- (a) the polytopes `P_v` and `U_v[y]`; (b) the families of stars
      (∀ y, ∀ v ∈ V0, IsStar m (hv D ω v y) fun p : IN D v => fm ρ D p.1 y) ∧
      (∀ y, ∀ v ∈ V0, (∃ F : Finset (Fin (m + 1) → ℝ), UU ρ D ω v y = convexHull ℝ (F : Set (Fin (m + 1) → ℝ))) ∧ (interior (UU ρ D ω v y)).Nonempty ∧
        UU ρ D ω v y ∩ KK ρ D ω y = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        {z | hv D ω v y (1, z) = 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, z)} = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        ∀ z ∈ UU ρ D ω v y, (∀ p ∈ AllForms D, p ∉ IN D v → 0 < fm ρ D p y (1, z)) ∧ ∀ v' ∈ V0, v' ≠ v → 0 < hv D ω v' y (1, z)) ∧
      (∀ y, V0.PairwiseDisjoint fun v => UU ρ D ω v y) ∧
      -- (b)
      ∀ v ∈ V0, ∀ N, Nonempty (Hosts (Basic E0 H0) (hv D ω v) (fun (p : IN D v) y => fm ρ D p.1 y) N)
theorem lemma_3_4 (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) :
    ∃ (D : CutData G X V0) (ω : ℕ),
      -- (a) the polytope `K_y`
      (∃ (N : Type) (_ : Fintype N) (pt : N → V) (x : Basic E0 H0 → {a : V // a ∉ V0} ⊕ N → Fin (m + 1) → ℝ),
        (∀ y, IsPolytope (x y) ∧ convexHull ℝ (Set.range (x y)) = KK ρ D ω y) ∧
        (∀ y y', IsCombIso (x y) (x y') (Equiv.refl _)) ∧
        (∀ y a, x y (.inl a) = X y a.1) ∧
        (∀ i, pt i ∈ V0) ∧ (∀ y, ∀ v ∈ V0, ∀ j, hv D ω v y (1, x y j) = 0 ↔ ∃ i, j = .inr i ∧ pt i = v) ∧
        ∀ y, ∀ v ∈ V0, IsFacet (x y) {j | hv D ω v y (1, x y j) = 0}) ∧
      (∀ y, ∀ a, a ∉ V0 → ∀ᶠ z in nhds (X y a), (z ∈ KK ρ D ω y ↔ z ∈ convexHull ℝ (Set.range (X y)))) ∧
      -- (a) the polytopes `P_v` and `U_v[y]`; (b) the families of stars
      (∀ y, ∀ v ∈ V0, IsStar m (hv D ω v y) fun p : IN D v => fm ρ D p.1 y) ∧
      (∀ y, ∀ v ∈ V0, (∃ F : Finset (Fin (m + 1) → ℝ), UU ρ D ω v y = convexHull ℝ (F : Set (Fin (m + 1) → ℝ))) ∧ (interior (UU ρ D ω v y)).Nonempty ∧
        UU ρ D ω v y ∩ KK ρ D ω y = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        {z | hv D ω v y (1, z) = 0 ∧ ∀ p ∈ IN D v, 0 ≤ fm ρ D p y (1, z)} = {z | z ∈ KK ρ D ω y ∧ hv D ω v y (1, z) = 0} ∧
        ∀ z ∈ UU ρ D ω v y, (∀ p ∈ AllForms D, p ∉ IN D v → 0 < fm ρ D p y (1, z)) ∧ ∀ v' ∈ V0, v' ≠ v → 0 < hv D ω v' y (1, z)) ∧
      (∀ y, V0.PairwiseDisjoint fun v => UU ρ D ω v y) ∧
      -- (b)
      ∀ v ∈ V0, ∀ N, Nonempty (Hosts (Basic E0 H0) (hv D ω v) (fun (p : IN D v) y => fm ρ D p.1 y) N)
theorem datX_table (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) : ∃ T : DatX ρ X V0, (∀ y v, PT4.Dm.Star (T.B y v) fun i => T.A y (T.r v i)) ∧
      ∃ Z : T.P → (Σ v, T.W v) → Prop, ∀ y p q, T.A y p ⬝ᵥ T.xx y q.1 q.2 = 0 ↔ Z p q
```

Differences and notes:

- Reader: what `lemma_3_4` and `datX_table` lack is in `lemma_3_4_rational`.
- Reader: `lemma_3_4_rational` SAME: all of (a) and (b) for any `G`-carrier, with `κ` rational in `(0,1)`, rational vectors `a^r_l` with positive entries, `ε` of the printed form, an integer `ω` and regular coefficients of `σ_v`. Its hypotheses are those in force after Section 3.2: `S` is closed and not empty, `|gy| = |y|`, the action is regular, and no reflection of `G` has a fixed point on `S`.
- Reader: `lemma_3_4` WEAKER: it does not say that `κ` and the vectors are rational and that the coefficients of `σ_v` are regular. `datX_table` WEAKER: one table for the new vertices, and each (h_v; I_v) is a star; it does not have the other clauses of (a).
- `ClaimsAB ρ D ω` is the conjunction of the claims (a) and (b) for the cuts `D` and the integer `ω`. The condition `RegularCoefficients` is the one of Section 2.4 on a family of stars. The separate printed property of the vectors `a^r_l` in Section 3.4 (the polyhedron with `d-1+R` facets) is not a clause of the theorem.
- `KK ρ D ω y` is `K_y`, `UU ρ D ω v y` is `U_v[y]`, `hv D ω v y` is `h_v`, `IN D v` is `I_v`, and `CutData` is the record of the choices of `a`, `κ` and `ε`; the printed `m` is `D.k`. `IsStar` contains that the polytope `P_v` is simple and that its facets are given by exactly the forms in `I_v`.
- The theorem says that representatives of the edges exist together with the cuts. The paper fixes any representatives first.
- `NamelessShapes.SameCuts.one_choice`, in the entry on the large hosts of Section 4.2, has the same claims, and the claims of Section 4.2 for the same cuts.

## Section 3.6: equation (3.7)

Printed text:

> Choose one vertex $v$ in each orbit of $V_0$, and hosts $R_v[y]$, $y\in S$, for the family $\sigma_v$ and a number $N$. For $g\in G$ let
>
> $$R_{gv}[y]=g\,R_v[g^{-1}y].$$
>
> By (G1) the element $g$ is determined by $gv$, so this is a definition, and the $R_{gv}[y]$ are hosts for $\sigma_{gv}$. We name the vertices of $R_{gv}$ that come from the vertex $a$ of $R_v$ by $(gv,a)$. By [MF, Step 4.h], which uses only Lemma 3.4(a), (H1) and (H2), the set
>
> $$\tag{3.7} P_y=K_y\cup\bigcup_{v\in V_0}R_v[y]$$
>
> is a $d$-polytope.

Status: proved. Lean: `NamelessShapes.PolytopeIsUnion.polytopes_exist`, `NamelessShapes.PolytopeIsUnion.polytope_is_union`.

In `PolytopeIsUnion.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}
variable {H : HostSys ρ D ω N} (P : Glued H)
variable (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
noncomputable def hostForm (H : HostSys ρ D ω N) (y : Basic E0 H0) (o : H.O) : Option (IN D (H.base o)) ⊕ (H.host o).K → Dual ℝ (Eh (m + 1)) :=
  Sum.elim (fun i : Option (IN D (H.base o)) => i.elim (-hv D ω (H.base o) y) fun p => fm ρ D p.1 y) ((H.host o).q y)
def hostR (H : HostSys ρ D ω N) (y : Basic E0 H0) (g : G) (o : H.O) : Set (Fin (m + 1) → ℝ) :=
  {x | ∀ φ, 0 ≤ hostForm H (g⁻¹ • y) o φ (1, (ρ g⁻¹).1 *ᵥ x)}
theorem polytopes_exist (hm3 : 3 ≤ m) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ (D : CutData G X V0) (ω : ℕ), RationalCuts D ∧ ClaimsAB ρ D ω ∧ ∀ N, Nonempty (HostSys ρ D ω N) ∧ ∀ H : HostSys ρ D ω N, Nonempty (Glued H) ∧
      ∀ (P : Glued H) y, IsPolytope (P.P y) ∧ convexHull ℝ (Set.range (P.P y)) = KK ρ D ω y ∪ (⋃ (g : G) (o : H.O), hostR H y g o)
theorem polytope_is_union (cl : ClaimsAB ρ D ω) (y : Basic E0 H0) :
    convexHull ℝ (Set.range (P.P y)) = KK ρ D ω y ∪ (⋃ (g : G) (o : H.O), hostR H y g o) ∧
      ∀ (g : G) (o : H.O), hostR H y g o = convexHull ℝ (Set.range fun a => P.P y (.inr (g, ⟨o, a⟩))) ∧ hostR H y g o ⊆ UU ρ D ω (g • H.base o) y ∧
        hostR H y g o ∩ KK ρ D ω y = {z | z ∈ KK ρ D ω y ∧ hv D ω (g • H.base o) y (1, z) = 0} ∧ ∀ h : G, ((ρ h).1 *ᵥ ·) '' hostR H y g o = hostR H (h • y) (h * g) o
```

Differences and notes:

- Reader: `polytopes_exist` SAME. `polytope_is_union` alone is WEAKER: that `P_y` is a polytope, and that the cuts and the hosts exist, are hypotheses there. `polytopes_exist` gives them, so the two together cover the text.
- `KK ρ D ω y` is `K_y`, `UU ρ D ω v y` is `U_v[y]`, and `hostR H y g o` is `R_{gv}[y]`, where `v` is the chosen vertex `base o` of the orbit `o`. By (G1) the union over the pairs `(g, o)` is the union over `V_0`. `d` is `m + 1`.
- The table of vertices and facets that the text gives after (3.7) is the next entry.

## Section 3.6: one table of vertices and facets

Printed text:

> The table of vertices and facets does not depend on $y$, so all $P_y$ are realizations of one polytope $P$. Their vertices are regular in $y$, and $gP_y=P_{gy}$.
>
> Since $g(P_y)_a=(P_{gy})_{s(g)a}$ and $P_y,P_{gy}$ have the same faces, $s(g)\in\operatorname{Aut}(P)$.

Status: proved. Lean: `NamelessShapes.SlopesAndTable.one_table`.

In `SlopesAndTable.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}
theorem one_table (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) {D : CutData G X V0} {ω N : ℕ} {H : HostSys ρ D ω N} (P : Glued H) :
    (∀ y y' F, IsFacet (P.P y) F ↔ IsFacet (P.P y') F) ∧ (∀ y y', IsCombIso (P.P y) (P.P y') (Equiv.refl _)) ∧ (∀ i k, Reg E0 H0 fun y => P.P y i k) ∧
      (∀ (g : G) y i, (ρ g).1 *ᵥ P.P y i = P.P (g • y) (sg C H g i)) ∧
      (∀ (g : G) y, ((ρ g).1 *ᵥ ·) '' convexHull ℝ (Set.range (P.P y)) = convexHull ℝ (Set.range (P.P (g • y)))) ∧
      (∀ (g : G) y, IsCombIso (P.P y) (P.P y) (sg C H g)) ∧ (∀ g g', sg C H (g * g') = sg C H g * sg C H g') ∧ sg C H 1 = 1
```

Differences and notes:

- Reader: `one_table` SAME, for a given glued family; that the coordinates of the hosts are regular is a hypothesis there, and that s is injective is not a clause.
- `Glued H` is the record of the polytopes `P_y` for the hosts `H`. That the coordinates of the hosts are regular in `y` is a part of the record of the hosts. That `s` is injective is in the next entry.

## Section 3.6: s(g) is an automorphism, and s is injective

Printed text:

> Since $g(P_y)_a=(P_{gy})_{s(g)a}$ and $P_y,P_{gy}$ have the same faces, $s(g)\in\operatorname{Aut}(P)$. The map $s$ is injective, by (G1).

Status: proved. Lean: `PL.N2.sg_comb`, `PL.N2.Ex.sg_inj`.

In `Library/NamelessSpaces/ClassHomeo.lean`:

```lean
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}
variable [Fintype G] (C : Carrier ρ X V0) {H : HostSys ρ D ω N} (P : Glued H)
theorem sg_comb (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (g : G) (y : S) : IsCombIso (P.P y) (P.P y) (sg C H g)
```

In `Library/NamelessSpaces/SetupExists.lean`:

```lean
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
theorem sg_inj (C : Carrier ρ X V0) (y0 : Basic E0 H0) {D : CutData G X V0} {ω N : ℕ} (H : HostSys ρ D ω N) : Function.Injective (sg C H)
```

Differences and notes:

- Reader: `sg_comb` SAME and `sg_inj` SAME.
- One theorem for each claim. `sg_comb` has the reduction `|gy| = |y|` of Section 3.2 as a hypothesis.

## Section 4.2: the large hosts

Printed text:

> Fix a vertex $v_0\in V_0$. For the other orbits of $V_0$ we choose the hosts first, in any way.
>
> Hence there are numbers $f$, $b$ and $N_0$ such that the family $\sigma_{v_0}$ has for each $N_*\ge N_0$ hosts with a large layout with the numbers $(N_*,b,f)$. We choose such hosts at $v_0$ and carry them to the orbit $Gv_0$.

Status: proved. Lean: `NamelessShapes.SameCuts.one_choice`, `NamelessShapes.LargeLayoutHosts.large_hosts_with_layout`.

In `LargeLayoutHosts.lean`:

```lean
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]
variable {X : S → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}
noncomputable def putHost (H : HostSys ρ D ω N) (o₀ : H.O) (R : Hosts S (hv D ω (H.base o₀)) (fun (p : IN D (H.base o₀)) y => fm ρ D p.1 y) N) : HostSys ρ D ω N :=
  { O := H.O, fO := H.fO, base := H.base, base_mem := H.base_mem, orb := H.orb, orb_uniq := H.orb_uniq, host := Function.update H.host o₀ R }
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
def LargeHosts (C : Carrier ρ X V0) (D : CutData G X V0) (ω : ℕ) : Prop :=
  Nonempty (HostSys ρ D ω 0) ∧ ∀ (H₁ : HostSys ρ D ω 0) (o₀ : H₁.O), ∃ f k N₀ : ℕ, 1 ≤ f ∧ ∀ N, N₀ ≤ N →
      ∃ R : Hosts (Basic E0 H0) (hv D ω (H₁.base o₀)) (fun (p : IN D (H₁.base o₀)) y => fm ρ D p.1 y) 0,
        N < Nat.card ((putHost H₁ o₀ R).host o₀).U ∧
        ∃ (h : Host r) (a : Fin (h.N + 101 + h.f) → ((putHost H₁ o₀ R).host o₀).U) (b : Fin (h.N + 101) → ((putHost H₁ o₀ R).host o₀).U) (s s' : Fin r → ((putHost H₁ o₀ R).host o₀).U), h.N = N ∧ h.f = f ∧
          IsLargeLayout (fun φ => ∃ o, φ = .inl o) ((putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
          Nonempty (Glued (putHost H₁ o₀ R)) ∧ Function.Injective (sg C (putHost H₁ o₀ R)) ∧
          ∀ P : Glued (putHost H₁ o₀ R),
            (∀ φ t c J, ContainsCorner ((putHost H₁ o₀ R).host o₀).inc a b s s' φ t c J → ∃ q, φ = .inr q ∧ ∀ g y, IsFacet (P.P y) (FQ (putHost H₁ o₀ R) g o₀ q)) ∧
            ∀ y₀ : Basic E0 H0, ∃ L : Large h G (Nm (putHost H₁ o₀ R)) (P.P y₀) k, (∀ g, L.act g = sg C (putHost H₁ o₀ R) g) ∧
              (∀ g t, L.lg (g, .a t) = .inr (g, ⟨o₀, a t⟩)) ∧ (∀ g c, L.lg (g, .b c) = .inr (g, ⟨o₀, b c⟩)) ∧ (∀ g i, L.lg (g, .c i true) = .inr (g, ⟨o₀, s i⟩)) ∧ (∀ g i, L.lg (g, .c i false) = .inr (g, ⟨o₀, s' i⟩)) ∧
              NamelessShapes.Remarks.SectionFourTwo L
theorem large_hosts_with_layout (cl' : IsClosed (Basic E0 H0)) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (y₀ : Basic E0 H0) :
    ∃ D : CutData G X V0, Nonempty (HostSys ρ D 40 0) ∧ ∀ (H₁ : HostSys ρ D 40 0) (o₀ : H₁.O), ∃ f k N₀ : ℕ, 1 ≤ f ∧ ∀ N, N₀ ≤ N →
      ∃ R : Hosts (Basic E0 H0) (hv D 40 (H₁.base o₀)) (fun (p : IN D (H₁.base o₀)) y => fm ρ D p.1 y) 0,
        N < Nat.card ((putHost H₁ o₀ R).host o₀).U ∧
        ∃ (h : Host r) (a : Fin (h.N + 101 + h.f) → ((putHost H₁ o₀ R).host o₀).U) (b : Fin (h.N + 101) → ((putHost H₁ o₀ R).host o₀).U) (s s' : Fin r → ((putHost H₁ o₀ R).host o₀).U), h.N = N ∧ h.f = f ∧
          IsLargeLayout (fun φ => ∃ o, φ = .inl o) ((putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
          Nonempty (Glued (putHost H₁ o₀ R)) ∧ Function.Injective (sg C (putHost H₁ o₀ R)) ∧
          ∀ P : Glued (putHost H₁ o₀ R),
            (∀ φ t c J, ContainsCorner ((putHost H₁ o₀ R).host o₀).inc a b s s' φ t c J → ∃ q, φ = .inr q ∧ ∀ g y, IsFacet (P.P y) (FQ (putHost H₁ o₀ R) g o₀ q)) ∧
            ∃ L : Large h G (Nm (putHost H₁ o₀ R)) (P.P y₀) k, (∀ g, L.act g = sg C (putHost H₁ o₀ R) g) ∧
              (∀ g t, L.lg (g, .a t) = .inr (g, ⟨o₀, a t⟩)) ∧ (∀ g c, L.lg (g, .b c) = .inr (g, ⟨o₀, b c⟩)) ∧ (∀ g i, L.lg (g, .c i true) = .inr (g, ⟨o₀, s i⟩)) ∧ (∀ g i, L.lg (g, .c i false) = .inr (g, ⟨o₀, s' i⟩)) ∧
              NamelessShapes.Remarks.SectionFourTwo L
```

In `SameCuts.lean`:

```lean
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
theorem one_choice (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ (D : CutData G X V0) (ω : ℕ), RationalCuts D ∧ (∀ v ∈ V0, RegularCoefficients (hv D ω v) ∧ ∀ p ∈ IN D v, RegularCoefficients (fm ρ D p)) ∧ ClaimsAB ρ D ω ∧ LargeHosts C D ω
```

Differences and notes:

- Reader: `one_choice` STRONGER: one choice of the cuts and one `ω` give all of Lemma 3.4 and the large hosts at `v_0`; also the glued polytope and Aut(P) = s(G) at each point `y_0`.
- Reader: `large_hosts_with_layout` STRONGER: it gives also the glued polytope and, at the given point, Aut(P) = s(G).
- `H₁` is the choice of hosts at the other orbits, `o₀` is the orbit of `v_0`, and `putHost H₁ o₀ R` puts the hosts `R` at this orbit. `IsLargeLayout` has the conditions (L1) to (L8). The number `b` of the text is `k` in the theorem.
- In `one_choice` the numbers `f`, `k`, `N₀` and the hosts are chosen before the point `y₀`, as in the paper. `LargeHosts C D ω` is the claim for the cuts `D` and the integer `ω`; `RationalCuts`, `RegularCoefficients` and `ClaimsAB` are in the entry on Lemma 3.4 for a `G`-carrier. One number `k` serves for the printed `b` and as the bound for the number of the other facets.
- The matrices of `G` have entries that are regular on `S`, as after the reductions of Section 3.2, and `ω = 40`.

## Section 4.2: equation (4.1), its converse and the Steps 4.a to 4.e for the printed polytope

Printed text:

> (4.1) Each facet of $P$ that contains a side or a cube vertex of a large host is a facet $q_k=0$ of this host, and all its vertices are vertices of this host. Conversely, each facet of a large host that contains a side or a cube vertex is by (L2) one of the facets $q_k=0$, so it is a facet of $P$ with the same vertices. In particular all $F(t,c,J)$ are facets of $P$.

Status: proved. Lean: `NamelessShapes.Remarks.steps_for_the_polytope`.

In `StepsForTheHosts.lean`:

```lean
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
structure SectionFourTwo {H : Host r} {W : Type} {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : Large H G W P b) : Prop where
  /-- the equation (4.1): a facet of `P` that contains a side or a cube vertex of a large host is a facet `q_k = 0` of this host, and all its vertices are vertices of this host -/
  own : ∀ F, IsFacet P F → ∀ g u, H.sideU u ∨ H.cubeU u → L.lg (g, u) ∈ F → (∃ q ∈ H.Ex, F = L.Fq g q) ∧ ∀ w ∈ F, ∃ u', w = L.lg (g, u')
  /-- the converse -/
  conv : ∀ g, ∀ q ∈ H.Ex, (∃ u, (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) → IsFacet P (L.Fq g q)
  /-- "In particular all `F(t, c, J)` are facets of `P`" -/
  full : ∀ g x z J, H.valid x z J → IsFacet P (L.Fq g (H.pt x z J))
  /-- Step 4.a -/
  kinds : ∀ α : Equiv.Perm W, IsCombIso P P α → α '' {w | L.Cube w} = {w | L.Cube w} ∧ α '' {w | L.Side w} = {w | L.Side w}
  /-- Step 4.b -/
  cycles : ∀ α : Equiv.Perm W, IsCombIso P P α → ∃ g, L.Keeps ((L.act g)⁻¹ * α)
  /-- Step 4.c -/
  sides : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) ∧ ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j)
  /-- Step 4.d -/
  cube : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → ∀ i t, α' (L.lg (1, .c i t)) = L.lg (1, .c i t)
  /-- Step 4.e -/
  flag : ∀ α' : Equiv.Perm W, IsCombIso P P α' → L.Keeps α' → α' = 1
  /-- "So `α = s(g)`" -/
  exact : ∀ α : Equiv.Perm W, IsCombIso P P α ↔ ∃ g, α = L.act g
theorem steps_for_the_polytope (cl' : IsClosed (Basic E0 H0)) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) (y₀ : Basic E0 H0) :
    ∃ (D : CutData G X V0) (b N₀ : ℕ), ∀ N, N₀ ≤ N → ∃ (h : Host r) (H : HostSys ρ D 40 0), h.N = N ∧ h.Facts b ∧ N < Nat.card (Nm H) ∧ Nonempty (Glued H) ∧ Function.Injective (sg C H) ∧
      ∀ P : Glued H, ∃ L : Large h G (Nm H) (P.P y₀) b, (∀ g, L.act g = sg C H g) ∧ SectionFourTwo L
```

Differences and notes:

- The fields `own`, `conv` and `full` of `SectionFourTwo` are the sentences above. The fields `kinds`, `cycles`, `sides`, `cube` and `flag` are the Steps 4.a to 4.e, and `exact` is the last line of the section.
- The theorem holds for the printed construction over each `G`-carrier. It has no hypothesis on hosts: it proves that the records `Large` and `Facts`, which are hypotheses of the five step theorems, hold together.
- As in the print, one point `y_0` is fixed, and the constants can depend on it. A large host is described by its polar polytope, not by the list (L1) to (L8).
- The entries of the matrices of `G` must be regular on `S`. This is the reduction of Section 3.2.

## Section 4.2, last line

Printed text:

> So $\alpha=s(g)$, and the proof of Theorem D is complete.

Status: proved. Lean: `NamelessShapes.Remarks.steps_for_the_polytope`, `PL.N2.Ex.exact_ex`, `PL.N2.Ex.exact_setup`.

In `Library/NamelessSpaces/SetupExists.lean`:

```lean
variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
variable {X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ}
theorem exact_ex (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0)) (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1)
    (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ (D : CutData G X V0) (N0 : ℕ), ∀ N, N0 ≤ N → ∃ H : HostSys ρ D 40 0, N < Nat.card (Nm H) ∧ Nonempty (Glued H) ∧ ∀ P : Glued H,
      (∀ y0 (w : PT4.G.Real (P.P y0)), ∃! y, PU6.IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧ ∀ y (α : Equiv.Perm (Nm H)), IsCombIso (P.P y) (P.P y) α ↔ ∃ g : G, α = sg C H g
variable {r n : ℕ} {G : Type} [Group G] [Fintype G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]
theorem exact_setup (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ) (ρi : Function.Injective ρ) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    (κ : ℝ) (j : Fin n) (hj : ∀ y ∈ Basic E0 H0, y j = κ) (hK : ∀ (g : G) i k, (ρ g).1 i k ∈ IntermediateField.adjoin ℚ {κ}) :
    ∃ (V : Type) (_ : Fintype V) (_ : MulAction G V) (X : Basic E0 H0 → V → Fin (r + 3 + 1) → ℝ) (V0 : Set V) (C : Carrier ρ X V0) (D : CutData G X V0) (N0 : ℕ), ∀ N, N0 ≤ N → ∃ (H : HostSys ρ D 40 0) (P : Glued H),
      N < Nat.card (Nm H) ∧ (∀ y0, Nonempty (Cls (P.P y0) ≃ₜ Basic E0 H0)) ∧ Function.Injective (sg C H) ∧ ∀ y (α : Equiv.Perm (Nm H)), IsCombIso (P.P y) (P.P y) α ↔ ∃ g : G, α = sg C H g
```

Differences and notes:

- Reader: `exact_ex` SAME: the automorphisms are exactly the `s(g)`, for all polytopes `P_y` of the chosen hosts. `exact_setup` WEAKER than "the proof of Theorem D is complete": missing are the marked faces, the equivariance (i), the isometries (ii) and property (iv). `theorem_D_basic_marks` has them.
- `steps_for_the_polytope` (statement above) has it at one point `y_0`. `exact_ex` has it for all polytopes `P_y` of the chosen hosts and all `y`. `exact_setup` says it for each group and each set as after the reductions of Section 3.2, with `s` injective and the shape space with names homeomorphic to `S`.
- Theorem D itself is `theorem_D_basic_marks` in `BasicMarks.lean`.

## Text after Corollary 6.7: the centre of a star with an odd number of legs

Printed text:

> Let a point $p$ of $\mathcal M_0(P)$ have an open neighbourhood that is a star with an odd number of legs and with its centre at $p$. Then $p$ is the class of a realization with a projective symmetry of order two. [...] An end point of $[0,1]$ is an example of such a centre. The condition on the centre is needed: in Figure 1 the whole space on the right is an open neighbourhood of each of its points, but only the centre is the class of a realization with such a symmetry.

Status: proved. Lean: `NamelessShapes.PrintedSentences.odd_star_symmetry`, `NamelessShapes.PrintedSentences.end_point_is_centre`, `NamelessShapes.PrintedSentences.only_the_centre`, `NamelessShapes.PrintedSentences.only_the_identity`.

In `ShapeSpacesAndBasicSets.lean`:

```lean
theorem odd_star_symmetry {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {m : ℕ} (hm : Odd m) (p : ShapeSpace₀ v) (U : Set (ShapeSpace₀ v)) (hU : IsOpen U) (hp : p ∈ U)
    (H : U ≃ₜ Star m) (hc : ∃ k, H ⟨p, hp⟩ = Quot.mk _ (k, ⟨0, le_rfl, one_pos⟩)) :
    ∃ (w : Realization v) (s : Equiv.Perm V), cls₀ w = p ∧ s ∈ Aut v ∧ s ≠ 1 ∧ s * s = 1 ∧ IsProjIso w.1 w.1 s ∧
      ∃ χ : Fin d → ℤˣ, χ ≠ 1 ∧ ∀ a i, w.1 (s a) i = ((χ i : ℤ) : ℝ) * w.1 a i
theorem end_point_is_centre (e : Icc (0 : ℝ) 1) (he : (e : ℝ) = 0 ∨ (e : ℝ) = 1) :
    ∃ (U : Set (Icc (0 : ℝ) 1)) (_ : IsOpen U) (h : e ∈ U) (H : U ≃ₜ Star 1), H ⟨e, h⟩ = Quot.mk _ (0, ⟨0, le_rfl, one_pos⟩)
```

In `OnlyTheCentre.lean`:

```lean
def HasSymmetryOfOrderTwo {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (p : ShapeSpace₀ v) : Prop :=
  ∃ (w : Realization v) (s : Equiv.Perm V), cls₀ w = p ∧ s ≠ 1 ∧ s * s = 1 ∧ IsProjIso w.1 w.1 s
theorem only_the_centre :
    (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ) ∧
    ∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), IsProofPolytope v s Θ →
      Nonempty (ShapeSpace₀ v ≃ₜ Star 3) ∧
      ∀ H : ShapeSpace₀ v ≃ₜ Star 3,
        (∀ p : ShapeSpace₀ v, ∃ U : Set (ShapeSpace₀ v), U = univ ∧ IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ Star 3)) ∧
        (∀ p : ShapeSpace₀ v, HasSymmetryOfOrderTwo p ↔ H p = pt 0 o) ∧
        ∃ p : ShapeSpace₀ v, ¬ HasSymmetryOfOrderTwo p
theorem only_the_identity (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover) (h : IsProofPolytope v s Θ) (H : ShapeSpace₀ v ≃ₜ Star 3)
    (w : Realization v) (hw : H (cls₀ w) ≠ pt 0 o) (τ : Equiv.Perm V) (hτ : IsProjIso w.1 w.1 τ) : τ = 1
```

Differences and notes:

- Reader: `odd_star_symmetry` FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 5). It says more than the print: on the realization that is found, the symmetry is a change of signs of the coordinates.
- Reader: `end_point_is_centre` FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 6). It is about the space `[0,1]` itself. That `[0,1]` is a space without names is a part of Theorem B.
- Reader: `only_the_centre` FAITHFUL (AI reader, did not see the proof; `Readings/only-the-centre/READING.md`). "The polytope of the figure" is each polytope that the proof of Theorem C can give for the star with three legs (`IsProofPolytope`, as in the entry on the caption of Figure 1); the first clause says that there are such polytopes with more than `N` vertices for each `N`.
- `only_the_identity` is not printed. It says that at the other points each projective symmetry of a realization induces the identity on the vertices. It says nothing on a projective map of infinite order that fixes each vertex.

## Text after Corollary 6.7: actions of groups of odd order and free actions

Printed text:

> Free actions, for which all stabilizers are trivial, and all actions of groups of odd order give no new space, by Theorem 6.6: the space without names is then already a space with names, in general of another polytope (Example 6.5).

Status: proved. Lean: `NamelessShapes.PrintedSentences.odd_actions`, `NamelessShapes.PrintedSentences.odd_shapes`.

In `ShapeSpacesAndBasicSets.lean`:

```lean
theorem odd_actions (A : Type) [Group A] [Finite A] (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction A S] (hS : IsBasic S) (hA : ActsByBasicMaps A S)
    (h : (∀ (g : A) (y : S), g • y = y → g = 1) ∨ Odd (Nat.card A) ∨ ∀ y : S, Odd (Nat.card (MulAction.stabilizer A y))) :
    (∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty (OrbitSpace A S ≃ₜ R)) ∧
    (S.Nonempty → ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ OrbitSpace A S))
theorem odd_shapes {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v)
    (h : (∀ (w : Realization v) (s : Equiv.Perm V), IsProjIso w.1 w.1 s → s = 1) ∨ Odd (Nat.card (Aut v))) (e : ℕ) (he : 4 ≤ e) (N : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin e → ℝ), N < Fintype.card V' ∧ IsPolytope v' ∧ Nonempty (ShapeSpace v' ≃ₜ ShapeSpace₀ v)
```

Differences and notes:

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 7). The scope: finite groups, and all of the sentence but the words "in general of another polytope". No theorem says that the two polytopes are different.
- `odd_actions` is for a finite group that acts on a basic set by basic maps; `odd_shapes` is for the automorphism group of a polytope, so for its space without names.

## Section 7: the stars with one, two and three legs

Printed text:

> So $T_1=[0,1)$, $T_2$ is an open interval, and $T_3$ is an open letter $\mathsf Y$.

Status: proved. Lean: `NamelessShapes.Remarks.stars`, `NamelessShapes.Remarks.star_two`.

In `SmallClaims.lean`:

```lean
def onLeg {m : ℕ} (k : Fin m) (t : Ico (0 : ℝ) 1) : Star m := Quot.mk _ (k, t)
def tip : Fin 3 → ℝ × ℝ := ![(0, -1), (1, 1), (-1, 1)]
def letterY : Set (ℝ × ℝ) := {p | ∃ (k : Fin 3) (t : Ico (0 : ℝ) 1), p = (t : ℝ) • tip k}
theorem stars : Nonempty (Star 1 ≃ₜ Ico (0 : ℝ) 1) ∧ Nonempty (Star 2 ≃ₜ Ioo (0 : ℝ) 1) ∧ ∃ H : Star 3 ≃ₜ letterY, ∀ k t, (H (onLeg k t) : ℝ × ℝ) = (t : ℝ) • tip k
theorem star_two : ∃ H : Star 2 ≃ₜ Ioo (-1 : ℝ) 1, (∀ t, (H (onLeg 0 t) : ℝ) = t) ∧ ∀ t, (H (onLeg 1 t) : ℝ) = -t
```

Differences and notes:

- The open interval is `(0,1)` in `stars` and `(-1,1)` in `star_two`. The letter is the union of three half-open segments in the plane with one common end.

## Not printed in this form (Section 8): at most $2^d$ vertices

What the paper has there:

> Let $d\ge4$, let $G\subset O(d)$ be the group of all signed permutations of the coordinates, and let $S$ be a point. [...] By Corollary 8.4 there is no such polytope, whatever the number of its vertices. So Theorem D is false without (1.1), for every $d\ge4$.

Status: proved. Lean: `PL.N2.NoRef.point_bound`.

In `Library/NamelessSpaces/NeedNoref.lean`:

```lean
variable {V : Type} {d : ℕ}
noncomputable def flipI (i : Fin d) : PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d := LinearIsometryEquiv.piLpCongrRight 2 fun j => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
theorem point_bound (hd : 1 ≤ d) {G : Type} [Group G] (ρ : G →* (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d)) (hρ : ∀ i, ∃ g, ρ g = flipI i) {S : Type} [TopologicalSpace S] [CompactSpace S] [Subsingleton S] [Nonempty S] [MulAction G S]
    [Fintype V] {v : V → Fin d → ℝ} (hv : IsPolytope v) (s : G → Equiv.Perm V) (Θ : Cls v ≃ₜ S) (hW : PT4.Syd.Geo ρ S v s Θ) : Fintype.card V ≤ 2 ^ d
```

Differences and notes:

- Reader: `point_bound` SAME as the bound in this passage. The paper does not print the bound.
- The paper uses Corollary 8.4. This theorem is another way to the same conclusion: a polytope $P$ with the properties in Theorem D for these data has at most $2^d$ vertices.
- `point_bound` is this bound: it holds for each `d ≥ 1`, each group whose image contains the changes of the signs of single coordinates, and a space `S` of one point. The permutations of the coordinates are not needed.
- The step under it is `sign_bound` in the same file, for a compact shape space with names and one realization whose vertices are permuted by the changes of signs. It had no reading of its own, so it is not listed.
- The last printed sentence is `NamelessShapes.condition_needed` above.

## Not printed in this form (proof of Corollary 8.4): a cross-polytope or a cube

What the paper has there:

> Hence the vertices are the points $\pm ce_i$ for some $c>0$. [...] By symmetry the vertices are the points $(\pm c,\dots,\pm c)$.

Status: proved. Lean: `NamelessShapes.Remarks.cross_polytope_or_cube`.

In `CrossPolytopeOrCube.lean`:

```lean
def SignedPermutationsKeep {V : Type} {d : ℕ} (w : V → Fin d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (a : V), ∃ b, w b = fun i => ((ε i : ℤ) : ℝ) * w a (σ i)
theorem cross_polytope_or_cube {V : Type} [Finite V] {d : ℕ} (hd : 1 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (hK : CompactSpace (ShapeSpace v)) (w : Realization v) (hG : SignedPermutationsKeep w.1) :
    (Nat.card V = 2 * d ∧ ∃ c : ℝ, 0 < c ∧ Set.range w.1 = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)}) ∨
      (Nat.card V = 2 ^ d ∧ ∃ c : ℝ, 0 < c ∧ Set.range w.1 = {x | ∀ i, x i = c ∨ x i = -c})
```

Differences and notes:

- Reader: `cross_polytope_or_cube` STRONGER than the second paragraph of the proof of Corollary 8.4: it holds for each `d ≥ 1` and also counts the vertices.
- In the paper these are two steps of the proof of Corollary 8.4, for a compact shape space. The Lean theorem states both cases as one result, and it holds for each `d ≥ 1`. It gives the set of the vertices and their number, `2d` or `2^d`.

## Text after Question 9.6

Printed text:

> Let $H$ be the group of the elements that fix $y$ and preserve a given marked face. Then $H$ fixes a vector other than $0$, namely the vector from the centre of mass of the vertices of $W(y)$ to that of the vertices of the face. Indeed, $H$ permutes the vertices of $W(y)$ and those of the face, so it fixes both centres. They are different, because some affine function is $0$ on the face and positive at all other vertices. For example, $-1$ is not in $H$. If the face is a facet, only $1\in H$ fixes each vertex of it, because such an element fixes also the centre of mass of all vertices, which is not in the hyperplane of the facet.

Status: proved. Lean: `NamelessShapes.Reflections.kept_face_centres`, `NamelessShapes.Reflections.kept_facet_faithful`, `NamelessShapes.Reflections.kept_face`.

In `KeptFaceCentres.lean`:

```lean
noncomputable def centre {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (Z : Finset V) : EuclideanSpace ℝ (Fin d) := (Z.card : ℝ)⁻¹ • ∑ a ∈ Z, point (w a)
theorem kept_face_centres {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Finset V) (hZ : IsFace v (Z : Set V)) (h0 : Z.Nonempty) (h1 : Z ≠ Finset.univ) :
    centre (W y).1 Z - centre (W y).1 Finset.univ ≠ 0 ∧
      ∀ h : G, h • y = y → (s h : Equiv.Perm V) '' (Z : Set V) = Z →
        ρ h (centre (W y).1 Z - centre (W y).1 Finset.univ) = centre (W y).1 Z - centre (W y).1 Finset.univ ∧ ¬ ∀ x, ρ h x = -x
theorem kept_facet_faithful {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Set V) (hZ : IsFacet v Z) (h : G) (hy : h • y = y)
    (hf : ∀ a ∈ Z, ρ h (point ((W y).1 a)) = point ((W y).1 a)) : h = 1
```

In `KeptFace.lean`:

```lean
theorem kept_face {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Set V) (hZ : IsFace v Z) (h0 : Z.Nonempty) (h1 : Z ≠ Set.univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∀ h : G, h • y = y → (s h : Equiv.Perm V) '' Z = Z → ρ h z = z
```

Differences and notes:

- Reader: what `kept_face` lacks, the name of the fixed vector, is in `kept_face_centres`.
- Reader: `kept_face_centres` SAME as the sentences on the vector and on `-1`. `kept_facet_faithful` SAME as the sentence on a facet. `kept_face` is a weaker form that does not name the vector.
- The theorems hold for each proper non-empty face `Z`, not only for a marked one.

## Text after Question 9.2: the number $q(X)$

Printed text:

> For a non-empty space $X=|\mathcal K|-|\mathcal L|$ let $q(X)$ be the least $r$ such that $X$ is homeomorphic to $S/(\mathbb Z/2)^r$ for a basic set $S$ and an action by basic maps. [...] The proof of Theorem A gives $q(X)\le\dim\mathcal K$, and $q([0,1])=1$ by Theorem B.

Status: proved. Lean: `NamelessShapes.PrintedSentences.rank_le_dimension`, `NamelessShapes.PrintedSentences.interval_rank`.

In `SignQuotients.lean`:

```lean
def IsSignQuotient (X : Type) [TopologicalSpace X] (r : ℕ) : Prop :=
  ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (_ : MulAction (Fin r → ℤˣ) S), IsBasic S ∧ ActsByBasicMaps (Fin r → ℤˣ) S ∧ Nonempty (X ≃ₜ OrbitSpace (Fin r → ℤˣ) S)
noncomputable def leastRank (X : Type) [TopologicalSpace X] : ℕ := sInf {r | IsSignQuotient X r}
theorem rank_le_dimension {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ) (hK : IsComplex K) (hL : IsComplex L) (hd : ∀ F ∈ K, F.card ≤ n + 1) :
    IsSignQuotient (space K \ space L : Set (ι → ℝ)) n ∧ leastRank (space K \ space L : Set (ι → ℝ)) ≤ n
theorem interval_rank : IsSignQuotient (Icc (0 : ℝ) 1) 1 ∧ leastRank (Icc (0 : ℝ) 1) = 1
```

Differences and notes:

- Reader: FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 8).
- `leastRank X` is $q(X)$. In Lean the least element of the empty set is `0`; so each theorem also says that a presentation with the stated `r` exists. The question itself, whether $q$ is bounded, is open and is not in Lean.

## Text after Question 9.12: projective maps that preserve the orientation

Printed text:

> For a given $d\ge1$, which spaces occur without names if the realizations of $d$-polytopes are taken modulo the projective maps that preserve the orientation, that is, if the linear bijection $A$ in Section 2.1 must have a positive determinant? [...] With names the answer is simple: the space consists of two disjoint copies of $\mathcal M(P)$. [...] Its sign does not change under the maps that preserve the orientation, and a reflection changes it. So each class in $\mathcal M(P)$ is divided into two.

Status: proved. Lean: `NamelessShapes.PrintedSentences.oriented_shapes`.

In `OrientedShapes.lean`:

```lean
def IsOrientedIso (w w' : V → Fin d → ℝ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), 0 < LinearMap.det g.toLinearMap ∧ ∀ i, 0 < k i ∧ g (1, w i) = k i • ((1, w' i) : ℝ × (Fin d → ℝ))
abbrev OrientedShapeSpace (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsOrientedIso w.1 w'.1
def mirrorPoint (x : Fin d → ℝ) : Fin d → ℝ := fun k => if (k : ℕ) = 0 then -x k else x k
theorem oriented_shapes [Finite V] (hd : 1 ≤ d) (hv : IsPolytope v) :
    ∃ H : OrientedShapeSpace v ≃ₜ ShapeSpace v ⊕ ShapeSpace v,
      (∀ w : Realization v, H (Quot.mk _ w) = .inl (cls w) ∨ H (Quot.mk _ w) = .inr (cls w)) ∧
      ∀ w w' : Realization v, (∀ a, w'.1 a = mirrorPoint (w.1 a)) → H (Quot.mk _ w') = (H (Quot.mk _ w)).swap
```

Differences and notes:

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 9). The scope: `d ≥ 1`, as in the question (for `d = 0` the sentence is false), and "its sign" is the copy in which the class lies.
- The print uses the determinant of the vertices of a flag. No theorem here names this determinant or says that it is not `0`; the proof uses a continuous section in its place. The change of sign is stated for the reflection in the first coordinate.
- The question without names is open and is not in Lean.

## Text after Question 9.14: the fixed points and the star with four legs

Printed text:

> The condition on the fixed points is necessary, because the points of a basic set that some basic maps fix form a set that is homeomorphic to a basic set. It is not always satisfied. The star $T_4$ with four legs is homeomorphic to the basic set $\{xy=0,\ x^2+y^2<1\}$. Let a group of order three permute three of the legs and fix the points of the fourth. The set of the fixed points is $T_1=[0,1)$. By Theorem B(i) it is not homeomorphic to a basic set, because each non-empty basic set is a shape space with names.

Status: proved. Lean: `NamelessShapes.PrintedSentences.fixed_points_basic`, `NamelessShapes.PrintedSentences.basic_maps_fixed_points`, `NamelessShapes.PrintedSentences.star_four_legs`.

In `SignQuotients.lean`:

```lean
theorem fixed_points_basic {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hb : ActsByBasicMaps G S) (H : Subgroup G) :
    ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty ({y : S | ∀ g ∈ H, g • y = y} ≃ₜ R)
theorem basic_maps_fixed_points {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsBasic S) {J : Type} [Finite J] (f : J → S → S) (hf : ∀ j, IsBasicMap (S := S) fun y => ((f j y : S) : ν → ℝ)) :
    ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty ({y : S | ∀ j, f j y = y} ≃ₜ R)
```

In `StarFourLegs.lean`:

```lean
def cross : Set (Fin 2 → ℝ) := {p | p 0 * p 1 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 < 1}
def turn : Fin 4 → Fin 4 := ![1, 2, 0, 3]
def turns (a : ZMod 3) (k : Fin 4) : Fin 4 := if a = 0 then k else if a = 1 then turn k else turn (turn k)
theorem star_four_legs : IsBasic cross ∧
    ∃ (a : MulAction (Multiplicative (ZMod 3)) cross) (H : Star 4 ≃ₜ cross),
      (∀ (g : Multiplicative (ZMod 3)) (k : Fin 4) (t : Ico (0 : ℝ) 1), g • H (Quot.mk _ (k, t)) = H (Quot.mk _ (turns g.toAdd k, t))) ∧
      (∀ g : Multiplicative (ZMod 3), Continuous fun y : cross => g • y) ∧
      (∀ g : Multiplicative (ZMod 3), IsSemialgebraic {p : Fin 2 ⊕ Fin 2 → ℝ | ∃ y : cross, p = Sum.elim y.1 (g • y).1}) ∧
      Nonempty ({y : cross | ∀ g : Multiplicative (ZMod 3), g • y = y} ≃ₜ Ico (0 : ℝ) 1) ∧
      ∀ (ν : Type) [Finite ν] (B : Set (ν → ℝ)), IsBasic B → IsEmpty ({y : cross | ∀ g : Multiplicative (ZMod 3), g • y = y} ≃ₜ B)
```

Differences and notes:

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 10). The scope: "some basic maps" is a finite family of basic maps from the set to itself; an infinite family is not covered. The example with the four legs is stated in full.
- In `star_four_legs` the graphs of the action are semialgebraic over $\mathbb Q$, so the example satisfies the other hypotheses of Question 9.14. The question itself is open and is not in Lean.

## Text after Theorem 8.1

Printed text:

> The last part of the proof does not use the reflection. Let $s$ be any automorphism of a polytope $P$ for which there is a facet $A$ as in (i) or a vertex $a$ as in (ii). Then $s$ fixes each class in each compact component of $\mathcal M(P)$.

Status: proved. Lean: `NamelessShapes.Reflections.facet_exchange`, `NamelessShapes.Reflections.vertex_exchange`.

In `ReflectionsCompact.lean`:

```lean
theorem facet_exchange (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) {s : V ≃ V} (hs : s ∈ combAut v) {A : Set V} (hA : PT4Fin.IsFacet v A)
    (ha : s '' A ≠ A) (hc : A ∪ s '' A = Set.univ) (hf : ∀ Z, PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) : IsProjIso w.1 w.1 s
theorem vertex_exchange (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) {s : V ≃ V} (hs : s ∈ combAut v) {a : V} (ha : s a ≠ a)
    (hc : ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) (hf : ∀ b, b ≠ a → b ≠ s a → s b = b) : IsProjIso w.1 w.1 s
```

Differences and notes:

- One theorem for each case. `V` is a finite set, `combAut v` is the library name of `Aut v`, `Real v` and `cl` are those of `Realization v` and `cls`. The class of `w` lies in a compact component, and the conclusion `IsProjIso w.1 w.1 s` says that `s` fixes this class.
- The theorems are in the files since version 1; the table did not name them before release `shape-spaces-v2.2`. No reader has compared them with the print.

## Section 8.5: when $\alpha(g)$ is a reflection

Printed text:

> The element $\alpha(g)$ is a reflection in a hyperplane if and only if $\theta(g)=1$ and $\chi(g)=-1$, or $\theta(g)$ is a reflection of the $n$-gon and $\chi(g)=1$.

Status: proved. Lean: `NamelessShapes.KeptExact.mir_of_refl`, `NamelessShapes.KeptExact.refl_of_mir`.

In `KeptCarrier.lean`:

```lean
def Mir (w : DihedralGroup n × ℤˣ) : Prop := (w.1 = 1 ∧ w.2 = -1) ∨ (w.2 = 1 ∧ ∃ i, w.1 = .sr i)
theorem refl_of_mir {w : DihedralGroup n × ℤˣ} (h : Mir w) : IsRefl (tt w)
theorem mir_of_refl {w : DihedralGroup n × ℤˣ} (h : IsRefl (tt w)) : Mir w
```

Differences and notes:

- `w` is the pair `(θ(g), χ(g))`, `tt w` is the matrix of `α(g)`, and `Mir w` is the condition of the print. `alpha_apply` (Lemma 8.18) says that this matrix acts as the printed formula.
- The table did not name these theorems before release `shape-spaces-v2.2`. No reader has compared them with the print.

## Text after Question 9.2: $q(X)$ and the number of weak inequalities

Printed text:

> By Corollary 6.3, $q(X)$ is at most the least number of weak inequalities in a description of $X$ as in Theorem A(i).

Status: proved. Lean: `NamelessShapes.PrintedSentences.weak_is_quotient`.

In `SignQuotients.lean`:

```lean
theorem weak_is_quotient {ν : Type} [Finite ν] {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) :
    IsSignQuotient (PT4.Cor.Sol E g P) k
```

Differences and notes:

- `PT4.Cor.Sol E g P` is the set that the equations `E`, the `k` weak inequalities `g` and the strict inequalities `P` give. The theorem says that it is a quotient of a basic set by $(\mathbb Z/2)^k$. So `k` is one of the numbers of which $q(X)$ is the least.
- The table did not name this theorem before release `shape-spaces-v2.2`. No reader has compared it with the print.
