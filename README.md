# Lean proofs for "Projective realization spaces of unlabeled polytopes and equivariant universality"

Lean 4 proofs of the theorems of the paper *Projective realization spaces of unlabeled polytopes and equivariant universality* by W. J. Cahill. The statements are in `NamelessShapes/`. The proofs use `Library/`, which holds only the 793 files that this paper needs.

**Start with [VERIFY.md](VERIFY.md).** For each main theorem it has the informal statement, the Lean name, the exact Lean statement, the definitions in words, the axioms, the hypotheses, the version and the commands.

**Paper.** W. J. Cahill, *Projective realization spaces of unlabeled polytopes and equivariant universality*, December 2026, DOI [10.5281/zenodo.25703662](https://doi.org/10.5281/zenodo.25703662). It is the third of three papers on prescribed realizations of polytopes.
**Release:** `shape-spaces-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/shape-spaces-lean
cd shape-spaces-lean
git checkout shape-spaces-v1    # the tag of the release
lake exe cache get               # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh NamelessShapes
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: NamelessShapes`. It does three things:

1. It builds `NamelessShapes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles 862 Lean files. We measured 23 minutes on a busy machine with 16 processors, and 5.7 GB of disk for the build. The compiled Mathlib and its packages need 7.4 GB more, and the Lean toolchain 3.1 GB.

## Files

In `NamelessShapes/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the literature |
| `Challenge.lean` | the main theorems as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `PrintedStatements.lean` | Theorem C, Theorem D and Corollary 1.2 in the full printed form; `Challenge.lean` has weaker forms of these three |
| `PrintedSolution.lean` | a proof of each proposition of `PrintedStatements.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | Examples 6.2 and 7.1 with their proofs; Examples 6.4 and 6.5 are in `ReflectionFreeGroups.lean` and `SphereCovering.lean` |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints |
| `AffineClasses.lean`, `AffineClassesAll.lean`, `AutomorphismsFromSymmetries.lean`, `BasicMaps.lean`, `BasicMarks.lean`, `CarrierStars.lean`, `CircleExample.lean`, `ClosedIntervalSameWay.lean`, `ClosedSurfaces.lean`, `CornerVectorsNear.lean`, `CrossPolytopeOrCube.lean`, `CubeAndCrossPolytope.lean`, `CutVectors.lean`, `CutsOnTheEdge.lean`, `DiagonalLemma.lean`, `DiagonalModel.lean`, `DimensionFour.lean`, `DistinguishedVertices.lean`, `FigureOne.lean`, `FiniteGraphs.lean`, `InfinitelyManyForEachGroup.lean`, `KeptFace.lean`, `KeptFaceCentres.lean`, `KeptPolygon.lean`, `LargeLayoutHosts.lean`, `MirrorDimensionFour.lean`, `MirrorFixesShapes.lean`, `MirrorWedge.lean`, `OddInvariants.lean`, `OddStabilizers.lean`, `OneSidedStretching.lean`, `PentagonStretching.lean`, `PolarAlternatives.lean`, `PolytopeIsUnion.lean`, `ProjectiveStabilizer.lean`, `ProjectiveSymmetriesIff.lean`, `PyramidsOverMarkedFaces.lean`, `RankBound.lean`, `ReflectionFreeGroups.lean`, `ReflectionsCompact.lean`, `RemarkTetrahedral.lean`, `ReversedLine.lean`, `SameCuts.lean`, `SignedPermutations.lean`, `SignsWithoutReflections.lean`, `SlackSlide.lean`, `SlopesAndTable.lean`, `SmallClaims.lean`, `SphereCovering.lean`, `StepsForTheHosts.lean`, `StretchingPath.lean`, `StrongGoodStars.lean`, `SymmetryLoci.lean`, `SymmetryLociAll.lean`, `TheoremAWithoutHypothesis.lean`, `TheoremCGroups.lean`, `Triangulation.lean` | further statements of the paper with their proofs; `CORRESPONDENCE.md` names the file of each |

**Proofs in words.** The first comment of a file has the proof in words (block `HAND PROOF`) and the meaning of its theorems (block `STATEMENTS` or `FIDELITY`). In some files of `Library/` the proof in words stands before each theorem instead. The files of `Library/ThirdParty/` have the comments of their authors and no such block.
The words FAITHFUL, SAME, STRONGER and WEAKER in these comments are verdicts of readers who compared the Lean statement with the printed text and did not see its proof; the first part of `CORRESPONDENCE.md` explains the words. These readers were AI systems. They do not replace your own reading of `Challenge.lean` and `PrintedStatements.lean`.

Theorems C and D and Corollary 1.2 have in `Challenge.lean` a form that says less than the print. `PrintedStatements.lean` states the printed forms, with Mathlib and the definitions of `Challenge.lean` only, and `PrintedSolution.lean` proves them; Section 1 of `VERIFY.md` has them.

**Results of other papers.** `Library/` also has theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets*, reference [15] of the paper ([MF] in the files here; DOI [10.5281/zenodo.25703597](https://doi.org/10.5281/zenodo.25703597)), and steps of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, reference [14] ([PU] in the files here; DOI [10.5281/zenodo.25703394](https://doi.org/10.5281/zenodo.25703394)). They are here because the proofs use them.

**Names.** Short names such as `PT4`, `PU6`, `PL.N1`, `PL.N2` and `Short4` are namespaces of the library. They have no meaning in the paper.

Most files of `Library/` are parts of larger files. The first comment of such a file says so.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis), `hypothesis` (this published theorem; it has no proof here). The column `assumptions` names it.

**One claim rests on a published theorem that is not proved here.** The paper says after Theorem A that every closed surface occurs. The Lean theorem `NamelessShapes.Remarks.closed_surface` has the hypothesis `rado`: closed surfaces can be triangulated (T. Radó, 1925). No numbered statement of the paper has such a hypothesis.

## Citation

`CITATION.cff` has the data for a citation of the paper and of this release.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `shape-spaces-v1`. `git rev-parse 'shape-spaces-v1^{commit}'` prints its commit.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
160 files are, or contain, changed copies from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti), from PaperLib (https://github.com/google-deepmind/formal-papers) or from Formal Papers 2026 (https://github.com/google-deepmind/formal-papers-2026), all under the Apache License 2.0. The comments of each of these files name the source.
The copies from Formal Papers 2026 are `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean`, by Yu Wang and contributors.
