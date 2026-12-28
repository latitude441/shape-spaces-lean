# Lean proofs for "Projective realization spaces of unlabeled polytopes and equivariant universality"

Lean 4 proofs of the theorems of the paper *Projective realization spaces of unlabeled polytopes and equivariant universality* by W. J. Cahill. The statements are in `NamelessShapes/`. The proofs use `Library/`, which holds only the 796 files that this paper needs.

**To judge the claims, read two files first:** `NamelessShapes/Challenge.lean` (307 lines), which states the main theorems from Mathlib definitions only, and `NamelessShapes/PrintedStatements.lean` (193 lines), which has the full printed forms of Theorems C and D, of Corollary 1.2, of Theorem 4.3 and of Corollaries 4.4 to 4.6. The next section says where the other statements that version 2 of the paper adds are.

**The theorem on nine vertices** (Theorem 8.9, the first theorem of the introduction) says: if an affine reflection maps the set of the vertices of a realization of a 4-polytope onto itself, and the component of its class is compact, then the polytope is projectively unique and has at most nine vertices; nine is attained. It is `NamelessShapes.Reflections.mirror_compact_four` and `NamelessShapes.Reflections.nine_attained` in `NamelessShapes/MirrorDimensionFour.lean`.

**Who wrote it.** Apart from the copied third-party files (see Licence), AI systems wrote the Lean statements and proofs. The paper has a statement on the use of AI systems.

**Where the files come from.** The files here are an extract of a private working repository and were first published on 27 December 2026, except 23 files that were added for version 2 of the paper (22 Lean files and `NamelessShapes/Specification.md`). For version 2 we also changed 47 of the earlier Lean files: 45 of them only in their comments, and `PrintedStatements.lean` and `PrintedSolution.lean` also in the code, for Theorem 4.3 and Corollaries 4.4 to 4.6. The tables, the texts and the comments and messages of `check.sh` changed too. The history of that repository, and the larger files from which many files of `Library/` were taken, are not public.

**Then see [VERIFY.md](VERIFY.md).** For each main theorem it has the informal statement, the Lean name, the exact Lean statement, the definitions in words, the axioms, the hypotheses, the version and the commands. GitHub can show the long files `VERIFY-STATEMENTS.md`, `VERIFY-DEFINITIONS.md` and `NamelessShapes/CORRESPONDENCE.md` as plain text, without working links; open them in a Markdown viewer on your own computer.

**Paper.** W. J. Cahill, *Projective realization spaces of unlabeled polytopes and equivariant universality*, December 2026, version 2, DOI of all versions [10.5281/zenodo.25703661](https://doi.org/10.5281/zenodo.25703661). It is the third of three papers on prescribed realizations of polytopes.
**Release:** `shape-spaces-v2`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## New in version 2 of the paper

Version 2 of the paper adds nine numbered statements. This release has a proof of each of them; the release `shape-spaces-v1` does not. The statements of version 1 have their numbers and their Lean proofs as before.

| Statement | What it says | Lean theorem, in `NamelessShapes/` |
|---|---|---|
| Theorem 4.3 | fields of realization for actions of a finite group of matrices over a real number field | `NamelessShapes.Solution.theorem_4_3_print` in `PrintedSolution.lean`; `NamelessShapes.Fields.theorem_F` in `Fields/TheoremF.lean`; `NamelessShapes.Fields.fields_with_group` in `Fields/FieldsWithGroup.lean` |
| Corollary 4.4 | projectively unique polytopes with a given least field and a given group of matrices without reflections | `NamelessShapes.Solution.corollary_4_4_print` in `PrintedSolution.lean`; `NamelessShapes.Fields.corollary_F1` in `Fields/OnePoint.lean`; `NamelessShapes.Fields.one_point` in `Fields/OnePoint.lean`; `NamelessShapes.Fields.fields_one_point` in `Fields/OnePoint.lean` |
| Corollary 4.5 | every finite group and every real number field together, for `d ≥ max(4, |G| - 1)` | `NamelessShapes.Solution.corollary_4_5_print` in `PrintedSolution.lean`; `NamelessShapes.Fields.corollary_F2` in `Fields/EveryGroup.lean` |
| Corollary 4.6 | the least dimension for the groups `(ℤ/2)^r`, with a given least field | `NamelessShapes.Solution.corollary_4_6_print` in `PrintedSolution.lean`; `NamelessShapes.Fields.corollary_F3` in `Fields/EveryGroup.lean` |
| Corollary 5.2 | for `d ≥ 5` every regular map between two non-empty basic sets occurs without names | `NamelessShapes.RegularMaps.regular_maps_without_names` in `RegularMapsWithoutNames.lean` |
| Theorem 8.16 | a marked polygon that the whole group preserves, for `d = 4`: the condition is sufficient, and exact for a compact set | `NamelessShapes.KeptExact.kept_if` in `KeptExact.lean`; `NamelessShapes.KeptExact.kept_iff` in `KeptExact.lean` |
| Lemma 8.17 | the normal form of the polygons | `NamelessShapes.KeptExact.normal_form` in `KeptLemmas.lean` |
| Lemma 8.18 | the carrier with the polygon | `NamelessShapes.KeptExact.carrier_of_polygons` in `KeptLemmas.lean`; `NamelessShapes.KeptExact.alpha_apply` in `KeptLemmas.lean` |
| Theorem 8.19 | a reflection reverses a line through each class that it fixes, apart from two exceptions | `NamelessShapes.Reflections.reversed_lines_fixed` in `ReversedLinesFixedShapes.lean` |

Each of them has its row in `NamelessShapes/CLAIMS.tsv`, its printed text and the Lean statement in `NamelessShapes/CORRESPONDENCE.md`, and its axioms and definitions in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), under the same number. The files `KeptTools.lean`, `KeptHub.lean`, `KeptTable.lean`, `KeptCarrier.lean` and `KeptNormal.lean` hold steps of the proof of Theorem 8.16. The folder `Fields/` holds the proofs of Theorem 4.3 and Corollaries 4.4 to 4.6; the last part of `PrintedStatements.lean` states these four with Mathlib and the definitions of `Challenge.lean` only.
The Lean statements of all nine were compared with the print by AI readers who did not see the proofs. Theorem 4.3, Corollaries 4.4, 4.5, 4.6 and 5.2 and Theorems 8.16 and 8.19 say the same as the print. Lemmas 8.17 and 8.18 say more: they do not need that `S` is a basic set. For 4.3 to 4.6 the readers saw the theorems of `Fields/`; Lean derives the printed forms from them. The entries in `CORRESPONDENCE.md` have the details.

## Check

You need Linux (macOS not tested), `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/shape-spaces-lean
cd shape-spaces-lean
git checkout shape-spaces-v2    # the tag of the release
# the hash step: it must print the six lines of VERIFY.md, Section 4
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library NamelessShapes; do echo "$(git rev-parse "shape-spaces-v2:$f")  $f"; done
lake exe cache get               # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh NamelessShapes
```

**Do not leave out the hash step.** `check.sh` does not compare the statements of theorems with `VERIFY.md`; the hash step does. If a file has a changed statement together with a proof of it, `check.sh` can still pass. The six hashes are in [VERIFY.md, Section 4](VERIFY.md#4-commit-toolchain-and-versions).

`check.sh` stops at the first failure and ends with the line `CHECK PASS: NamelessShapes`. It does three things:

1. It builds `NamelessShapes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles 884 Lean files. We measured 27 minutes on a busy machine with 16 processors, and 5.8 GB of disk for the build. This was for an earlier copy, which had 872 of these files; the 12 files that came later add little. The compiled Mathlib and its packages need 7.4 GB more, and the Lean toolchain 3.1 GB. The download cache of Mathlib, in `~/.cache/mathlib`, needs 0.5 GB more (465 MB).

## Files

In `NamelessShapes/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the paper; for standard notions also with the usual definition from general knowledge (no book page was opened) |
| `Specification.md` | one page with the definitions of the basic notions, the statements of the main theorems, of Theorem 4.3 and of Corollaries 4.4 to 4.6, and their axioms |
| `Challenge.lean` | the main theorems as propositions, Theorems C and D and Corollary 1.2 in a weaker form; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `PrintedStatements.lean` | Theorem C, Theorem D and Corollary 1.2 in the full printed form (`Challenge.lean` has weaker forms of these three), and Theorem 4.3 and Corollaries 4.4 to 4.6 |
| `PrintedSolution.lean` | a proof of each proposition of `PrintedStatements.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | Examples 6.2 and 7.1 with their proofs; Examples 6.4 and 6.5 are in `ReflectionFreeGroups.lean` and `SphereCovering.lean` |
| `Fields/` | Theorem 4.3 and Corollaries 4.4 to 4.6 (fields of realization) with their proofs |
| `DefinitionTies.lean` | five checks of the definitions of `Challenge.lean`: the classes without names, the action on the classes, and basic maps |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints |
| the other `.lean` files (66) | further statements of the paper with their proofs; `CORRESPONDENCE.md` names the file of each |

**Proofs in words.** The first comment of a file has the proof in words (block `HAND PROOF`) and the meaning of its theorems (block `STATEMENTS` or `FIDELITY`). In some files of `Library/` the proof in words stands before each theorem instead. The files of `Library/ThirdParty/` have the comments of their authors and no such block.
The words FAITHFUL, SAME, STRONGER and WEAKER in these comments are verdicts of readers who compared the Lean statement with the printed text and did not see its proof; the first part of `CORRESPONDENCE.md` explains the words. These readers were AI systems. They do not replace your own reading of `Challenge.lean` and `PrintedStatements.lean`.

Theorems C and D and Corollary 1.2 have in `Challenge.lean` a form that says less than the print. `PrintedStatements.lean` states the printed forms, with Mathlib and the definitions of `Challenge.lean` only, and `PrintedSolution.lean` proves them; Section 1 of `VERIFY.md` has them. Theorem 4.3 and Corollaries 4.4 to 4.6 are in the same two files.

**Results of other papers.** `Library/` also has theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets*, reference [15] of the paper ([MF] in the files here; DOI [10.5281/zenodo.25703597](https://doi.org/10.5281/zenodo.25703597)), and steps of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, reference [14] ([PU] in the files here; DOI [10.5281/zenodo.25703394](https://doi.org/10.5281/zenodo.25703394)). They are here because the proofs use them.

**Names.** Short names such as `PT4`, `PU6`, `PL.N1`, `PL.N2` and `Short4` are namespaces of the library. They have no meaning in the paper.
In `Statements.lean` the names `thm_C`, `thm_D`, `thm_B` and `thm_A` are the printed Theorems A, B, C and D, in this order; `thm_E` is Theorem E. The names in `Challenge.lean`, `PrintedStatements.lean` and the two solution files have the printed letters and numbers. In `Fields/` the names `theorem_F`, `corollary_F1`, `corollary_F2` and `corollary_F3` are Theorem 4.3 and Corollaries 4.4, 4.5 and 4.6.

Most files of `Library/` are parts of larger files. A comment in such a file says so.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis), `hypothesis` (this published theorem; it has no proof here). The column `assumptions` names it.

**One proof is borrowed in part.** The paper cites the triangulation theorem of Łojasiewicz as Theorem 6.1. It has a proof here: the triangulation of a compact semialgebraic set is a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers), and the step from closed sets to the printed form is in `NamelessShapes/Triangulation.lean`.

**One claim rests on a published theorem that is not proved here.** The paper says after Theorem A that every closed surface occurs. The Lean theorem `NamelessShapes.Remarks.closed_surface` has the hypothesis `rado`: closed surfaces can be triangulated (T. Radó, 1925). No numbered statement of the paper has such a hypothesis.

## Citation

`CITATION.cff` has the data for a citation of the paper and of this release.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `shape-spaces-v2`. `git rev-parse 'shape-spaces-v2^{commit}'` prints its commit. The tag `shape-spaces-v1` is the release for version 1 of the paper.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
159 files are, or contain, changed copies from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti), from PaperLib (https://github.com/google-deepmind/formal-papers) or from Formal Papers 2026 (https://github.com/google-deepmind/formal-papers-2026), all under the Apache License 2.0. The comments of each of these files name the source.
The copies from Formal Papers 2026 are `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean`, by Yu Wang and contributors.
