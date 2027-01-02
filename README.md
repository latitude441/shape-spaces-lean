# Lean proofs for "Projective realization spaces of unlabeled polytopes and equivariant universality"

Lean 4 proofs of the theorems of the paper *Projective realization spaces of unlabeled polytopes and equivariant universality* by W. J. Cahill. The statements are in `NamelessShapes/`. The proofs use `Library/`, which holds only the 796 files that this paper needs.

**To judge the claims, read `Challenge.lean`.** It states 12 theorems, with Mathlib as the only import. Eleven are statements of the paper: Theorems A to E and 8.9, Corollaries 1.1 to 1.4, and the sentence that condition (1.1) of Theorem D cannot be dropped. None of them says less than the print; Corollary 1.2, Theorem E and the sentence on (1.1) say more. The twelfth, Corollary 4.5, is not in the paper. It comes from a longer edition of the paper that is not public; the section "Statements from a longer edition" has the details. `Solution.lean` proves them, and `lake comparator --config comparator.json` checks that the two files agree. Theorem 4.3 and Corollaries 4.4 and 4.6 of the longer edition are stated in `NamelessShapes/PrintedStatements.lean` and are not part of this comparison. The other statements of Sections 5 to 8 are in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), beside the printed text.

**The files behind it.** `NamelessShapes/Challenge.lean` (311 lines) has the definitions and the main theorems as propositions, `NamelessShapes/PrintedStatements.lean` (197 lines) has the full printed forms of Theorems C and D and of Corollary 1.2, and Theorem 4.3 and Corollaries 4.4 to 4.6 of the longer edition, and `AuditExtra/Challenge.lean` (97 lines) states the theorem on nine vertices and gives each main statement one name. The definitions in the root `Challenge.lean` are the same as in these three files.

**The theorem on nine vertices** (Theorem 8.9) says: if an affine reflection maps the set of the vertices of a realization of a 4-polytope onto itself, and the component of its class is compact, then the polytope is projectively unique and has at most nine vertices; nine is attained. The Lean statement is `AuditExtra.Challenge.Theorem_8_9`, and `AuditExtra.Solution.Theorem_8_9` proves it. The proof uses `NamelessShapes.Reflections.mirror_compact_four` and `NamelessShapes.Reflections.nine_attained` in `NamelessShapes/MirrorDimensionFour.lean`. Releases before `shape-spaces-v2.2` have only these two theorems and no single statement. The comparison program of `VERIFY.md`, Section 5, now covers this theorem too.

**Who wrote it.** Apart from the copied third-party files (see Licence), AI systems wrote the Lean statements and proofs. The paper has a statement on the use of AI systems.

**Where the files come from.** The files here are an extract of a private working repository and were first published on 27 December 2026, except 23 files that were added for the longer edition of the paper (22 Lean files and `NamelessShapes/Specification.md`). For the longer edition we also changed 47 of the earlier Lean files: 45 of them only in their comments, and `PrintedStatements.lean` and `PrintedSolution.lean` also in the code, for Theorem 4.3 and Corollaries 4.4 to 4.6. The tables, the texts and the comments and messages of `check.sh` changed too. The releases `shape-spaces-v2.1` and `shape-spaces-v2.2` are for the same edition. `shape-spaces-v2.1` adds five Lean files and the folder `NamelessShapes/Readings/`, and it changes one earlier Lean file, `DefinitionTies.lean`, in its comment only. `shape-spaces-v2.2` adds the four Lean files of `AuditExtra/` and changes no Lean file of the releases before it. The history of that repository, and the larger files from which many files of `Library/` were taken, are not public.

**Then see [VERIFY.md](VERIFY.md).** For each main theorem it has the informal statement, the Lean name, the exact Lean statement, the definitions in words, the axioms, the hypotheses, the version and the commands. The guide has three more parts: `VERIFY-STATEMENTS.md`, `VERIFY-ADDED.md` and `VERIFY-DEFINITIONS.md`. [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md) lists the mathematical sentences of the longer edition that have no number, and says for each one if it is formalized. GitHub can show the long files `VERIFY-STATEMENTS.md`, `VERIFY-DEFINITIONS.md` and `NamelessShapes/CORRESPONDENCE.md` as plain text, without working links; open them in a Markdown viewer on your own computer.

**Paper.** W. J. Cahill, *Projective realization spaces of unlabeled polytopes and equivariant universality*, January 2027, version 2, DOI of all versions [10.5281/zenodo.25703661](https://doi.org/10.5281/zenodo.25703661). The link opens the newest version that is public. As long as version 2 is not public there, it opens version 1. The two versions have the same numbered statements; version 2 corrects some sentences, figures and proofs. Corollary 4.5 and eight more statements that are proved here are in neither of them; they come from a longer edition that is not public.
**Release:** `shape-spaces-v2.7`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## New in release `shape-spaces-v2.7`

Only texts changed, on 1 January 2027. They now say that the author compared the formal statements of the main theorems with the printed ones. All Lean files, the settings and `check.sh` are those of `shape-spaces-v2.6`, byte for byte.

## Release `shape-spaces-v2.6`

In that release only texts changed. `formalization.yaml` now says that the longer edition cannot be confirmed from outside and that no priority is claimed from it. All Lean files, the settings and `check.sh` are those of `shape-spaces-v2.5`, byte for byte.

## Release `shape-spaces-v2.5`

In that release only texts changed. `formalization.yaml` now has the longer edition and the article of Adiprasito and Ziegler (2015) as sources, and `README.md`, [VERIFY.md](VERIFY.md) and [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md) name the longer edition more exactly. The date of version 2 of the paper is now January 2027, and some sentences on the versions of the paper, on earlier releases and on the builds are corrected. The comments inside the `.lean` files are now under the Apache License 2.0, as the code is; before, the licence text put those that are not copied under CC BY 4.0. All Lean files, the settings and `check.sh` are those of `shape-spaces-v2.4`, byte for byte.

## Release `shape-spaces-v2.4`

That release has no new theorem. Two things were different for a reader.

- **No compared statement says less than the print now.** In `shape-spaces-v2.3` the root file `Challenge.lean` had Theorems C and D and Corollary 1.2 in forms that say less than the print. It now has the printed forms, and it also has Theorem 8.9 and, from the longer edition, Corollary 4.5. So `lake comparator` checks 12 theorems in the place of 10. Each of them was already proved in `NamelessShapes/` or `AuditExtra/`; `Solution.lean` names the proof.
- **Cleaner files.** The switch `backward.privateInPublic` is gone from all Lean files, and so is a display option in one file. In the comments, "Reader verdict" is now "AI reader verdict". `lake build` now builds `AuditExtra`, `Challenge` and `Solution` too. The licence of the texts is now `NamelessShapes/LICENSE-TEXT.md`. `formalization.yaml` has the sources, the copied files and the differences from the print.

Apart from `Challenge.lean` and `Solution.lean` in the root folder, no statement and no proof changed. Section 5 of the `VERIFY.md` of that release says what was run on it.

## Release `shape-spaces-v2.3`

That release has no new theorem. All Lean files became modules of the module system of Lean, with public imports and one public section; nothing else in the 893 files of `shape-spaces-v2.2` was changed. `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` in the root folder are new, for the Palomar registry. On 31 December 2026 all 895 files were compiled and `lake comparator` accepted the 10 theorems of `Solution.lean`. `check.sh`, the comparison of 32 statements and `leanchecker` were not run on that release.

## Release `shape-spaces-v2.2`

That release has no new claim. It makes the comparison between the paper and the Lean statements easier to check.

- **The theorem on nine vertices has one Lean statement.** Theorem 8.9 is `Theorem_8_9` in `AuditExtra/Challenge.lean`, with a proof in `AuditExtra/Solution.lean`. The last clause, that nine is attained, is now proved for the product of every two triangles; `nine_attained` has it for one triangle.
- **One comparison for all main statements.** The comparison program of [VERIFY.md, Section 5](VERIFY.md#5-how-to-repeat-the-check), covers 32 Lean theorems. These are, for the paper, Theorems A to E, Corollaries 1.1 to 1.4, Theorem 8.9 and the sentence that (1.1) is needed, and, for the longer edition, Theorem 4.3 and Corollaries 4.4 to 4.6.
- **Two new readings of the main statements**, by AI readers from two makers that did not see the proofs. Each of them found all seven statements that we had changed on purpose. For the ten true statements one reader found no difference. The other one found one: the Lean form of Corollary 1.2 has fewer hypotheses than the print, so it says more. [NamelessShapes/Readings/main-statements/](NamelessShapes/Readings/main-statements/README.md) has what they saw and wrote, and also the verdicts of a first round, in which some conventions of the paper were missing. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements.
- **A list of all mathematical sentences without a number**, with the 32 that are not formalized and the 5 that are formalized only in part: [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md). In the earlier releases this list was shorter and not complete.
- **A corrected table of claims.** `CLAIMS.tsv` now names the theorems of `Solution.lean` in the rows of the main statements, and it has three rows more, for theorems that were in the files but not in the table: after Theorem 8.1, in Section 8.5 and after Question 9.2.
- **Tests of the definitions.** `AuditExtra/Sanity.lean` has, for the definitions under the main statements, examples that they accept and examples that they reject. `AuditExtra/Witness.lean` shows that the hypotheses of the main statements can be satisfied.

## Release `shape-spaces-v2.1`

That release added Lean proofs of claims that the paper makes in its text without a number.

| Place in the paper | What it says | Lean theorem, `NamelessShapes.PrintedSentences.` | File, in `NamelessShapes/` | AI reader's verdict |
|---|---|---|---|---|
| abstract, Section 1.1 | the shape spaces with names are, up to homeomorphism, exactly the non-empty basic sets | `shape_spaces_are_basic_sets`, `spaces_with_names` | `ShapeSpacesAndBasicSets.lean` | FAITHFUL |
| after Corollary 6.7 | the centre of a star with an odd number of legs is the class of a realization with a projective symmetry of order two | `odd_star_symmetry`, `end_point_is_centre` | `ShapeSpacesAndBasicSets.lean` | FAITHFUL |
| after Corollary 6.7 | in Figure 1 only the centre is such a class | `only_the_centre`; not printed: `only_the_identity` | `OnlyTheCentre.lean` | FAITHFUL |
| after Corollary 6.7 | free actions and groups of odd order give no new space | `odd_actions`, `odd_shapes` | `ShapeSpacesAndBasicSets.lean` | SMALLER SCOPE: without the words "in general of another polytope" |
| after Question 9.2 | the number `q(X)` is at most the dimension of the complex, and `q([0,1]) = 1` | `rank_le_dimension`, `interval_rank` | `SignQuotients.lean` | FAITHFUL |
| after Question 9.12 | with names, the maps that preserve the orientation give two copies of the shape space | `oriented_shapes` | `OrientedShapes.lean` | SMALLER SCOPE: the determinant of a flag that the print names is in no theorem |
| after Question 9.14 | the condition on the fixed points is necessary, and the star with four legs does not satisfy it | `fixed_points_basic`, `basic_maps_fixed_points`, `star_four_legs` | `SignQuotients.lean`, `StarFourLegs.lean` | SMALLER SCOPE: "some basic maps" is a finite family |

The readers were AI systems that had not written the statements and did not see the proofs. `NamelessShapes/Readings/` has what they saw and wrote, also for the definitions tested in `DefinitionTies.lean`. [VERIFY-ADDED.md](VERIFY-ADDED.md) has the exact statements. Not every remark of the paper is in Lean: [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md) has the list.

## Statements from a longer edition

There is a longer edition of the paper, dated December 2026, which is not public. It has nine numbered statements that are not in the paper, neither in version 1 nor in version 2. The table lists them. All releases from `shape-spaces-v2` on have a proof of each of them; the release `shape-spaces-v1` does not. All other numbered statements have the same numbers in the paper and in the longer edition.

The other pages of this repository and the comments of the Lean files were written beside the longer edition. Where they give the number or the printed text of one of these nine statements as that of the paper, they mean the longer edition. `TEXT-WITHOUT-NUMBERS.md` lists the sentences of the longer edition.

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
The Lean statements of all nine were compared with the text of the longer edition by AI readers who did not see the proofs. Theorem 4.3, Corollaries 4.4, 4.5, 4.6 and 5.2 and Theorems 8.16 and 8.19 say the same as that text. Lemmas 8.17 and 8.18 say more: they do not need that `S` is a basic set. For 4.3 to 4.6 the readers saw the theorems of `Fields/`; Lean derives the printed forms from them. The entries in `CORRESPONDENCE.md` have the details.

## Check

You need Linux (macOS not tested), `git`, `curl`, `bash`, 17 GB of disk and [elan](https://github.com/leanprover/elan), the installer of Lean. If you do not have elan:

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
. ~/.elan/env        # or open a new shell; without this the shell does not find `lake`
```

elan then installs the Lean version that `lean-toolchain` names. The check:

```bash
git clone https://github.com/latitude441/shape-spaces-lean
cd shape-spaces-lean
git checkout shape-spaces-v2.7    # the tag of the release
# the hash step: it must print the eleven lines of VERIFY.md, Section 4
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain comparator.json formalization.yaml Challenge.lean Solution.lean Library NamelessShapes AuditExtra; do echo "$(git rev-parse "shape-spaces-v2.7:$f")  $f"; done
git status --porcelain            # must print nothing: your files are those of the tag
lake exe cache get               # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh NamelessShapes      # about 25 minutes; step 1 prints nothing until it ends
```

**Step 1 of `check.sh` is silent.** Its output goes to a file. To follow it, use a second shell: `tail -f .lake/build-NamelessShapes.log`. The log has hundreds of warnings, for example that a hypothesis is not used. They are harmless; an error stops the check.

**Do not leave out the hash step.** It reads the tag, and `git status` compares your files with the tag; a ZIP download has no tag, so use `git clone`. `check.sh` does not compare the statements of theorems with `VERIFY.md`; the hash step does. If a file has a changed statement together with a proof of it, `check.sh` can still pass. The eleven hashes are in [VERIFY.md, Section 4](VERIFY.md#4-commit-toolchain-and-versions).

`check.sh` stops at the first failure and ends with the line `CHECK PASS: NamelessShapes`. It does three things:

1. It builds `NamelessShapes/`, `AuditExtra/` and the files of `Library/` that they import.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv`, `Solution.lean` and `AuditExtra/`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

**Two stronger checks** are in [VERIFY.md, Section 5](VERIFY.md#5-how-to-repeat-the-check): `lake comparator` compares the main theorems with `Challenge.lean`, `PrintedStatements.lean` and `AuditExtra/Challenge.lean`, and `leanchecker` runs the kernel again on all compiled files. Both are optional. In a container `lake comparator` usually cannot start its sandbox; Section 5 says what to do then.

**What it needs** (measured on 28 December 2026 on a busy shared machine with 32 processors, Ubuntu 22.04, all from an empty folder, with `LEAN_NUM_THREADS=8`):

| | Release `shape-spaces-v2` (884 Lean files) |
|---|---|
| Time | `lake exe cache get`: 82 seconds, with the download of Lean. `check.sh`: 23 minutes (1356 seconds) |
| Memory | up to 5.8 GB for one Lean process, and up to 20 GB for all processes together at one moment. This is resident memory; it counts the compiled Mathlib, which the processes share, once for each of them |
| Disk | 17 GB in all: the build 5.5 GB, Mathlib and its packages 7.3 GB, Lean 3.1 GB in `~/.elan`, the download cache 0.5 GB in `~/.cache/mathlib` |

For release `shape-spaces-v2.2` we built all 893 Lean files, with `LEAN_NUM_THREADS=4`, on a machine that many other programs used at the same time: the 889 files of `Library/` and `NamelessShapes/` took about one hour, with one interruption after which the build went on, and the four files of `AuditExtra/` took less than one minute. So we have no build of all files of that release from an empty folder without a stop. We have one for the Lean files of `shape-spaces-v2.5`, which are those of this release: all 895 Lean files in 31 minutes, with `LEAN_NUM_THREADS=10`, on a rented machine that ran other builds at the same time.

**Fewer processors or less memory.** `LEAN_NUM_THREADS=4 bash check.sh NamelessShapes` runs at most four Lean processes at one time. It takes longer. Without this line Lean uses all processors of the machine, and each process needs its own memory. We did not test a machine with 16 GB.

## Files

Beside `NamelessShapes/` and `Library/`:

| File or folder | Content |
|---|---|
| `Challenge.lean` | the 12 compared statements, 11 of the paper and Corollary 4.5 of the longer edition, with all definitions, from Mathlib only; each proof is `sorry` |
| `Solution.lean`, `comparator.json` | the same 12 statements with their proofs, and the settings of the comparison |
| `AuditExtra/Challenge.lean` | Theorem 8.9 as one statement, and one name for each other main statement |
| `AuditExtra/Solution.lean` | a proof of each of them |
| `AuditExtra/Sanity.lean`, `AuditExtra/Witness.lean` | tests of the definitions and of the hypotheses; they are not claims of the paper |
| `TEXT-WITHOUT-NUMBERS.md` | the mathematical sentences of the longer edition without a number, formalized or not |

In `NamelessShapes/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper and of the longer edition, and claims in the text without a number: printed number, label, Lean name, the theorem that the comparison program checks (column `challenge`), status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the paper; for standard notions also with the usual definition from general knowledge (no book page was opened) |
| `Specification.md` | one page with the definitions of the basic notions, the statements of the main theorems, of Theorem 4.3 and of Corollaries 4.4 to 4.6, and their axioms |
| `Readings/` | what the readers of the ten main statements and of the statements of release `shape-spaces-v2.1` saw and wrote |
| `Challenge.lean` | the main theorems as propositions, Theorems C and D and Corollary 1.2 in a weaker form; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `PrintedStatements.lean` | Theorem C, Theorem D and Corollary 1.2 in the full printed form (`Challenge.lean` has weaker forms of these three), and Theorem 4.3 and Corollaries 4.4 to 4.6 of the longer edition |
| `PrintedSolution.lean` | a proof of each proposition of `PrintedStatements.lean` |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | Examples 6.2 and 7.1 with their proofs; Examples 6.4 and 6.5 are in `ReflectionFreeGroups.lean` and `SphereCovering.lean` |
| `Fields/` | Theorem 4.3 and Corollaries 4.4 to 4.6 (fields of realization) with their proofs |
| `DefinitionTies.lean` | five checks of the definitions of `Challenge.lean`: the classes without names, the action on the classes, and basic maps |
| `ShapeSpacesAndBasicSets.lean`, `OnlyTheCentre.lean`, `SignQuotients.lean`, `OrientedShapes.lean`, `StarFourLegs.lean` | the claims in the text that release `shape-spaces-v2.1` adds, with their proofs |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints |
| the other `.lean` files (66) | further statements of the paper with their proofs; `CORRESPONDENCE.md` names the file of each |

**Proofs in words.** The first comment of a file has the proof in words (block `HAND PROOF`) and the meaning of its theorems (block `STATEMENTS` or `FIDELITY`). In some files of `Library/` the proof in words stands before each theorem instead. The files of `Library/ThirdParty/` have the comments of their authors and no such block.
The words FAITHFUL, SAME, STRONGER and WEAKER in these comments are verdicts of readers who compared the Lean statement with the printed text and did not see its proof; the first part of `CORRESPONDENCE.md` explains the words. These readers were AI systems. They do not replace your own reading of `Challenge.lean` and `PrintedStatements.lean`.

Theorems C and D and Corollary 1.2 have in `NamelessShapes/Challenge.lean` a form that says less than the print; the root `Challenge.lean` has the printed forms. `PrintedStatements.lean` states the printed forms, with Mathlib and the definitions of `Challenge.lean` only, and `PrintedSolution.lean` proves them; Section 1 of `VERIFY.md` has them. Theorem 4.3 and Corollaries 4.4 to 4.6 are in the same two files.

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
- This repository: the tag `shape-spaces-v2.7`. `git rev-parse 'shape-spaces-v2.7^{commit}'` prints its commit. The tags `shape-spaces-v2.6`, `shape-spaces-v2.5` and `shape-spaces-v2.4` are the three releases before it, with the same Lean files. The tags `shape-spaces-v2`, `shape-spaces-v2.1`, `shape-spaces-v2.2` and `shape-spaces-v2.3` are earlier releases for the longer edition of the paper, and `shape-spaces-v1` is the first release, which version 1 of the paper names. Version 2 of the paper names `shape-spaces-v2.6` or `shape-spaces-v2.7`; these two differ only in texts.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`NamelessShapes/LICENSE-TEXT.md`). The comments inside the `.lean` files are under the Apache License 2.0 too, as the code is.
159 files are, or contain, changed copies from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti), from PaperLib (https://github.com/google-deepmind/formal-papers) or from Formal Papers 2026 (https://github.com/google-deepmind/formal-papers-2026), all under the Apache License 2.0. The comments of each of these files name the source.
The copies from Formal Papers 2026 are `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean`, by Yu Wang and contributors.
