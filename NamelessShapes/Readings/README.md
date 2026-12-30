# Readings of the Lean statements by AI systems

`main-statements/` has the readings of the ten main statements; they came with release `shape-spaces-v2.2`, and its own `README.md` describes them. The rest of this file is about the statements that release `shape-spaces-v2.1` added.

Lean checks proofs. It cannot say whether a Lean statement says what the paper says. For the statements here an AI system that had not written them compared the two texts, without the proofs. Each folder has what it saw (`CLAIM.md`, the printed text; `STATEMENTS.lean.txt`, the Lean statements with `sorry` in the place of the proofs) and what it wrote (`READING.md`). These are not checks by a person. The files with the ending `.txt` are not part of the build. We left out the parts on other papers of the author and the remarks on folders of the working repository. In `only-the-centre/CLAIM.md` the sentence on `only_the_identity` was made more exact after the reading, as the reader asked.

| Folder | Theorems | Verdict | Where the verdict is on a smaller scope |
|---|---|---|---|
| `text-without-numbers` | `shape_spaces_are_basic_sets`, `spaces_with_names` | FAITHFUL | |
| | `odd_star_symmetry` | FAITHFUL | |
| | `end_point_is_centre` | FAITHFUL | |
| | `odd_actions`, `odd_shapes` | FAITHFUL-ON-SCOPE | finite groups; no theorem for the words "in general of another polytope" |
| | `rank_le_dimension`, `interval_rank` | FAITHFUL | |
| | `oriented_shapes` | FAITHFUL-ON-SCOPE | `d ≥ 1`; the determinant of the vertices of a flag, which the print names, is in no theorem |
| | `fixed_points_basic`, `basic_maps_fixed_points`, `star_four_legs` | FAITHFUL-ON-SCOPE | "some basic maps" is a finite family |
| `only-the-centre` | `only_the_centre` | FAITHFUL | |
| | `only_the_identity` | not printed | it speaks of the permutation of the vertices only |
| `definition-ties` | `topology_unlabeled`, `same_class_unlabeled` | FAITHFUL | |
| | `clause_is_printed` | FAITHFUL-ON-SCOPE | not in it: the action is by homeomorphisms (that is `aut_acts_by_homeomorphisms`) |
| | `graph_homeo` | FAITHFUL-ON-SCOPE | for some auxiliary map, not for each one; the example with the square roots is not in it |

The verdicts on the other numbered statements of the paper are in `../CORRESPONDENCE.md` and in the first comments of the Lean files; the texts of those readings are not in this repository.
No reader has compared these four printed forms with the paper without their comments: `theorem_4_3_print`, `corollary_4_4_print`, `corollary_4_5_print` and `corollary_4_6_print`. Lean derives them from theorems that were read.
