# Claim: only the centre of the star in Figure 1 has a projective symmetry of order two

Source: the paper, after Corollary 6.7.

Status: proved. The sentence is true as printed. No correction is necessary.

Theorem: `NamelessShapes.PrintedSentences.only_the_centre` (`NamelessShapes/OnlyTheCentre.lean`).

Printed:

```tex
The condition on the centre is needed: in Figure~\ref{fig:star} the whole space on the right is an open neighbourhood of each of its points, but only the centre is the class of a realization with such a symmetry.
```

"Such a symmetry" is, from the paragraph before it, "a projective symmetry of order two".

Extra, not printed: `NamelessShapes.PrintedSentences.only_the_identity`. At the other points each projective symmetry of a realization induces the identity on the vertices.

## Notes for a reader

- The polytope of the figure is `Figure.IsProofPolytope` of the file `NamelessShapes/FigureOne.lean`, the same words as in the theorem `figure_one` on the caption. The proof of Theorem C makes choices, so the theorem holds for each polytope that the proof can give. Its first clause says that such polytopes exist with more than N vertices for each N.
- `HasSymmetryOfOrderTwo` is the only new definition. `cover`, `pt`, `o` are in `FigureOne.lean`; the spaces, `Star`, `Aut`, `cls₀` and `IsProjIso` are in `Challenge.lean`. `pt 0 o` is the centre.
- The theorem holds for each homeomorphism H from the space without names to the star with three legs, not only for the one of the caption.
- Last clause: a point that is not the class of a realization with such a symmetry exists. So the condition on the centre is necessary.
