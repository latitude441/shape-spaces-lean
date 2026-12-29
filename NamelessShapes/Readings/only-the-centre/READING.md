# Blind statement reading, 28 December 2026

An AI system wrote this reading. It saw `CLAIM.md` and `STATEMENTS.lean.txt` of this folder, and the definitions that they use in `Challenge.lean` and `FigureOne.lean`, and no proof. It did not write the statements or the proofs. The printed sentence is the one quoted in `CLAIM.md`. This is not a check by a person.
FAITHFUL: the Lean theorem says what the quoted sentence says. FAITHFUL-ON-SCOPE: it is a correct form of a part of it; the line "Scope" says which part. UNFAITHFUL: it says something else.

Verdict: FAITHFUL

## only_the_centre, clause by clause

| Print | Lean | Result |
|---|---|---|
| the space on the right of the figure | ShapeSpace₀ v, homeomorphic to Star 3, for each v with IsProofPolytope | same; the Lean text covers each polytope that the proof can give |
| the whole space is an open neighbourhood of each of its points | U = univ, IsOpen U, p in U, U homeomorphic to Star 3 | same; the last part ties it to the star |
| only the centre is the class of a realization with such a symmetry | HasSymmetryOfOrderTwo p if and only if H p = pt 0 o | same; both directions are stated |
| the condition on the centre is needed | a point p without such a symmetry exists | same, together with the clause on U |

## Attempts to break it

1. Empty statement: no. The first clause gives such polytopes with more than N vertices for each N.
2. Order two on the names against order two of the projective map: equivalent. A projective map of order two that fixes all vertices has equal positive factors, so it is the identity. In the other direction, a map that induces a permutation of order two can be rescaled on the independent summands of the vertex vectors to a map of order two.
3. Positive factors in IsProjIso: correct. They say that the hyperplane sent to infinity misses the polytope.
4. Dependence on H or on the leg 0: none. H is arbitrary, and all points (k, 0) are one point of Star 3.
5. "Exists a realization in the class" against "each realization in the class": equivalent, because a projective isomorphism conjugates the symmetry.
6. The identity counted as a symmetry: excluded by s ≠ 1.

## only_the_identity (extra, not printed)

It says that the permutation of the vertices is the identity. For symmetries of finite order this is the same as "the projective map is the identity". For a map of infinite order that fixes each vertex, the Lean text says nothing. This does not touch the printed sentence.

## Limits of this reading

- CLAIM.md does not quote Corollary 6.7. The words "the condition on the centre" were read as: the point is the centre of an open neighbourhood that is homeomorphic to a star.
