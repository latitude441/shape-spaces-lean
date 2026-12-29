# Blind statement reading, 28 December 2026

An AI system wrote this reading. It saw `CLAIM.md` and `STATEMENTS.lean.txt` of this folder, and the definitions of `Challenge.lean` that they use, and no proof. It did not write the statements or the proofs. This is not a check by a person.
FAITHFUL: the Lean theorem says what the quoted sentence says. FAITHFUL-ON-SCOPE: it is a correct form of a part of it; the line "Scope" says which part. UNFAITHFUL: it says something else.

Input: 7 items (4 to 10), 12 theorems. The numbers are those of `CLAIM.md`.

Verdict 4: FAITHFUL
All dimensions and all finite label sets in the first half; all non-empty basic sets, all d >= 4 and any lower bound for the number of vertices in the second half; the "exactly" is the equivalence `spaces_with_names`.

Verdict 5: FAITHFUL
All d, all odd m (m = 1 included), the centre is sent to the centre. The symmetry is a permutation s != 1 with s^2 = 1 that a projective map induces, and that map is a sign change != 1.

Verdict 6: FAITHFUL
Both end points; the star has one leg, and 1 is odd. The statement is about the space [0,1] itself; that [0,1] is some M_0(P) is not in it (it is part of the fourth clause of `Theorem_B` in Challenge.lean).

Verdict 7: FAITHFUL-ON-SCOPE
Scope: finite groups, and all of the sentence except the clause "in general of another polytope (Example)". No theorem says that the two polytopes differ or must differ in some case. Free actions and odd order are both covered, for actions on basic sets and for Aut(P) on M(P).

Verdict 8: FAITHFUL
`leastRank` is the least r; the value 0 that Lean gives to an empty set of r cannot mislead, because each theorem also gives a presentation with the stated r. The bound holds for each n >= dim K, also without "L is contained in K". `interval_rank` gives q([0,1]) = 1.

Verdict 9: FAITHFUL-ON-SCOPE
Scope: d >= 1, and "its sign" is read as the copy (left or right) in which the class lies. For d = 0 the printed sentence is false (one class, not two), so the range is needed. The print speaks of the sign of the determinant of the vertices of a flag; no theorem names this determinant or says that it is not 0. The change of sign is stated for the reflection in the first coordinate; the other reflections follow, because the copy is constant on oriented classes.

Verdict 10: FAITHFUL-ON-SCOPE
Scope: "some basic maps" is a finite family, and "the condition on the fixed points" is read as "the fixed points of each subgroup form a set homeomorphic to a basic set" (the quotation does not print the condition). An infinite family is not covered. The example is stated in full: the set is basic, it is the star with four legs, the group of order three turns three legs and fixes the fourth pointwise, the fixed set is [0,1), and it is homeomorphic to no basic set.

Count: 7 items; 4 FAITHFUL, 3 FAITHFUL-ON-SCOPE, 0 UNFAITHFUL.
