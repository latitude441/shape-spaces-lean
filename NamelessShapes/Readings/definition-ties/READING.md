# Blind statement reading, 28 December 2026

An AI system wrote this reading. It saw `CLAIM.md` and `STATEMENTS.lean.txt` of this folder, and no proof. It did not write the statements or the proofs. This is not a check by a person.
FAITHFUL: the Lean theorem says what the quoted sentence says. FAITHFUL-ON-SCOPE: it is a correct form of a part of it; the line "Scope" says which part. UNFAITHFUL: it says something else.

Rule of reading: where the quoted text has more than one assertion, the label selects the part. A part inside the label that Lean does not state gives FAITHFUL-ON-SCOPE.

Definitions, tested for emptiness and for a changed meaning: no fault found. The standard meanings of the Mathlib words `ConvexIndependent` and `Quot` were used without a look-up.

Verdict 1 (topology_unlabeled): FAITHFUL
The label selects M_0(P). The theorem does not state the same fact for M(P). No finiteness of V and no polytope hypothesis on v: more general.

Verdict 2 (same_class_unlabeled): FAITHFUL
Equal classes in M_0(P) if and only if some bijection of the names gives the projective equivalence.

Verdict 3 (clause_is_printed): FAITHFUL-ON-SCOPE
Scope: the meaning of the action on classes in property (i). The equivalence fixes the action as the one induced by (alpha w)_{alpha(a)} = w_a. NOT stated: that the action is by homeomorphisms. The action on Real(P) is not stated as a group action. The action on M(P) comes from an instance, not from the theorem.

Verdict 4 (graph_homeo): FAITHFUL-ON-SCOPE
Scope: the general sentence, for SOME auxiliary map e that the definition allows. The print speaks of the basic set of the given e; Lean does not state it for each such e. NOT stated: the square-root example, and the remark that the inverse is not continuous if a choice jumps.


Totals: 4 items; FAITHFUL 2, FAITHFUL-ON-SCOPE 2, UNFAITHFUL 0.

What is missing in verdict 3, that the action is by homeomorphisms, is `NamelessShapes.Remarks.aut_acts_by_homeomorphisms` in `SmallClaims.lean`. What is missing in verdict 4 has no theorem.
