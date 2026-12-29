# Printed text and the Lean theorems that the reader compared with it

The numbers of the items begin with 4: items 1 to 3 are on another paper of the author and are left out here. The printed words are copied from the TeX source.

## 4. abstract and introduction: shape spaces with labels are the basic sets

Status: proved. Theorem: `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets`, `spaces_with_names` (`NamelessShapes/ShapeSpacesAndBasicSets.lean`).

Printed:

```tex
With labels one gets, again up to homeomorphism, exactly the non-empty real solution sets of finitely many polynomial equations and strict inequalities with rational coefficients, by earlier work and a companion paper.
The normal form of slack matrices \cite{Dob14,GMTW19} shows that $\M(P)$ is homeomorphic to a \emph{basic set}, that is, to the set of real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.
In the companion paper \cite{MF} we show the converse, in a strong form: each non-empty basic set is the shape space of a $d$-polytope, for each $d\ge4$ \cite[Theorem~A]{MF}.
```

Note: The first theorem has the two halves: every polytope of every dimension; every non-empty basic set, every d >= 4, more than N vertices for every N. The second one is the word "exactly".

## 5. after Corollary 6.7: the centre of a star with an odd number of legs

Status: proved. Theorem: `NamelessShapes.PrintedSentences.odd_star_symmetry` (`NamelessShapes/ShapeSpacesAndBasicSets.lean`).

Printed:

```tex
Let a point $p$ of $\M_0(P)$ have an open neighbourhood that is a star with an odd number of legs and with its centre at $p$. Then $p$ is the class of a realization with a projective symmetry of order two.
```

Note: Stronger than the print: on the realization that is found, the symmetry is a change of signs of the coordinates.

## 6. after Corollary 6.7: the end point of the interval

Status: proved. Theorem: `NamelessShapes.PrintedSentences.end_point_is_centre` (`NamelessShapes/ShapeSpacesAndBasicSets.lean`).

Printed:

```tex
An end point of $[0,1]$ is an example of such a centre.
```

Note: For both end points. The next printed sentence, on the points of the right part of Figure 1 that are not the centre, is in the folder `only-the-centre`.

## 7. after Corollary 6.7: free actions and groups of odd order

Status: proved. Theorem: `NamelessShapes.PrintedSentences.odd_actions`, `odd_shapes` (`NamelessShapes/ShapeSpacesAndBasicSets.lean`).

Printed:

```tex
Free actions, for which all stabilizers are trivial, and all actions of groups of odd order give no new space, by Theorem~\ref{thm:odd}: the space without names is then already a space with names, in general of another polytope (Example~\ref{ex:spheres}).
```

Note: `odd_actions` is for any finite group that acts on a basic set by basic maps; `odd_shapes` is for the automorphism group of a polytope. "In general of another polytope" is not a claim of the theorem: it does not say that the two polytopes are different.

## 8. Section 9, after Question 9.2: the number q(X)

Status: proved. Theorem: `NamelessShapes.PrintedSentences.rank_le_dimension`, `interval_rank` (`NamelessShapes/SignQuotients.lean`).

Printed:

```tex
For a non-empty space $X=|\mathcal K|-|\mathcal L|$ let $q(X)$ be the least $r$ such that $X$ is homeomorphic to $S/(\Z/2)^r$ for a basic set $S$ and an action by basic maps.
The proof of Theorem~\ref{thm:C} gives $q(X)\le\dim\mathcal K$, and $q([0,1])=1$ by Theorem~\ref{thm:D}.
```

Note: q is `leastRank`. The dimension of K is at most n if each member of K has at most n + 1 elements. Each theorem also says that a presentation with this r exists.

## 9. Section 9, after Question 9.12: maps that preserve the orientation

Status: proved. Theorem: `NamelessShapes.PrintedSentences.oriented_shapes` (`NamelessShapes/OrientedShapes.lean`).

Printed:

```tex
if the realizations of $d$-polytopes are taken modulo the projective maps that preserve the orientation, that is, if the linear bijection $A$ in Section~\ref{ss:words} must have a positive determinant?
With names the answer is simple: the space consists of two disjoint copies of $\M(P)$.
Its sign does not change under the maps that preserve the orientation, and a reflection changes it. So each class in $\M(P)$ is divided into two.
```

Note: For d >= 1, as in the question. The proof uses a continuous section and not the vertices of a flag, so the printed sentence that the determinant of the flag vertices is never 0 is not a theorem of its own here.

## 10. Section 9, after Question 9.14: fixed points, and the star with four legs

Status: proved. Theorem: `NamelessShapes.PrintedSentences.fixed_points_basic`, `basic_maps_fixed_points` (`NamelessShapes/SignQuotients.lean`), `star_four_legs` (`NamelessShapes/StarFourLegs.lean`).

Printed:

```tex
The condition on the fixed points is necessary, because the points of a basic set that some basic maps fix form a set that is homeomorphic to a basic set. It is not always satisfied. The star $T_4$ with four legs is homeomorphic to the basic set $\{xy=0,\ x^2+y^2<1\}$. Let a group of order three permute three of the legs and fix the points of the fourth. The set of the fixed points is $T_1=[0,1)$. By Theorem~\ref{thm:D}(i) it is not homeomorphic to a basic set, because each non-empty basic set is a shape space with names.
```

Note: "Some basic maps" is a finite list of basic maps from the set to itself. In `star_four_legs` the graphs of the action are semialgebraic over Q, so the example satisfies the other hypotheses of the question.
