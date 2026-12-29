# Printed text and the Lean theorems that the reader compared with it

The theorems are in `NamelessShapes/DefinitionTies.lean`; their code did not change between the releases `shape-spaces-v2` and `shape-spaces-v2.1`. The reader had further items on another paper of the author; they are left out here.

# Projective realization spaces of unlabeled polytopes and equivariant universality

TeX commands: `\R`, `\Q` are the real and the rational numbers, `\M` is a script M, `\conv` is the convex hull, `\Aut` is the automorphism group. `\ref{ss:red}` is Section 3.2, `\cite{MF}` is a companion paper.

## Printed definitions

Section 2.1:

```tex
A \emph{$d$-polytope} is a finite list $w=(w_a)_{a\in V}$ of points of $\R^d$ in convex position that span $\R^d$ affinely, so none of the points is in the convex hull of the others; $a$ is the \emph{name} of the vertex $w_a$. Its faces are written as sets of names. A \emph{realization} of a $d$-polytope $P$ is any $d$-polytope in $\R^d$ with the same names and the same faces, and $\mathrm{Real}(P)\subset(\R^d)^V$ is the set of all realizations. We write $\hat w_a=(w_a,1)\in\R^{d+1}$. Two realizations $w,w'$ are \emph{equivalent}, $w\sim w'$, if there are a linear bijection $A$ of $\R^{d+1}$ and numbers $c_a>0$ with $A\hat w_a=c_a\hat w'_a$ for all $a$; that is, a projective map that is defined on $\conv w$ takes $w$ to $w'$ and respects the names. They are \emph{equivalent without names} if this holds after some bijection of the names, $A\hat w_a=c_a\hat w'_{\beta(a)}$. The sets of classes are $\M(P)$ and $\M_0(P)$, both with the quotient topology of $\mathrm{Real}(P)$. A polytope $P$ is \emph{projectively unique} if $\M(P)$ is one point.
```

```tex
An \emph{automorphism} of $P$ is a permutation of the names that takes faces to faces, in both directions. Thus $\Aut(P)$ is the automorphism group of the face lattice. It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\M(P)$ by homeomorphisms.
```

Section 2.2:

```tex
A \emph{basic set} is the set $\{x\in\R^n:f_1=\dots=f_a=0,\ h_1>0,\dots,h_b>0\}$ for polynomials $f_i,h_i$ with rational coefficients. A function on a basic set $S$ is \emph{regular} if it can be written on all of $S$ as one quotient of two polynomials with rational coefficients whose denominator has no zero on $S$. A map $f\colon S\to\R^m$ is \emph{basic} if it is continuous and there is a continuous map $e\colon S\to\R^p$ such that $\{(y,e(y),f(y)):y\in S\}$ is a basic set.
```

## Item 1

Label: Section 2.1, the topology of the space of classes without names

Printed statement:

```tex
The sets of classes are $\M(P)$ and $\M_0(P)$, both with the quotient topology of $\mathrm{Real}(P)$.
```

File: `NamelessShapes/DefinitionTies.lean`

Theorem: `NamelessShapes.DefinitionTies.topology_unlabeled`

## Item 2

Label: Section 2.1, equivalence without names

Printed statement:

```tex
They are \emph{equivalent without names} if this holds after some bijection of the names, $A\hat w_a=c_a\hat w'_{\beta(a)}$. The sets of classes are $\M(P)$ and $\M_0(P)$
```

File: `NamelessShapes/DefinitionTies.lean`

Theorem: `NamelessShapes.DefinitionTies.same_class_unlabeled`

## Item 3

Label: Section 2.1, the action on the classes, in property (i) of Theorem D

Printed statement:

```tex
It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\M(P)$ by homeomorphisms.
```

Theorem D, from its beginning to property (i):

```tex
\begin{introthm}\label{thm:A}
Let $d\ge4$, let $G$ be a finite subgroup of $O(d)$ that acts on a non-empty basic set $S$ by basic maps, and suppose that
\begin{equation}\label{eq:noref}
\text{no element of $G$ that is a reflection in a hyperplane fixes a point of $S$.}
\end{equation}
Let $G$ also act on a finite set $J$, which can be empty, such that only $1$ fixes an element of $J$. For $j\in J$ let $F_j(y)$, $y\in S$, be realizations of a polytope $\Phi_j$ of dimension less than $d$ whose coordinates are basic maps on $S$, for example regular functions, with $\Phi_{hj}=\Phi_j$ and
\begin{equation}\label{eq:Fj}
F_{hj}(hy)=F_j(y)\qquad(h\in G,\ j\in J,\ y\in S).
\end{equation}
For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\Aut(P)$, a homeomorphism $\Theta\colon\M(P)\to S$, realizations $W(y)$ of $P$ in the class $\Theta^{-1}(y)$ that are continuous in $y\in S$, and pairwise disjoint lists $e_j$, $j\in J$, of vertices of $P$ such that
\begin{enumerate}
\item[(i)] $\Theta(s(g)c)=g\,\Theta(c)$ for all $g\in G$ and $c\in\M(P)$;
```

File: `NamelessShapes/DefinitionTies.lean`

Theorem: `NamelessShapes.DefinitionTies.clause_is_printed`

## Item 4

Label: Section 2.2, the projection from the basic set of a basic map

Printed statement:

```tex
The auxiliary coordinates $e(y)$ allow us to say, for instance, which roots are taken in an algebraic formula. For $f(y)=\sqrt y+\sqrt{1+y}$ on $\{y>0\}$ take $e(y)=(\sqrt y,\sqrt{1+y})$: the conditions are $e_1^2=y$, $e_2^2=1+y$, $e_1,e_2>0$ and $f=e_1+e_2$. The map $e$ must record these choices continuously. We need this because we later replace $S$ by such a basic set (Section~\ref{ss:red}). The projection from this basic set to $S$ is then a homeomorphism. Its inverse adds to each point the values of $e$ and $f$; if a choice could jump, this inverse would not be continuous.
```

File: `NamelessShapes/DefinitionTies.lean`

Theorem: `NamelessShapes.DefinitionTies.graph_homeo`
