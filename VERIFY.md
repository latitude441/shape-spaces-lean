# Verification guide: *Projective realization spaces of unlabeled polytopes and equivariant universality*

This guide says, for each theorem of the paper, what Lean has proved and how you can check it yourself. It is for release `shape-spaces-v2.7` of https://github.com/latitude441/shape-spaces-lean.
The paper: W. J. Cahill, *Projective realization spaces of unlabeled polytopes and equivariant universality*, January 2027, version 2, DOI of all versions [10.5281/zenodo.25703661](https://doi.org/10.5281/zenodo.25703661).
The statements and the axiom lists below were printed by Lean from the compiled files; "Look at one theorem yourself" in Section 5 names the options of the printer and prints the same text. `CORRESPONDENCE.md` compares each statement with the printed text.
Nine statements that are proved here are not in the paper, neither in version 1 nor in version 2: Theorem 4.3, Corollaries 4.4 to 4.6, Corollary 5.2, Theorem 8.16, Lemmas 8.17 and 8.18 and Theorem 8.19. They come from a longer edition of the paper, dated December 2026, which is not public. They are in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), and `README.md` names their files. Where the other pages and the comments of the Lean files give the number or the printed text of one of these nine statements as that of the paper, they mean the longer edition. Release `shape-spaces-v2.1` added claims of the text that have no number; they are in [VERIFY-ADDED.md](VERIFY-ADDED.md). Release `shape-spaces-v2.2` adds one statement for Theorem 8.9 (Section 1.11), new readings of the main statements, and [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md), the list of the mathematical sentences without a number.
Release `shape-spaces-v2.3` has the same theorems as `shape-spaces-v2.2`. Its Lean files are converted to the module system of Lean, and four files for a registry are new in the root folder. Release `shape-spaces-v2.4` has the same theorems again; the root file `Challenge.lean` now states the printed form of each main theorem, Theorem 8.9 among them, and also Corollary 4.5 of the longer edition. Releases `shape-spaces-v2.5`, `shape-spaces-v2.6` and `shape-spaces-v2.7` have the Lean files of `shape-spaces-v2.4`, byte for byte; only texts changed. Section 5 says what was run on these Lean files.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. For the main theorems and Corollary 4.5 all of this
  is in one file, `Challenge.lean` in the root folder, which imports Mathlib only and has the printed forms, for Corollary 4.5 the form of the longer edition. This guide quotes the files of `NamelessShapes/`, which have the same definitions: `NamelessShapes/Challenge.lean`, and, for the full printed forms of Theorems C and D and of Corollary 1.2, and for Theorem 4.3 and Corollaries 4.4 to 4.6, `NamelessShapes/PrintedStatements.lean`, which uses the definitions of `Challenge.lean` and five more. The library forms of Theorems C and D and of Corollary 1.2 also use `HasReflectionFree` (`TheoremCGroups.lean`), `NamesDetermine` (`ProjectiveStabilizer.lean`), `coordMap` (`ReflectionsCompact.lean`) and `projMap` (`ProjectiveSymmetriesIff.lean`); you need them only if you read those forms.
- **You need not read the proofs.** Lean checks them. Section 5 has the commands, and an independent comparison of the statements with the proved theorems.

| Section | Content |
|---|---|
| 1 | The main theorems (11) |
| 2 | The other statements of the paper: a pointer to `VERIFY-STATEMENTS.md` and `VERIFY-ADDED.md` |
| 3 | The definitions that the main theorems use; the others are in `VERIFY-DEFINITIONS.md` |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## 1. The main theorems

### 1.1 Theorem A

**Informal statement.** (printed text)

> **(i)** Let $X\subset\mathbb R^n$ be a non-empty set that is given by finitely many equations $f_i=0$, finitely many inequalities $h_j>0$ and $k$ inequalities $g_1,\dots,g_k\ge0$, for polynomials with rational coefficients. For each $d\ge\max(4,k+1)$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices such that $\mathcal M_0(P)$ is homeomorphic to $X$.
>
> **(ii)** Let $\mathcal K$ be a complex of dimension at most $n$ and $\mathcal L$ a subcomplex with $|\mathcal K|\ne|\mathcal L|$. For each $d\ge\max(4,n+1)$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices such that $\mathcal M_0(P)$ is homeomorphic to $|\mathcal K|-|\mathcal L|$.
>
> **(iii)** For each polytope $P$ of any dimension the space $\mathcal M_0(P)$ is locally compact, and it is homeomorphic to a bounded semialgebraic set over $\mathbb Q$ that is open in its closure.
>
> **(iv)** A non-empty topological space is homeomorphic to $\mathcal M_0(P)$ for some polytope $P$ of some dimension if and only if it is homeomorphic to $|\mathcal K|-|\mathcal L|$ for a complex $\mathcal K$ and a subcomplex $\mathcal L$.

**Lean theorem.** `NamelessShapes.Solution.theorem_A` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.Triangulation.theorem_A_full`, `NamelessShapes.thm_C`. `theorem_A_full` is the same theorem in the words of the library, without a hypothesis. `thm_C` has the triangulation theorem as a hypothesis in part (iv).

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_A : NamelessShapes.Challenge.Theorem_A

def NamelessShapes.Challenge.Theorem_A : Prop :=
(∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
    X =
        {x : Fin n → ℝ |
          (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧
            (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h} →
      X.Nonempty →
        ∀ (d : ℕ),
          max 4 (k + 1) ≤ d →
            ∀ (N : ℕ),
              ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ ↑X)) ∧
  (∀ (n : ℕ) (ι : Type) [inst : Fintype ι] (K L : Set (Finset ι)),
      IsComplex K →
        IsComplex L →
          L ⊆ K →
            (∀ F ∈ K, F.card ≤ n + 1) →
              space K ≠ space L →
                ∀ (d : ℕ),
                  max 4 (n + 1) ≤ d →
                    ∀ (N : ℕ),
                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ ↑(space K \ space L))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
        IsPolytope v →
          LocallyCompactSpace (ShapeSpace₀ v) ∧
            ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)),
              IsSemialgebraic T ∧
                Bornology.IsBounded T ∧
                  (∃ (U : Set (κ → ℝ)), IsOpen U ∧ T = closure T ∩ U) ∧ Nonempty (ShapeSpace₀ v ≃ₜ ↑T)) ∧
      ∀ (X : Type) [inst : TopologicalSpace X] [Nonempty X],
        (∃ (d : ℕ) (V : Type) (x : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace₀ v)) ↔
          ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)) (L : Set (Finset ι)),
            IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ ↑(space K \ space L))
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsComplex`](#def-namelessshapes-challenge-iscomplex): A complex on the set `ι`: a set of non-empty subsets of `ι` that contains all non-empty subsets of its members.
- [`NamelessShapes.Challenge.IsSemialgebraic`](#def-namelessshapes-challenge-issemialgebraic): Semialgebraic over `ℚ`: a finite union of basic sets.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.space`](#def-namelessshapes-challenge-space): `|K|`: the points `x` with `x_i ≥ 0` and `∑ x_i = 1` whose support is a member of `K`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0): `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology.
- [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic): A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Hand proof.** `NamelessShapes/TheoremAWithoutHypothesis.lean` (first comment, block HAND PROOF) for all four parts; `NamelessShapes/ShortProofs/TheoremA.lean` has a second proof, written along the printed one.

**Note.** Lean proves all four parts without a hypothesis. The paper cites Łojasiewicz for the triangulation in part (iv); here it is proved (Theorem 6.1 in `VERIFY-STATEMENTS.md`); the triangulation of a compact semialgebraic set is a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers), and the step from closed sets to the printed form is in `NamelessShapes/Triangulation.lean`. In part (iv) a topological space is a type `X : Type` of the lowest universe of Lean. This loses nothing: the points of a space that is homeomorphic to a subset of some `ℝ^n` can be named by the elements of a type in the lowest universe.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.theorem_A`; Section 5 has all commands.

### 1.2 Theorem B

**Informal statement.** (printed text)

> **(i)** If $m$ is odd, then no polytope $P$ of any dimension has an open subset of $\mathcal M(P)$ that is homeomorphic to $T_m$. In particular $\mathcal M(P)$ is never homeomorphic to the interval $[0,1]$.
>
> **(ii)** If $m$ is even, then for each $d\ge4$ and each $N$ there is a $d$-polytope $P$ with more than $N$ vertices and $\mathcal M(P)\cong T_m$.
>
> **(iii)** For every $m$, each $d\ge4$ and each $N$ there are $d$-polytopes $P,P'$ with more than $N$ vertices, $\mathcal M_0(P)\cong T_m$ and $\mathcal M_0(P')\cong[0,1]$.

**Lean theorem.** `NamelessShapes.Solution.theorem_B` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.thm_D`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_B : NamelessShapes.Challenge.Theorem_B

def NamelessShapes.Challenge.Theorem_B : Prop :=
∀ (m : ℕ),
  1 ≤ m →
    (Odd m →
        ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
          IsPolytope v → ∀ (U : Set (ShapeSpace v)), IsOpen U → IsEmpty (↑U ≃ₜ NamelessShapes.Challenge.Star m)) ∧
      (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ ↑(Set.Icc 0 1))) ∧
        (Even m →
            ∀ (d : ℕ),
              4 ≤ d →
                ∀ (N : ℕ),
                  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                    N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star m)) ∧
          ∀ (d : ℕ),
            4 ≤ d →
              ∀ (N : ℕ),
                (∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                    N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star m)) ∧
                  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                    N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ ↑(Set.Icc 0 1))
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0): `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology.
- [`NamelessShapes.Challenge.Star`](#def-namelessshapes-challenge-star): `T_m`, the star with `m` legs: `m` copies of `[0,1)` with their points `0` identified, with the quotient topology.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ m`

**Hand proof.** `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.thm_D` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.theorem_B`; Section 5 has all commands.

### 1.3 Corollary 1.1

**Informal statement.** (printed text)

> Let $k,\ell$ and $N$ be natural numbers with $1\le\ell\le k$, and let $d\ge4$. There is a $d$-polytope with more than $N$ vertices whose realizations form exactly $k$ projective classes with names and exactly $\ell$ classes without names. No other pairs of finite numbers occur, in any dimension.

**Lean theorem.** `NamelessShapes.Solution.corollary_1_1` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.cor_count`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.corollary_1_1 : NamelessShapes.Challenge.Corollary_1_1

def NamelessShapes.Challenge.Corollary_1_1 : Prop :=
(∀ (d : ℕ),
    4 ≤ d →
      ∀ (N k l : ℕ),
        1 ≤ l →
          l ≤ k →
            ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
              N < Fintype.card V ∧
                IsPolytope v ∧
                  Nat.card (ShapeSpace v) = k ∧
                    Finite (ShapeSpace v) ∧ Nat.card (ShapeSpace₀ v) = l ∧ Finite (ShapeSpace₀ v)) ∧
  ∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ),
    IsPolytope v →
      ∀ (k l : ℕ), Finite (ShapeSpace v) → Nat.card (ShapeSpace v) = k → Nat.card (ShapeSpace₀ v) = l → 1 ≤ l ∧ l ≤ k
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0): `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Hand proof.** `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.cor_count` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.corollary_1_1`; Section 5 has all commands.

### 1.4 Theorem C

**Informal statement.** (printed text)

> Let $G$ be a finite group that acts on a non-empty basic set $S$ by basic maps, let $d\ge4$, and suppose that $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection. This is so if $G$ is isomorphic to a subgroup of $SO(d)$ or of $O(d-1)$, and for each finite group $G$ if $d>|G|$. For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$ with
>
> $$\Theta(s(g)\,c)=g\,\Theta(c)\qquad\text{for all }g\in G,\ c\in\mathcal M(P),$$
>
> and $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$.

**Lean theorem.** `NamelessShapes.Solution.theorem_C` (file `NamelessShapes/Solution.lean`), and for the full printed form `NamelessShapes.Solution.theorem_C_print` (file `NamelessShapes/PrintedSolution.lean`), `NamelessShapes.Reflections.theorem_C_printed` (file `NamelessShapes/TheoremCGroups.lean`). Further names for this entry: `NamelessShapes.Reflections.reflection_free_cases`, `NamelessShapes.thm_B`. `thm_B` says less than the print, like `Theorem_C`: `G` is isomorphic to a subgroup of `O(d-1)`. `reflection_free_cases` is the part of the theorem that names cases in which `G` has such a representation.

**Which one is the printed theorem.** The printed theorem is `theorem_C_print`, with the statement `Theorem_C_printed` of `PrintedStatements.lean`; `theorem_C_printed` is the same theorem in the words of the library. `G` is isomorphic to a subgroup of `O(d)` that contains no reflection. `Theorem_C` in `Challenge.lean` says less: `G` is isomorphic to a subgroup of `O(d-1)`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_C : NamelessShapes.Challenge.Theorem_C

def NamelessShapes.Challenge.Theorem_C : Prop :=
(∀ (d : ℕ),
    4 ≤ d →
      ∀ (G : Type) [inst : Group G] [Finite G],
        (∃ (ρ : G →* O (d - 1)), Function.Injective ⇑ρ) →
          ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
            IsBasic S →
              S.Nonempty →
                ActsByBasicMaps G S →
                  ∀ (N : ℕ),
                    ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ : ShapeSpace v ≃ₜ ↑S) (Θ₀ :
                      ShapeSpace₀ v ≃ₜ OrbitSpace G ↑S),
                      N < Fintype.card V ∧
                        IsPolytope v ∧
                          (∀ (g : G) (w w' : Realization v), IsRenamed (↑(s g)) w w' → Θ (cls w') = g • Θ (cls w)) ∧
                            ∀ (w : Realization v),
                              Θ₀ (cls₀ w) = Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : G), g • y = y') (Θ (cls w))) ∧
  ∀ (d : ℕ) (G : Type) [inst : Group G] [Finite G], Nat.card G < d → ∃ (ρ : G →* O (d - 1)), Function.Injective ⇑ρ
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps): `G` acts on `S` by basic maps.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.OrbitSpace`](#def-namelessshapes-challenge-orbitspace): `S/G`, the space of the orbits, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed): `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic): A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.
- [`NamelessShapes.Challenge.cls₀`](#def-namelessshapes-challenge-cls-sub0): The class without names of a realization.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.
- [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0): `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`NamelessShapes.Challenge.IsBasicMap`](#def-namelessshapes-challenge-isbasicmap): A basic map on `S`: it is continuous, and for some continuous map `e` the set of the points `(y, e y, f y)` is a basic set.

**`#print axioms`:**

```text
'NamelessShapes.Solution.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Exact statement of `NamelessShapes.Solution.theorem_C_print`**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_C_print : NamelessShapes.Challenge.Theorem_C_printed

def NamelessShapes.Challenge.Theorem_C_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G],
      ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
            Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) →
          ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
            NamelessShapes.Challenge.IsBasic S →
              S.Nonempty →
                NamelessShapes.Challenge.ActsByBasicMaps G S →
                  ∀ (N : ℕ),
                    ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                      NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (Θ₀ :
                      NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.OrbitSpace G ↑S),
                      N < Fintype.card V ∧
                        NamelessShapes.Challenge.IsPolytope v ∧
                          (∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
                              NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                                Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ∧
                            ∀ (w : NamelessShapes.Challenge.Realization v),
                              Θ₀ (NamelessShapes.Challenge.cls₀ w) =
                                Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : G), g • y = y')
                                  (Θ (NamelessShapes.Challenge.cls w))) ∧
        ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
              Function.Injective ⇑ρ ∧ ∀ (g : G), LinearMap.det ↑(ρ g).toLinearEquiv = 1) →
            ∃ (ρ : G →* NamelessShapes.Challenge.O d),
              Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) ∧
          ((∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ) →
              ∃ (ρ : G →* NamelessShapes.Challenge.O d),
                Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) ∧
            (Nat.card G < d →
              ∃ (ρ : G →* NamelessShapes.Challenge.O d),
                Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g))
```

Further definitions in this statement:

- [`NamelessShapes.Challenge.Theorem_C_printed`](#def-namelessshapes-challenge-theorem-c-printed): **Theorem C, as printed.** "Let `G` be a finite group that acts on a non-empty basic set `S` by basic maps, let `d ≥ 4`, and suppose that `G` is isomorphic to a subgroup of `O(d)` that contains no reflection.
- [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection): The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.

`#print axioms`:

```text
'NamelessShapes.Solution.theorem_C_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Solution.theorem_C_print`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)

**Exact statement of `NamelessShapes.Reflections.theorem_C_printed`**, printed by Lean:

```lean
theorem NamelessShapes.Reflections.theorem_C_printed (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] :
  (NamelessShapes.Reflections.HasReflectionFree d G →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst : MulAction G ↑S],
        NamelessShapes.Challenge.IsBasic S →
          S.Nonempty →
            NamelessShapes.Challenge.ActsByBasicMaps G S →
              ∀ (N : ℕ),
                ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                  NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (Θ₀ :
                  NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.OrbitSpace G ↑S),
                  N < Fintype.card V ∧
                    NamelessShapes.Challenge.IsPolytope v ∧
                      (∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
                          NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                            Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ∧
                        ∀ (w : NamelessShapes.Challenge.Realization v),
                          Θ₀ (NamelessShapes.Challenge.cls₀ w) =
                            Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : G), g • y = y') (Θ (NamelessShapes.Challenge.cls w))) ∧
    ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
          Function.Injective ⇑ρ ∧ ∀ (g : G), LinearMap.det ↑(ρ g).toLinearEquiv = 1) →
        NamelessShapes.Reflections.HasReflectionFree d G) ∧
      ((∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ) →
          NamelessShapes.Reflections.HasReflectionFree d G) ∧
        (Nat.card G < d → NamelessShapes.Reflections.HasReflectionFree d G)
```

Further definitions in this statement:

- [`NamelessShapes.Reflections.HasReflectionFree`](#def-namelessshapes-reflections-hasreflectionfree): `G` is isomorphic to a subgroup of `O(d)` that contains no reflection.
- [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection): The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.

`#print axioms`:

```text
'NamelessShapes.Reflections.theorem_C_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Reflections.theorem_C_printed`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)

**Hand proof.** `NamelessShapes/PrintedSolution.lean` (before `theorem_C_print`) and `NamelessShapes/TheoremCGroups.lean` (first comment, block HAND PROOF) for the printed form. `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.thm_B` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.theorem_C`; Section 5 has all commands.

### 1.5 Theorem D

**Informal statement.** (printed text)

> Let $d\ge4$, let $G$ be a finite subgroup of $O(d)$ that acts on a non-empty basic set $S$ by basic maps, and suppose that
>
> $$\tag{1.1}
> \text{no element of $G$ that is a reflection in a hyperplane fixes a point of $S$.}$$
>
> Let $G$ also act on a finite set $J$, which can be empty, such that only $1$ fixes an element of $J$. For $j\in J$ let $F_j(y)$, $y\in S$, be realizations of a polytope $\Phi_j$ of dimension less than $d$ whose coordinates are basic maps on $S$, for example regular functions, with $\Phi_{hj}=\Phi_j$ and
>
> $$\tag{1.2}
> F_{hj}(hy)=F_j(y)\qquad(h\in G,\ j\in J,\ y\in S).$$
>
> For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$, realizations $W(y)$ of $P$ in the class $\Theta^{-1}(y)$ that are continuous in $y\in S$, and pairwise disjoint lists $e_j$, $j\in J$, of vertices of $P$ such that
>
> **(i)** $\Theta(s(g)c)=g\,\Theta(c)$ for all $g\in G$ and $c\in\mathcal M(P)$;
>
> **(ii)** the isometry $g$ takes the vertex $a$ of $W(y)$ to the vertex $s(g)a$ of $W(gy)$, for all $g\in G$, $y\in S$ and all names $a$;
>
> **(iii)** $e_{hj}=s(h)e_j$, vertex by vertex, and in *every* realization $w$ of $P$ the list $e_j$ is a marked face with the shape $F_j(\Theta([w]))$;
>
> **(iv)** in every realization of $P$ a projective map that fixes each vertex is the identity.

**Lean theorem.** `NamelessShapes.Solution.theorem_D` (file `NamelessShapes/Solution.lean`), and for the full printed form `NamelessShapes.Solution.theorem_D_print` (file `NamelessShapes/PrintedSolution.lean`), `NamelessShapes.Reflections.theorem_D_basic_marks` (file `NamelessShapes/BasicMarks.lean`). Further names for this entry: `NamelessShapes.Reflections.theorem_D_names`, `NamelessShapes.thm_A`. `thm_A` says less than the print, like `Theorem_D`: regular coordinates and no clause (iv). `theorem_D_names` has clause (iv), but only regular coordinates.

**Which one is the printed theorem.** The printed theorem is `theorem_D_print`, with the statement `Theorem_D_printed` of `PrintedStatements.lean`: each coordinate of the marked faces is a basic map, and clause (iv) is there (`VertexFixingIsIdentity`). `theorem_D_basic_marks` is the form of the library: it asks that the list of all coordinates is one basic map, which is equivalent, and its clause (iv) (`NamesDetermine`) is for all linear maps, not only for bijections. `Theorem_D` in `Challenge.lean` says less: the coordinates are regular functions, and clause (iv) is not there.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_D : NamelessShapes.Challenge.Theorem_D

def NamelessShapes.Challenge.Theorem_D : Prop :=
∀ (d : ℕ), 4 ≤ d → StatementD d True

def NamelessShapes.Challenge.StatementD : ℕ → Prop → Prop :=
fun (d : ℕ) (condition : Prop) ↦
  ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* O d),
    Function.Injective ⇑ρ →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
        IsBasic S →
          S.Nonempty →
            ActsByBasicMaps G S →
              (condition → ∀ (g : G), IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                  (∀ (h : G) (j : J), h • j = j → h = 1) →
                    ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                      (∀ (j : J), r j < d) →
                        (∀ (j : J), IsPolytope (φ j)) →
                          ∀ (F : (j : J) → ↑S → Realization (φ j)),
                            (∀ (j : J) (i : I j) (a : Fin (r j)),
                                NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a) →
                              ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                    φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                  (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                    ∀ (N : ℕ),
                                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ :
                                        ShapeSpace v ≃ₜ ↑S) (W : ↑S → Realization v) (e : (j : J) → I j → V),
                                        N < Fintype.card V ∧
                                          IsPolytope v ∧
                                            IsEquivariant ρ v s Θ W ∧
                                              (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                (∀ (h : G) (j : J) (i : I (h • j)),
                                                    e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                  ∀ (w : Realization v) (j : J),
                                                    IsMarkedFace (↑(F j (Θ (cls w)))) (↑w) (e j)
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.StatementD`](#def-namelessshapes-challenge-statementd): The statement of Theorem D in the dimension `d`.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsRegular`](#def-namelessshapes-challenge-isregular): A regular function on `S`: one quotient of two polynomials with rational coefficients whose denominator has no zero on `S`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps): `G` acts on `S` by basic maps.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant): The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`.
- [`NamelessShapes.Challenge.IsMarkedFace`](#def-namelessshapes-challenge-ismarkedface): `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map of the vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection): The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.
- [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic): A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`NamelessShapes.Challenge.IsBasicMap`](#def-namelessshapes-challenge-isbasicmap): A basic map on `S`: it is continuous, and for some continuous map `e` the set of the points `(y, e y, f y)` is a basic set.
- [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed): `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`.
- [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point): The list `x` of coordinates as a point of the Euclidean space.

**`#print axioms`:**

```text
'NamelessShapes.Solution.theorem_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`

**Exact statement of `NamelessShapes.Solution.theorem_D_print`**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_D_print : NamelessShapes.Challenge.Theorem_D_printed

def NamelessShapes.Challenge.Theorem_D_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* NamelessShapes.Challenge.O d),
      Function.Injective ⇑ρ →
        ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
          NamelessShapes.Challenge.IsBasic S →
            S.Nonempty →
              NamelessShapes.Challenge.ActsByBasicMaps G S →
                (∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                  ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                    (∀ (h : G) (j : J), h • j = j → h = 1) →
                      ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                        (∀ (j : J), r j < d) →
                          (∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)) →
                            ∀ (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j)),
                              (∀ (j : J) (i : I j) (a : Fin (r j)),
                                  NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (x : Unit) ↦ ↑(F j y) i a) →
                                ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                  (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                      φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                    (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                        ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                      ∀ (N : ℕ),
                                        ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s :
                                          G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                                          NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W :
                                          ↑S → NamelessShapes.Challenge.Realization v) (e : (j : J) → I j → V),
                                          N < Fintype.card V ∧
                                            NamelessShapes.Challenge.IsPolytope v ∧
                                              NamelessShapes.Challenge.IsEquivariant ρ v s Θ W ∧
                                                (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                  (∀ (h : G) (j : J) (i : I (h • j)),
                                                      e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                    (∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                                                        NamelessShapes.Challenge.IsMarkedFace
                                                          (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w) (e j)) ∧
                                                      NamelessShapes.Challenge.VertexFixingIsIdentity v

def NamelessShapes.Challenge.VertexFixingIsIdentity : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (w : NamelessShapes.Challenge.Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ),
    (∀ (a : V), g (1, ↑w a) = k a • (1, ↑w a)) → ∃ (c : ℝ), ∀ (z : ℝ × (Fin d → ℝ)), g z = c • z
```

Further definitions in this statement:

- [`NamelessShapes.Challenge.Theorem_D_printed`](#def-namelessshapes-challenge-theorem-d-printed): **Theorem D, as printed.** "Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set `S` by basic maps, and suppose that (1.1) no element of `G` that is a reflection in a hyperplane fixes a point of `S`.
- [`NamelessShapes.Challenge.VertexFixingIsIdentity`](#def-namelessshapes-challenge-vertexfixingisidentity): Clause (iv) of Theorem D: "in every realization of `P` a projective map that fixes each vertex is the identity".

`#print axioms`:

```text
'NamelessShapes.Solution.theorem_D_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Solution.theorem_D_print`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ`
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S`
  - `S.Nonempty`
  - `NamelessShapes.Challenge.ActsByBasicMaps G S`
  - `∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y`
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1`
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j < d`
  - `∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)`
  - `∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (x : Unit) ↦ ↑(F j y) i a`
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)`
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)`

**Exact statement of `NamelessShapes.Reflections.theorem_D_basic_marks`**, printed by Lean:

```lean
theorem NamelessShapes.Reflections.theorem_D_basic_marks (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G]
  (ρ : G →* NamelessShapes.Challenge.O d) (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hb : NamelessShapes.Challenge.ActsByBasicMaps G S)
  (h11 : ∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) (J : Type) [Finite J]
  [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ)
  (φ : (j : J) → I j → Fin (r j) → ℝ) (hr : ∀ (j : J), r j < d)
  (hφ : ∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j))
  (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j))
  (hF : ∀ (j : J), NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (p : I j × Fin (r j)) ↦ ↑(F j y) p.1 p.2)
  (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
  (eφ :
    ∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
      φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
  (eF :
    ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a))
  (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v) (e :
    (j : J) → I j → V),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        NamelessShapes.Challenge.IsEquivariant ρ v s Θ W ∧
          (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
            (∀ (h : G) (j : J) (i : I (h • j)), e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
              (∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                  NamelessShapes.Challenge.IsMarkedFace (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w) (e j)) ∧
                NamelessShapes.Reflections.NamesDetermine v
```

Further definitions in this statement:

- [`NamelessShapes.Reflections.NamesDetermine`](#def-namelessshapes-reflections-namesdetermine): Clause (iv): a linear map that keeps the line of each vector `(1, w_a)` is a multiple of the identity.

`#print axioms`:

```text
'NamelessShapes.Reflections.theorem_D_basic_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Reflections.theorem_D_basic_marks`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `hρ`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hb`)
  - `∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y` (named `h11`)
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1` (named `free`)
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j < d` (named `hr`)
  - `∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)` (named `hφ`)
  - `∀ (j : J), NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (p : I j × Fin (r j)) ↦ ↑(F j y) p.1 p.2` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eφ`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eF`)

**Hand proof.** `NamelessShapes/ProjectiveStabilizer.lean` (clause (iv)) and `NamelessShapes/BasicMarks.lean` (basic coordinates), first comments, blocks HAND PROOF; `NamelessShapes/PrintedSolution.lean` (before `theorem_D_print`) has the last step. For the clauses (i) to (iii): `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.thm_A` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.theorem_D`; Section 5 has all commands.

### 1.6 Corollary 1.2

**Informal statement.** (printed text)

> Let $P$ and $W(y)$ be as in Theorem D. A projective map that is defined on $\operatorname{conv}W(y)$ takes the set of vertices of $W(y)$ onto itself if and only if it is an element $g\in G$ with $gy=y$.

**Lean theorem.** `NamelessShapes.Solution.corollary_1_2` (file `NamelessShapes/Solution.lean`), and for the full printed form `NamelessShapes.Solution.corollary_1_2_print` (file `NamelessShapes/PrintedSolution.lean`), `NamelessShapes.Reflections.projective_symmetries_iff` (file `NamelessShapes/ProjectiveSymmetriesIff.lean`), `NamelessShapes.Reflections.projMap_eq` (file `NamelessShapes/ProjectiveSymmetriesIff.lean`). Further names for this entry: `NamelessShapes.cor_affine`. `cor_affine` says less than the print, like `Corollary_1_2`: it is for affine maps only.

**Which one is the printed theorem.** The printed corollary, for projective maps, is `corollary_1_2_print`, with the statement `Corollary_1_2_printed` of `PrintedStatements.lean`. `projective_symmetries_iff` is the form of the library, and `projMap_eq` says that the map in its conclusion is the isometry `h`. `Corollary_1_2` in `Challenge.lean` is the statement for affine maps.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.corollary_1_2 : NamelessShapes.Challenge.Corollary_1_2

def NamelessShapes.Challenge.Corollary_1_2 : Prop :=
∀ (G : Type) [inst : Group G] (d : ℕ) (ρ : G →* O d) (S : Type) [inst_1 : TopologicalSpace S] [inst_2 : MulAction G S]
  (V : Type) [Finite V] (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
  IsEquivariant ρ v s Θ W →
    ∀ (y : S) (T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
      ((⇑T '' Set.range fun (a : V) ↦ point (↑(W y) a)) = Set.range fun (a : V) ↦ point (↑(W y) a)) ↔
        ∃ (g : G), g • y = y ∧ ∀ (x : EuclideanSpace ℝ (Fin d)), T x = (ρ g) x
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant): The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point): The list `x` of coordinates as a point of the Euclidean space.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed): `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.

**`#print axioms`:**

```text
'NamelessShapes.Solution.corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W`

**Exact statement of `NamelessShapes.Solution.corollary_1_2_print`**, printed by Lean:

```lean
theorem NamelessShapes.Solution.corollary_1_2_print : NamelessShapes.Challenge.Corollary_1_2_printed

def NamelessShapes.Challenge.Corollary_1_2_printed : Prop :=
∀ (G : Type) [inst : Group G] (d : ℕ) (ρ : G →* NamelessShapes.Challenge.O d) (S : Type) [inst_1 : TopologicalSpace S]
  [inst_2 : MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v),
  NamelessShapes.Challenge.IsEquivariant ρ v s Θ W →
    NamelessShapes.Challenge.VertexFixingIsIdentity v →
      ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
        (∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0) →
          ((fun (x : Fin d → ℝ) ↦ (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range ↑(W y) = Set.range ↑(W y) ↔
            ∃ (h : G),
              h • y = y ∧
                ∃ (c : ℝ),
                  c ≠ 0 ∧
                    ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, ((ρ h) (NamelessShapes.Challenge.point x)).ofLp))

def NamelessShapes.Challenge.VertexFixingIsIdentity : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (w : NamelessShapes.Challenge.Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ),
    (∀ (a : V), g (1, ↑w a) = k a • (1, ↑w a)) → ∃ (c : ℝ), ∀ (z : ℝ × (Fin d → ℝ)), g z = c • z
```

Further definitions in this statement:

- [`NamelessShapes.Challenge.Corollary_1_2_printed`](#def-namelessshapes-challenge-corollary-1-2-printed): **Corollary 1.2, as printed.** "Let `P` and `W(y)` be as in Theorem D.
- [`NamelessShapes.Challenge.VertexFixingIsIdentity`](#def-namelessshapes-challenge-vertexfixingisidentity): Clause (iv) of Theorem D: "in every realization of `P` a projective map that fixes each vertex is the identity".

`#print axioms`:

```text
'NamelessShapes.Solution.corollary_1_2_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Solution.corollary_1_2_print`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W`
  - `NamelessShapes.Challenge.VertexFixingIsIdentity v`
  - `∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0`

**Exact statement of `NamelessShapes.Reflections.projective_symmetries_iff`**, printed by Lean:

```lean
theorem NamelessShapes.Reflections.projective_symmetries_iff {d : ℕ} {G : Type} [Group G]
  (ρ : G →* NamelessShapes.Challenge.O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V]
  (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (W : S → NamelessShapes.Challenge.Realization v) (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W)
  (D : NamelessShapes.Reflections.NamesDetermine v) (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ))
  (hg : ∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0) :
  NamelessShapes.Reflections.projMap g '' Set.range ↑(W y) = Set.range ↑(W y) ↔
    ∃ (h : G),
      h • y = y ∧
        ∃ (c : ℝ),
          c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, (NamelessShapes.Reflections.coordMap (ρ h)) x)
```

Further definitions in this statement:

- [`NamelessShapes.Reflections.NamesDetermine`](#def-namelessshapes-reflections-namesdetermine): Clause (iv): a linear map that keeps the line of each vector `(1, w_a)` is a multiple of the identity.
- [`NamelessShapes.Reflections.coordMap`](#def-namelessshapes-reflections-coordmap): The isometry as an affine map of the coordinates.
- [`NamelessShapes.Reflections.projMap`](#def-namelessshapes-reflections-projmap): The projective map of the linear map `g`; the value has a meaning if the first coordinate of `g (1, x)` is not `0`.

`#print axioms`:

```text
'NamelessShapes.Reflections.projective_symmetries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Reflections.projective_symmetries_iff`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Reflections.NamesDetermine v` (named `D`)
  - `∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0` (named `hg`)

**Exact statement of `NamelessShapes.Reflections.projMap_eq`**, printed by Lean:

```lean
theorem NamelessShapes.Reflections.projMap_eq {d : ℕ} {g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)}
  {r : NamelessShapes.Challenge.O d} {c : ℝ} (c0 : c ≠ 0)
  (h : ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, (NamelessShapes.Reflections.coordMap r) x)) (x : Fin d → ℝ) :
  NamelessShapes.Reflections.projMap g x = (NamelessShapes.Reflections.coordMap r) x
```

Further definitions in this statement:

- [`NamelessShapes.Reflections.coordMap`](#def-namelessshapes-reflections-coordmap): The isometry as an affine map of the coordinates.
- [`NamelessShapes.Reflections.projMap`](#def-namelessshapes-reflections-projmap): The projective map of the linear map `g`; the value has a meaning if the first coordinate of `g (1, x)` is not `0`.

`#print axioms`:

```text
'NamelessShapes.Reflections.projMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hypotheses of `NamelessShapes.Reflections.projMap_eq`:

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `c ≠ 0` (named `c0`)
  - `∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, (NamelessShapes.Reflections.coordMap r) x)` (named `h`)

**Hand proof.** `NamelessShapes/PrintedSolution.lean` (before `corollary_1_2_print`) and `NamelessShapes/ProjectiveSymmetriesIff.lean` (first comment, block HAND PROOF) for the printed form. `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.cor_affine` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Note.** The Lean forms have the data of Theorem D as conditions: the clauses (i) and (ii) (`IsEquivariant`) and the clause (iv). `theorem_D_print` gives polytopes with these properties, so the Lean corollary holds for all polytopes of Theorem D and for more.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.corollary_1_2`; Section 5 has all commands.

### 1.7 Corollary 1.3

**Informal statement.** (printed text)

> Let $d\ge4$, let $G$ be a finite subgroup of $O(d)$ and $k\ge1$, and suppose that $k$ is even or that $G$ contains no reflection. For each $N$ there is a $d$-polytope with more than $N$ vertices that has exactly $k$ projective classes with names and an automorphism group isomorphic to $G$.

**Lean theorem.** `NamelessShapes.Solution.corollary_1_3` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.cor_finite`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.corollary_1_3 : NamelessShapes.Challenge.Corollary_1_3

def NamelessShapes.Challenge.Corollary_1_3 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* O d),
      Function.Injective ⇑ρ →
        ∀ (k : ℕ),
          1 ≤ k →
            (Even k ∨ ∀ (g : G), ¬IsReflection (ρ g)) →
              ∀ (N : ℕ),
                ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                  N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (ShapeSpace v) = k ∧ Nonempty (G ≃* ↥(Aut v))
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection): The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ`
  - `1 ≤ k`
  - `Even k ∨ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)`

**Hand proof.** `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.cor_finite` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.corollary_1_3`; Section 5 has all commands.

### 1.8 Corollary 1.4

**Informal statement.** (printed text)

> Let $d\ge4$, let $\rho\in O(d)$ with $\rho^2=1\ne\rho$, and let $A,B$ be two realizations with rational coordinates of a polytope of dimension less than $d$. For each $N$ there is a $d$-polytope $P$ with more than $N$ vertices, with exactly two automorphisms $1$ and $s$ and exactly two classes with names, and with disjoint lists $e$ and $s(e)$ of vertices, such that in the realizations in one class $e$ and $s(e)$ are marked faces with the shapes $A$ and $B$, and in those in the other class with the shapes $B$ and $A$. There are realizations $w,w'$ in the two different classes with $\rho(w_a)=w'_{s(a)}$ for all names $a$.

**Lean theorem.** `NamelessShapes.Solution.corollary_1_4` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.cor_exchange`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.corollary_1_4 : NamelessShapes.Challenge.Corollary_1_4

def NamelessShapes.Challenge.Corollary_1_4 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (r : O d),
      r * r = 1 →
        r ≠ 1 →
          ∀ (I : Type) [Finite I],
            ∀ k < d,
              ∀ (g : I → Fin k → ℝ),
                IsPolytope g →
                  ∀ (A B : Realization g),
                    (∀ (i : I) (a : Fin k), ∃ (q : ℚ), ↑A i a = ↑q) →
                      (∀ (i : I) (a : Fin k), ∃ (q : ℚ), ↑B i a = ↑q) →
                        ∀ (N : ℕ),
                          ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (e₁ : I → V) (e₂ : I → V)
                            (c₁ : ShapeSpace v) (c₂ : ShapeSpace v) (w₁ : Realization v) (w₂ : Realization v),
                            N < Fintype.card V ∧
                              IsPolytope v ∧
                                s ≠ 1 ∧
                                  (∀ (σ : Equiv.Perm V), IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
                                    c₁ ≠ c₂ ∧
                                      (∀ (c : ShapeSpace v), c = c₁ ∨ c = c₂) ∧
                                        (∀ (i : I), e₂ i = s (e₁ i)) ∧
                                          Disjoint (Set.range e₁) (Set.range e₂) ∧
                                            (∀ (w : Realization v),
                                                cls w = c₁ → IsMarkedFace (↑A) (↑w) e₁ ∧ IsMarkedFace (↑B) (↑w) e₂) ∧
                                              (∀ (w : Realization v),
                                                  cls w = c₂ → IsMarkedFace (↑B) (↑w) e₁ ∧ IsMarkedFace (↑A) (↑w) e₂) ∧
                                                cls w₁ = c₁ ∧
                                                  cls w₂ = c₂ ∧ ∀ (a : V), r (point (↑w₁ a)) = point (↑w₂ (s a))
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.IsMarkedFace`](#def-namelessshapes-challenge-ismarkedface): `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map of the vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.
- [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point): The list `x` of coordinates as a point of the Euclidean space.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `r * r = 1`
  - `r ≠ 1`
  - `Finite I` (instance)
  - `k < d`
  - `NamelessShapes.Challenge.IsPolytope g`
  - `∀ (i : I) (a : Fin k), ∃ (q : ℚ), ↑A i a = ↑q`
  - `∀ (i : I) (a : Fin k), ∃ (q : ℚ), ↑B i a = ↑q`

**Hand proof.** `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.cor_exchange` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.corollary_1_4`; Section 5 has all commands.

### 1.9 Theorem E

**Informal statement.** (printed text)

> Let $P$ be a $d$-polytope, $d\ge1$, and let $T$ be an affine reflection that takes the set of vertices of a realization $w$ of $P$ onto itself. Let $s\in\operatorname{Aut}(P)$ be the automorphism with $T(w_a)=w_{s(a)}$. If the connected component of $[w]$ in $\mathcal M(P)$ is compact, then one of the following holds.
>
> **(i)** $P$ has a facet $A$ with $s(A)\ne A$ such that each vertex of $P$ is in $A$ or in $s(A)$.
>
> **(ii)** $P$ has a vertex $a$ with $s(a)\ne a$ such that each facet of $P$ contains $a$ or $s(a)$.

**Lean theorem.** `NamelessShapes.Solution.theorem_E` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.thm_E`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.theorem_E : NamelessShapes.Challenge.Theorem_E

def NamelessShapes.Challenge.Theorem_E : Prop :=
∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
  IsPolytope v →
    ∀ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ),
      IsAffineReflection T →
        ⇑T '' Set.range ↑w = Set.range ↑w →
          ∃! s : Equiv.Perm V,
            (∀ (a : V), T (↑w a) = ↑w (s a)) ∧
              s ∈ Aut v ∧
                (IsCompact (connectedComponent (cls w)) →
                  (∃ (A : Set V), IsFacet v A ∧ IsFacet v (⇑s '' A) ∧ ⇑s '' A ≠ A ∧ A ∪ ⇑s '' A = Set.univ) ∨
                    ∃ (a : V), s a ≠ a ∧ ∀ (Z : Set V), IsFacet v Z → a ∈ Z ∨ s a ∈ Z)
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.IsFacet`](#def-namelessshapes-challenge-isfacet): A facet: a maximal proper face.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.IsAffineReflection`](#def-namelessshapes-challenge-isaffinereflection): An affine reflection: an affine map `T ≠ 1` with `T T = 1` that fixes each point of the hyperplane `b + ∑ a_k x_k = 0`, `a ≠ 0`.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

**`#print axioms`:**

```text
'NamelessShapes.Solution.theorem_E' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v`
  - `NamelessShapes.Challenge.IsAffineReflection T`
  - `⇑T '' Set.range ↑w = Set.range ↑w`

**Hand proof.** `NamelessShapes/ShortProofs/TheoremE.lean` (first comment, block HAND PROOF) follows the printed proof. `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N1.thm_E` in `Library/NamelessSpaces/NamelessIntro.lean`.

**Note.** Lean says more than the print: the permutation `s` with `T(w_a) = w_(s(a))` exists, is unique, and is an automorphism. The print takes these three facts for granted. Lean does not ask `d ≥ 1`; for `d = 0` there is no affine reflection.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.theorem_E`; Section 5 has all commands.

### 1.10 The condition (1.1) is needed (text after Theorem E)

**Informal statement.** (printed text)

> In Section 8 we prove the theorem and show by the group of the cube that (1.1) cannot be dropped in any dimension $d\ge4$.

**Lean theorem.** `NamelessShapes.Solution.condition_is_needed` (file `NamelessShapes/Solution.lean`). Further names for this entry: `NamelessShapes.condition_needed`.

**Exact statement**, printed by Lean:

```lean
theorem NamelessShapes.Solution.condition_is_needed : NamelessShapes.Challenge.Condition_needed

def NamelessShapes.Challenge.Condition_needed : Prop :=
∀ (d : ℕ), 4 ≤ d → ¬StatementD d False

def NamelessShapes.Challenge.StatementD : ℕ → Prop → Prop :=
fun (d : ℕ) (condition : Prop) ↦
  ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* O d),
    Function.Injective ⇑ρ →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
        IsBasic S →
          S.Nonempty →
            ActsByBasicMaps G S →
              (condition → ∀ (g : G), IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                  (∀ (h : G) (j : J), h • j = j → h = 1) →
                    ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                      (∀ (j : J), r j < d) →
                        (∀ (j : J), IsPolytope (φ j)) →
                          ∀ (F : (j : J) → ↑S → Realization (φ j)),
                            (∀ (j : J) (i : I j) (a : Fin (r j)),
                                NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a) →
                              ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                    φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                  (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                    ∀ (N : ℕ),
                                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ :
                                        ShapeSpace v ≃ₜ ↑S) (W : ↑S → Realization v) (e : (j : J) → I j → V),
                                        N < Fintype.card V ∧
                                          IsPolytope v ∧
                                            IsEquivariant ρ v s Θ W ∧
                                              (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                (∀ (h : G) (j : J) (i : I (h • j)),
                                                    e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                  ∀ (w : Realization v) (j : J),
                                                    IsMarkedFace (↑(F j (Θ (cls w)))) (↑w) (e j)
```

**Definitions.** The statement uses these definitions of the project; everything else is from Mathlib.

- [`NamelessShapes.Challenge.StatementD`](#def-namelessshapes-challenge-statementd): The statement of Theorem D in the dimension `d`.
- [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso): `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.
- [`NamelessShapes.Challenge.IsRegular`](#def-namelessshapes-challenge-isregular): A regular function on `S`: one quotient of two polynomials with rational coefficients whose denominator has no zero on `S`.
- [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso): The bijection `σ` of the names is an isomorphism of the face lattices.
- [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps): `G` acts on `S` by basic maps.
- [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace): `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.
- [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o): The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.
- [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization): `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.
- [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut): `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.
- [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant): The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`.
- [`NamelessShapes.Challenge.IsMarkedFace`](#def-namelessshapes-challenge-ismarkedface): `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map of the vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`.
- [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope): `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.
- [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection): The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.
- [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic): A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.
- [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls): The class with names of a realization.
- [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface): `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.
- [`NamelessShapes.Challenge.IsBasicMap`](#def-namelessshapes-challenge-isbasicmap): A basic map on `S`: it is continuous, and for some continuous map `e` the set of the points `(y, e y, f y)` is a basic set.
- [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed): `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`.
- [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point): The list `x` of coordinates as a point of the Euclidean space.

**`#print axioms`:**

```text
'NamelessShapes.Solution.condition_is_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.**

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`

**Hand proof.** `NamelessShapes/Solution.lean`, first comment, block HAND PROOF, has the step from the library to `Challenge.lean`. The theorem in the terms of `Library/` is in `NamelessShapes/Statements.lean`, whose first comment has the proof in short; the full proof is written before `PL.N2.NoRef.condition_needed` in `Library/NamelessSpaces/NeedNoref.lean`.

**Note.** Lean says more than the print in one point: Theorem D without (1.1) is false already in the weaker form of `Challenge.lean` (regular coordinates, no clause (iv)). The Lean statement does not name the group. The proof uses the group of all signed permutations of the coordinates, as the paper does.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms NamelessShapes.Solution.condition_is_needed`; Section 5 has all commands.

### 1.11 Theorem 8.9

**Informal statement** (printed text of Theorem 8.9 in Section 8; the introduction has the theorem in a row of Table 2)

> Let $P$ be a $4$-polytope, and let an affine reflection take the set of the vertices of a realization $w$ of $P$ onto itself. If the component of $[w]$ in $\mathcal M(P)$ is compact, then $P$ is projectively unique, and $P$ has at most nine vertices. The product of two triangles shows that nine is attained.

**Lean theorem.** `AuditExtra.Solution.Theorem_8_9` (file `AuditExtra/Solution.lean`). Further names for this entry: `NamelessShapes.Reflections.mirror_compact_four`, `NamelessShapes.Reflections.nine_attained`; they are the parts from which it is proved, and [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), entry "8.9, theorem", has their statements.

**Exact statement**, printed by Lean:

```lean
theorem AuditExtra.Solution.Theorem_8_9 : AuditExtra.Challenge.Theorem_8_9

def AuditExtra.Challenge.Theorem_8_9 : Prop :=
(∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ),
    IsPolytope v → HasMirrorInCompactComponent v → IsProjectivelyUnique v ∧ Nat.card V ≤ 9) ∧
  ∀ (p q : Fin 3 → Fin 2 → ℝ),
    IsPolytope p →
      IsPolytope q →
        IsPolytope (planeProduct p q) ∧ Nat.card (Fin 3 × Fin 3) = 9 ∧ HasMirrorInCompactComponent (planeProduct p q)
```

**Definitions.** The statement uses `IsPolytope`, `Realization`, `IsAffineReflection`, `ShapeSpace` and `cls` of `NamelessShapes/Challenge.lean` (Section 3), and three definitions of `AuditExtra/Challenge.lean`: `IsProjectivelyUnique`, the shape space with names is one point; `planeProduct`, the product of two polygons of the plane; `HasMirrorInCompactComponent`, the hypothesis of the theorem.

```lean
def AuditExtra.Challenge.IsProjectivelyUnique : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ ∃ (c : ShapeSpace v), ∀ (c' : ShapeSpace v), c' = c

def AuditExtra.Challenge.planeProduct : {I J : Type} → (I → Fin 2 → ℝ) → (J → Fin 2 → ℝ) → I × J → Fin 4 → ℝ :=
fun {I J : Type} (p : I → Fin 2 → ℝ) (q : J → Fin 2 → ℝ) (x : I × J) ↦ ![p x.1 0, p x.1 1, q x.2 0, q x.2 1]

def AuditExtra.Challenge.HasMirrorInCompactComponent : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∃ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ),
    IsAffineReflection T ∧ ⇑T '' Set.range ↑w = Set.range ↑w ∧ IsCompact (connectedComponent (cls w))
```

**`#print axioms`:**

```text
'AuditExtra.Solution.Theorem_8_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Hypotheses.** Cited theorems taken as hypotheses: **none**.

**Hand proof.** `AuditExtra/Solution.lean`, first comment, block HAND PROOF, for the step from the two theorems of `MirrorDimensionFour.lean`; the first comment of that file has the main proof in words.

**Note.** Two AI readers compared this statement with the print and found no difference (`NamelessShapes/Readings/main-statements/`). The print says "the product of two triangles"; Lean proves the last clause for every two triangles.

**Commit and toolchain.** Release `shape-spaces-v2.7`, leanprover/lean4:v4.36.0-rc1; Section 4 says how you get and compare the commit hash. **Reproduction.** `bash check.sh NamelessShapes`, then `#print axioms AuditExtra.Solution.Theorem_8_9` with `import AuditExtra.Solution`; Section 5 has all commands.

## 2. The other statements of the paper

`CLAIMS.tsv` has 104 rows beside those of Sections 1.1 to 1.10. The six rows that release `shape-spaces-v2.1` added and the three that release `shape-spaces-v2.2` adds are in [VERIFY-ADDED.md](VERIFY-ADDED.md); 95 rows are in [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), in the same form: printed text, Lean name, exact statement, axioms and hypotheses. They include the nine statements that are only in the longer edition (Theorem 4.3, Corollaries 4.4 to 4.6, Corollary 5.2, Theorem 8.16, Lemmas 8.17 and 8.18, Theorem 8.19), and Theorems 8.9, 8.11 and 8.13 with their corollaries. Theorems C and D and Corollary 1.2 stand there once more, with all their Lean names, so that file has 98 entries. The definitions that only these statements use are in [VERIFY-DEFINITIONS.md](VERIFY-DEFINITIONS.md).

## 3. The definitions that the main theorems use

Each definition of the project that a statement of Section 1 uses, directly or through another definition. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the paper, and for standard notions with the usual definition from general knowledge (no book page was opened), and gives examples on which you can test them.

### File `NamelessShapes/Challenge.lean`

<a id="def-namelessshapes-challenge-ispolytope"></a>
**`NamelessShapes.Challenge.IsPolytope`** (line 54). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def NamelessShapes.Challenge.IsPolytope : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-namelessshapes-challenge-isface"></a>
**`NamelessShapes.Challenge.IsFace`** (line 58). `Z` is the set of the names of the vertices of a face: an affine function `b + ∑ a_k x_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def NamelessShapes.Challenge.IsFace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-namelessshapes-challenge-isfacet"></a>
**`NamelessShapes.Challenge.IsFacet`** (line 63). A facet: a maximal proper face.

```lean
def NamelessShapes.Challenge.IsFacet : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set V), IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface).

<a id="def-namelessshapes-challenge-iscombiso"></a>
**`NamelessShapes.Challenge.IsCombIso`** (line 67). The bijection `σ` of the names is an isomorphism of the face lattices.

```lean
def NamelessShapes.Challenge.IsCombIso : {V V' : Type} → {d : ℕ} → (V → Fin d → ℝ) → (V' → Fin d → ℝ) → V ≃ V' → Prop :=
fun {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') ↦
  ∀ (Z : Set V), IsFace v Z ↔ IsFace w (⇑σ '' Z)
```

Uses: [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface).

<a id="def-namelessshapes-challenge-isprojiso"></a>
**`NamelessShapes.Challenge.IsProjIso`** (line 71). `σ` is induced by a projective map: a linear bijection of `ℝ × ℝ^d` carries each vector `(1, v i)` to a positive multiple of `(1, w (σ i))`.

```lean
def NamelessShapes.Challenge.IsProjIso : {V V' : Type} → {d : ℕ} → (V → Fin d → ℝ) → (V' → Fin d → ℝ) → V ≃ V' → Prop :=
fun {V V' : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : V' → Fin d → ℝ) (σ : V ≃ V') ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ), ∀ (i : V), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-namelessshapes-challenge-realization"></a>
**`NamelessShapes.Challenge.Realization`** (line 78). `Real(P)`: the polytopes in `ℝ^d` with the names and the faces of `v`, with the topology of the lists of points.

```lean
@[reducible] def NamelessShapes.Challenge.Realization : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { w : V → Fin d → ℝ // IsPolytope w ∧ IsCombIso v w (Equiv.refl V) }
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-shapespace"></a>
**`NamelessShapes.Challenge.ShapeSpace`** (line 81). `𝓜(P)`, the shape space with names: the realizations modulo the projective maps that keep the names, with the quotient topology.

```lean
@[reducible] def NamelessShapes.Challenge.ShapeSpace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quot fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-shapespace-sub0"></a>
**`NamelessShapes.Challenge.ShapeSpace₀`** (line 84). `𝓜₀(P)`, the shape space without names: the realizations modulo all projective maps, with the quotient topology.

```lean
@[reducible] def NamelessShapes.Challenge.ShapeSpace₀ : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quot fun (w w' : Realization v) ↦ ∃ (σ : V ≃ V), IsProjIso (↑w) (↑w') σ
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-cls"></a>
**`NamelessShapes.Challenge.cls`** (line 87). The class with names of a realization.

```lean
@[reducible] def NamelessShapes.Challenge.cls : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → Realization v → ShapeSpace v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) ↦
  Quot.mk (fun (w w' : Realization v) ↦ IsProjIso (↑w) (↑w') (Equiv.refl V)) w
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-cls-sub0"></a>
**`NamelessShapes.Challenge.cls₀`** (line 90). The class without names of a realization.

```lean
@[reducible] def NamelessShapes.Challenge.cls₀ : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → Realization v → ShapeSpace₀ v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) ↦
  Quot.mk (fun (w w' : Realization v) ↦ ∃ (σ : V ≃ V), IsProjIso (↑w) (↑w') σ) w
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-challenge-aut"></a>
**`NamelessShapes.Challenge.Aut`** (line 93). `Aut(P)`: the automorphisms of the face lattice, as permutations of the names.

```lean
def NamelessShapes.Challenge.Aut : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Subgroup (Equiv.Perm V) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { carrier := {σ : Equiv.Perm V | IsCombIso v v σ}, mul_mem' := @Aut._proof_1 V d v, one_mem' := Aut._proof_2 v,
    inv_mem' := @Aut._proof_3 V d v }
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso).

<a id="def-namelessshapes-challenge-isrenamed"></a>
**`NamelessShapes.Challenge.IsRenamed`** (line 105). `w' = σ w`, the realization `w` with the names changed by `σ`: `w'_{σ a} = w_a`.

```lean
def NamelessShapes.Challenge.IsRenamed : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → Equiv.Perm V → Realization v → Realization v → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Equiv.Perm V) (w w' : Realization v) ↦ ∀ (a : V), ↑w' (σ a) = ↑w a
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-ismarkedface"></a>
**`NamelessShapes.Challenge.IsMarkedFace`** (line 109). `e` is a marked face of `w` with the shape of `F`: the points `w (e i)` are the vertices of one face of `w`, each listed once, and an injective linear map of the vectors `(1, x)` carries each vertex `F i` to a positive multiple of `w (e i)`.

```lean
def NamelessShapes.Challenge.IsMarkedFace : {I V : Type} →
  {r d : ℕ} → (I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → Prop :=
fun {I V : Type} {r d : ℕ} (F : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) ↦
  Function.Injective e ∧
    IsFace w (Set.range e) ∧
      ∃ (φ : ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (c : I → ℝ),
        Function.Injective ⇑φ ∧ ∀ (i : I), 0 < c i ∧ φ (1, F i) = c i • (1, w (e i))
```

Uses: [`NamelessShapes.Challenge.IsFace`](#def-namelessshapes-challenge-isface).

<a id="def-namelessshapes-challenge-isbasic"></a>
**`NamelessShapes.Challenge.IsBasic`** (line 118). A basic set: the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.

```lean
def NamelessShapes.Challenge.IsBasic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (E : Finset (MvPolynomial ν ℚ)) (P : Finset (MvPolynomial ν ℚ)),
    S = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.aeval x) f}
```

<a id="def-namelessshapes-challenge-isregular"></a>
**`NamelessShapes.Challenge.IsRegular`** (line 122). A regular function on `S`: one quotient of two polynomials with rational coefficients whose denominator has no zero on `S`.

```lean
def NamelessShapes.Challenge.IsRegular : {ν : Type} → {S : Set (ν → ℝ)} → (↑S → ℝ) → Prop :=
fun {ν : Type} {S : Set (ν → ℝ)} (f : ↑S → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (y : ↑S), (MvPolynomial.aeval ↑y) q ≠ 0 ∧ f y = (MvPolynomial.aeval ↑y) p / (MvPolynomial.aeval ↑y) q
```

<a id="def-namelessshapes-challenge-isbasicmap"></a>
**`NamelessShapes.Challenge.IsBasicMap`** (line 126). A basic map on `S`: it is continuous, and for some continuous map `e` the set of the points `(y, e y, f y)` is a basic set.

```lean
def NamelessShapes.Challenge.IsBasicMap : {ν μ : Type} → {S : Set (ν → ℝ)} → (↑S → μ → ℝ) → Prop :=
fun {ν μ : Type} {S : Set (ν → ℝ)} (f : ↑S → μ → ℝ) ↦
  Continuous f ∧
    ∃ (κ : Type) (_ : Finite κ) (e : ↑S → κ → ℝ),
      Continuous e ∧ IsBasic (Set.range fun (y : ↑S) ↦ Sum.elim (↑y) (Sum.elim (e y) (f y)))
```

Uses: [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic).

<a id="def-namelessshapes-challenge-actsbybasicmaps"></a>
**`NamelessShapes.Challenge.ActsByBasicMaps`** (line 131). `G` acts on `S` by basic maps.

```lean
def NamelessShapes.Challenge.ActsByBasicMaps : (G : Type) →
  [inst : Group G] → {ν : Type} → (S : Set (ν → ℝ)) → [MulAction G ↑S] → Prop :=
fun (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G ↑S] ↦ ∀ (g : G), IsBasicMap fun (y : ↑S) ↦ ↑(g • y)
```

Uses: [`NamelessShapes.Challenge.IsBasicMap`](#def-namelessshapes-challenge-isbasicmap).

<a id="def-namelessshapes-challenge-issemialgebraic"></a>
**`NamelessShapes.Challenge.IsSemialgebraic`** (line 135). Semialgebraic over `ℚ`: a finite union of basic sets.

```lean
def NamelessShapes.Challenge.IsSemialgebraic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦ ∃ (F : Set (Set (ν → ℝ))), F.Finite ∧ (∀ B ∈ F, IsBasic B) ∧ S = ⋃₀ F
```

Uses: [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic).

<a id="def-namelessshapes-challenge-orbitspace"></a>
**`NamelessShapes.Challenge.OrbitSpace`** (line 138). `S/G`, the space of the orbits, with the quotient topology.

```lean
@[reducible] def NamelessShapes.Challenge.OrbitSpace : (G : Type) →
  [inst : Group G] → (S : Type) → [MulAction G S] → Type :=
fun (G : Type) [Group G] (S : Type) [MulAction G S] ↦ Quot fun (y y' : S) ↦ ∃ (g : G), g • y = y'
```

<a id="def-namelessshapes-challenge-o"></a>
**`NamelessShapes.Challenge.O`** (line 143). The group `O(d)`: the linear isometries of the Euclidean space `ℝ^d`.

```lean
@[reducible] def NamelessShapes.Challenge.O : ℕ → Type :=
fun (d : ℕ) ↦ EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)
```

<a id="def-namelessshapes-challenge-point"></a>
**`NamelessShapes.Challenge.point`** (line 146). The list `x` of coordinates as a point of the Euclidean space.

```lean
@[reducible] def NamelessShapes.Challenge.point : {d : ℕ} → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
fun {d : ℕ} (x : Fin d → ℝ) ↦ WithLp.toLp 2 x
```

<a id="def-namelessshapes-challenge-isreflection"></a>
**`NamelessShapes.Challenge.IsReflection`** (line 149). The orthogonal reflection in a hyperplane through `0`: the hyperplane is the orthogonal complement of a vector `a ≠ 0`.

```lean
def NamelessShapes.Challenge.IsReflection : {d : ℕ} → O d → Prop :=
fun {d : ℕ} (r : O d) ↦ ∃ (a : EuclideanSpace ℝ (Fin d)), a ≠ 0 ∧ r = (ℝ ∙ a)ᗮ.reflection
```

Uses: [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o).

<a id="def-namelessshapes-challenge-isaffinereflection"></a>
**`NamelessShapes.Challenge.IsAffineReflection`** (line 152). An affine reflection: an affine map `T ≠ 1` with `T T = 1` that fixes each point of the hyperplane `b + ∑ a_k x_k = 0`, `a ≠ 0`.

```lean
def NamelessShapes.Challenge.IsAffineReflection : {d : ℕ} → ((Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) → Prop :=
fun {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) ↦
  T ≠ AffineMap.id ℝ (Fin d → ℝ) ∧
    (∀ (x : Fin d → ℝ), T (T x) = x) ∧
      ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ (x : Fin d → ℝ), b + ∑ k : Fin d, a k * x k = 0 → T x = x
```

<a id="def-namelessshapes-challenge-iscomplex"></a>
**`NamelessShapes.Challenge.IsComplex`** (line 158). A complex on the set `ι`: a set of non-empty subsets of `ι` that contains all non-empty subsets of its members.

```lean
def NamelessShapes.Challenge.IsComplex : {ι : Type} → Set (Finset ι) → Prop :=
fun {ι : Type} (K : Set (Finset ι)) ↦ ∀ F ∈ K, F.Nonempty ∧ ∀ F' ⊆ F, F'.Nonempty → F' ∈ K
```

<a id="def-namelessshapes-challenge-space"></a>
**`NamelessShapes.Challenge.space`** (line 162). `|K|`: the points `x` with `x_i ≥ 0` and `∑ x_i = 1` whose support is a member of `K`.

```lean
def NamelessShapes.Challenge.space : {ι : Type} → [Fintype ι] → Set (Finset ι) → Set (ι → ℝ) :=
fun {ι : Type} [Fintype ι] (K : Set (Finset ι)) ↦
  {x : ι → ℝ | (∀ (i : ι), 0 ≤ x i) ∧ ∑ i : ι, x i = 1 ∧ ∃ F ∈ K, ∀ (i : ι), i ∈ F ↔ x i ≠ 0}
```

<a id="def-namelessshapes-challenge-star"></a>
**`NamelessShapes.Challenge.Star`** (line 171). `T_m`, the star with `m` legs: `m` copies of `[0,1)` with their points `0` identified, with the quotient topology.

```lean
@[reducible] def NamelessShapes.Challenge.Star : ℕ → Type :=
fun (m : ℕ) ↦ Quot fun (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0
```

<a id="def-namelessshapes-challenge-isequivariant"></a>
**`NamelessShapes.Challenge.IsEquivariant`** (line 234). The clauses (i) and (ii) of Theorem D, and the words before them: the realizations `W y` are continuous in `y` and `W y` is in the class `Θ⁻¹(y)`; (i) `Θ(s(g) c) = g Θ(c)`; (ii) the isometry `g` takes the vertex `a` of `W y` to the vertex `s(g) a` of `W (g y)`.

```lean
structure NamelessShapes.Challenge.IsEquivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type}
  [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ : ShapeSpace v ≃ₜ S)
  (W : S → Realization v) : Prop
number of parameters: 12
fields:
  NamelessShapes.Challenge.IsEquivariant.continuous : Continuous W
  NamelessShapes.Challenge.IsEquivariant.inClass : ∀ (y : S), cls (W y) = Θ.symm y
  NamelessShapes.Challenge.IsEquivariant.equivariant : ∀ (g : G) (w w' : Realization v),
      IsRenamed (↑(s g)) w w' → Θ (cls w') = g • Θ (cls w)
  NamelessShapes.Challenge.IsEquivariant.isometry : ∀ (g : G) (y : S) (a : V),
      (ρ g) (point (↑(W y) a)) = point (↑(W (g • y)) (↑(s g) a))
constructor:
  NamelessShapes.Challenge.IsEquivariant.mk {G : Type} [Group G] {d : ℕ} {ρ : G →* O d} {S : Type} [TopologicalSpace S]
    [MulAction G S] {V : Type} {v : V → Fin d → ℝ} {s : G ≃* ↥(Aut v)} {Θ : ShapeSpace v ≃ₜ S} {W : S → Realization v}
    (continuous : Continuous W) (inClass : ∀ (y : S), cls (W y) = Θ.symm y)
    (equivariant : ∀ (g : G) (w w' : Realization v), IsRenamed (↑(s g)) w w' → Θ (cls w') = g • Θ (cls w))
    (isometry : ∀ (g : G) (y : S) (a : V), (ρ g) (point (↑(W y) a)) = point (↑(W (g • y)) (↑(s g) a))) :
    IsEquivariant ρ v s Θ W
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point).

<a id="def-namelessshapes-challenge-statementd"></a>
**`NamelessShapes.Challenge.StatementD`** (line 243). The statement of Theorem D in the dimension `d`.

```lean
def NamelessShapes.Challenge.StatementD : ℕ → Prop → Prop :=
fun (d : ℕ) (condition : Prop) ↦
  ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* O d),
    Function.Injective ⇑ρ →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
        IsBasic S →
          S.Nonempty →
            ActsByBasicMaps G S →
              (condition → ∀ (g : G), IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                  (∀ (h : G) (j : J), h • j = j → h = 1) →
                    ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                      (∀ (j : J), r j < d) →
                        (∀ (j : J), IsPolytope (φ j)) →
                          ∀ (F : (j : J) → ↑S → Realization (φ j)),
                            (∀ (j : J) (i : I j) (a : Fin (r j)),
                                NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a) →
                              ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                    φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                  (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                    ∀ (N : ℕ),
                                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(Aut v)) (Θ :
                                        ShapeSpace v ≃ₜ ↑S) (W : ↑S → Realization v) (e : (j : J) → I j → V),
                                        N < Fintype.card V ∧
                                          IsPolytope v ∧
                                            IsEquivariant ρ v s Θ W ∧
                                              (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                (∀ (h : G) (j : J) (i : I (h • j)),
                                                    e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                  ∀ (w : Realization v) (j : J),
                                                    IsMarkedFace (↑(F j (Θ (cls w)))) (↑w) (e j)
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRegular`](#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsMarkedFace`](#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls).

### File `NamelessShapes/PrintedStatements.lean`

<a id="def-namelessshapes-challenge-theorem-c-printed"></a>
**`NamelessShapes.Challenge.Theorem_C_printed`** (line 32). **Theorem C, as printed.** "Let `G` be a finite group that acts on a non-empty basic set `S` by basic maps, let `d ≥ 4`, and suppose that `G` is isomorphic to a subgroup of `O(d)` that contains no reflection.

```lean
def NamelessShapes.Challenge.Theorem_C_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G],
      ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
            Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) →
          ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
            NamelessShapes.Challenge.IsBasic S →
              S.Nonempty →
                NamelessShapes.Challenge.ActsByBasicMaps G S →
                  ∀ (N : ℕ),
                    ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                      NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (Θ₀ :
                      NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.OrbitSpace G ↑S),
                      N < Fintype.card V ∧
                        NamelessShapes.Challenge.IsPolytope v ∧
                          (∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
                              NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                                Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ∧
                            ∀ (w : NamelessShapes.Challenge.Realization v),
                              Θ₀ (NamelessShapes.Challenge.cls₀ w) =
                                Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : G), g • y = y')
                                  (Θ (NamelessShapes.Challenge.cls w))) ∧
        ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
              Function.Injective ⇑ρ ∧ ∀ (g : G), LinearMap.det ↑(ρ g).toLinearEquiv = 1) →
            ∃ (ρ : G →* NamelessShapes.Challenge.O d),
              Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) ∧
          ((∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ) →
              ∃ (ρ : G →* NamelessShapes.Challenge.O d),
                Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)) ∧
            (Nat.card G < d →
              ∃ (ρ : G →* NamelessShapes.Challenge.O d),
                Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g))
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.OrbitSpace`](#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRenamed`](#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.cls₀`](#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.ShapeSpace₀`](#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-challenge-vertexfixingisidentity"></a>
**`NamelessShapes.Challenge.VertexFixingIsIdentity`** (line 53). Clause (iv) of Theorem D: "in every realization of `P` a projective map that fixes each vertex is the identity".

```lean
def NamelessShapes.Challenge.VertexFixingIsIdentity : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (w : NamelessShapes.Challenge.Realization v) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ),
    (∀ (a : V), g (1, ↑w a) = k a • (1, ↑w a)) → ∃ (c : ℝ), ∀ (z : ℝ × (Fin d → ℝ)), g z = c • z
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-theorem-d-printed"></a>
**`NamelessShapes.Challenge.Theorem_D_printed`** (line 61). **Theorem D, as printed.** "Let `d ≥ 4`, let `G` be a finite subgroup of `O(d)` that acts on a non-empty basic set `S` by basic maps, and suppose that (1.1) no element of `G` that is a reflection in a hyperplane fixes a point of `S`.

```lean
def NamelessShapes.Challenge.Theorem_D_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* NamelessShapes.Challenge.O d),
      Function.Injective ⇑ρ →
        ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
          NamelessShapes.Challenge.IsBasic S →
            S.Nonempty →
              NamelessShapes.Challenge.ActsByBasicMaps G S →
                (∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                  ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                    (∀ (h : G) (j : J), h • j = j → h = 1) →
                      ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                        (∀ (j : J), r j < d) →
                          (∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)) →
                            ∀ (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j)),
                              (∀ (j : J) (i : I j) (a : Fin (r j)),
                                  NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (x : Unit) ↦ ↑(F j y) i a) →
                                ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                  (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                      φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                    (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                        ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                      ∀ (N : ℕ),
                                        ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s :
                                          G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                                          NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W :
                                          ↑S → NamelessShapes.Challenge.Realization v) (e : (j : J) → I j → V),
                                          N < Fintype.card V ∧
                                            NamelessShapes.Challenge.IsPolytope v ∧
                                              NamelessShapes.Challenge.IsEquivariant ρ v s Θ W ∧
                                                (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                  (∀ (h : G) (j : J) (i : I (h • j)),
                                                      e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                    (∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                                                        NamelessShapes.Challenge.IsMarkedFace
                                                          (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w) (e j)) ∧
                                                      NamelessShapes.Challenge.VertexFixingIsIdentity v
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ActsByBasicMaps`](#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.VertexFixingIsIdentity`](#def-namelessshapes-challenge-vertexfixingisidentity), [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsMarkedFace`](#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.IsBasic`](#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsBasicMap`](#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.Challenge.cls`](#def-namelessshapes-challenge-cls).

<a id="def-namelessshapes-challenge-corollary-1-2-printed"></a>
**`NamelessShapes.Challenge.Corollary_1_2_printed`** (line 89). **Corollary 1.2, as printed.** "Let `P` and `W(y)` be as in Theorem D.

```lean
def NamelessShapes.Challenge.Corollary_1_2_printed : Prop :=
∀ (G : Type) [inst : Group G] (d : ℕ) (ρ : G →* NamelessShapes.Challenge.O d) (S : Type) [inst_1 : TopologicalSpace S]
  [inst_2 : MulAction G S] (V : Type) [Finite V] (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v),
  NamelessShapes.Challenge.IsEquivariant ρ v s Θ W →
    NamelessShapes.Challenge.VertexFixingIsIdentity v →
      ∀ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
        (∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0) →
          ((fun (x : Fin d → ℝ) ↦ (g (1, x)).1⁻¹ • (g (1, x)).2) '' Set.range ↑(W y) = Set.range ↑(W y) ↔
            ∃ (h : G),
              h • y = y ∧
                ∃ (c : ℝ),
                  c ≠ 0 ∧
                    ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, ((ρ h) (NamelessShapes.Challenge.point x)).ofLp))
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.VertexFixingIsIdentity`](#def-namelessshapes-challenge-vertexfixingisidentity), [`NamelessShapes.Challenge.Aut`](#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsEquivariant`](#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.point`](#def-namelessshapes-challenge-point).

### File `NamelessShapes/ProjectiveStabilizer.lean`

<a id="def-namelessshapes-reflections-namesdetermine"></a>
**`NamelessShapes.Reflections.NamesDetermine`** (line 205). Clause (iv): a linear map that keeps the line of each vector `(1, w_a)` is a multiple of the identity.

```lean
def NamelessShapes.Reflections.NamesDetermine : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (w : NamelessShapes.Challenge.Realization v) (g : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ),
    (∀ (a : V), g (1, ↑w a) = k a • (1, ↑w a)) → ∃ (c : ℝ), ∀ (z : ℝ × (Fin d → ℝ)), g z = c • z
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](#def-namelessshapes-challenge-ispolytope).

### File `NamelessShapes/ProjectiveSymmetriesIff.lean`

<a id="def-namelessshapes-reflections-projmap"></a>
**`NamelessShapes.Reflections.projMap`** (line 35). The projective map of the linear map `g`; the value has a meaning if the first coordinate of `g (1, x)` is not `0`.

```lean
def NamelessShapes.Reflections.projMap : {d : ℕ} →
  ((ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) → (Fin d → ℝ) → Fin d → ℝ :=
fun {d : ℕ} (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) ↦ (g (1, x)).1⁻¹ • (g (1, x)).2
```

### File `NamelessShapes/ReflectionsCompact.lean`

<a id="def-namelessshapes-reflections-coordmap"></a>
**`NamelessShapes.Reflections.coordMap`** (line 291). The isometry as an affine map of the coordinates.

```lean
def NamelessShapes.Reflections.coordMap : {d : ℕ} → NamelessShapes.Challenge.O d → (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ :=
fun {d : ℕ} (r : NamelessShapes.Challenge.O d) ↦
  (↑(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ∘ₗ ↑r.toLinearEquiv ∘ₗ ↑(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).toAffineMap
```

Uses: [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o).

### File `NamelessShapes/TheoremCGroups.lean`

<a id="def-namelessshapes-reflections-hasreflectionfree"></a>
**`NamelessShapes.Reflections.HasReflectionFree`** (line 31). `G` is isomorphic to a subgroup of `O(d)` that contains no reflection.

```lean
def NamelessShapes.Reflections.HasReflectionFree : ℕ → (G : Type) → [Group G] → Prop :=
fun (d : ℕ) (G : Type) [Group G] ↦
  ∃ (ρ : G →* NamelessShapes.Challenge.O d),
    Function.Injective ⇑ρ ∧ ∀ (g : G), ¬NamelessShapes.Challenge.IsReflection (ρ g)
```

Uses: [`NamelessShapes.Challenge.O`](#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsReflection`](#def-namelessshapes-challenge-isreflection).

## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `shape-spaces-v2.7` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**The commit of this release.** A file cannot contain the hash of its own commit. So the hash is not here, and you check it in two steps.

1. Ask git for the commit of the tag. If the paper or an archive record of the release prints a hash, compare the two:

```bash
git rev-parse 'shape-spaces-v2.7^{commit}'
```

2. Compare the files with this guide. This guide lies outside the three folders of Lean files, so it can hold their hashes. The command must print exactly the lines below:

```bash
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain comparator.json formalization.yaml Challenge.lean Solution.lean Library NamelessShapes AuditExtra; do echo "$(git rev-parse "shape-spaces-v2.7:$f")  $f"; done
```

```text
9e61c961585f2db330e7ceed80ba79c02f6e7dc5  check.sh
98cebe4199fd82a0ac3c5f36558c75eb5842e727  lakefile.toml
1dd297e35299aee7c5777c13f2ec818d603205b2  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
a608116a6b95ce5e8a904c3fc4514e953635b5ab  comparator.json
66589b8c6ec6fd27bd8d4f0ece2f160c4c932871  formalization.yaml
5c2e2758bec824d70362570f942e8056fba2d94a  Challenge.lean
3ea3cbc999bfbe3f7bd5f2607cd48715eb5aa77c  Solution.lean
b5879bb418cd72c96069bff5843eac186f599523  Library
38845d23e597da1f6cad6567fb6ce801905e6cd0  NamelessShapes
aa12a3860f816c1971f5ddf42e8767ec59ea5e42  AuditExtra
```

These hashes do not cover this guide with its other parts, `README.md`, `TEXT-WITHOUT-NUMBERS.md` and the licences; only the commit hash covers them.

If step 2 agrees, the Lean files, the settings and the check script are the ones that this guide describes, whatever the commit is. Run it before you build. The command reads the tag and not the files on your disk; `git status --porcelain` must print nothing, and then your files are those of the tag. A ZIP download has no tag, so use `git clone`. If only step 1 fails, the tag was moved
or a different revision was cited; `git log --oneline shape-spaces-v2.7` and the changes of this file show what is new. A later revision gets a new tag (`-v2.8`, `-v3`); a published tag is not moved.

## 5. How to repeat the check

You need Linux (macOS not tested), `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names; `README.md` has the lines that install elan, and the disk and memory that you need. The step `lake comparator` below is optional; it needs Linux and the program `bwrap` (package `bubblewrap`).

```bash
git clone https://github.com/latitude441/shape-spaces-lean
cd shape-spaces-lean
git checkout shape-spaces-v2.7
# now do step 2 of Section 4: compare the hashes
git status --porcelain                      # must print nothing
lake exe cache get                          # compiled Mathlib
bash check.sh NamelessShapes
```

The last line must be `CHECK PASS: NamelessShapes`. The script builds the paper, `AuditExtra/` and the library, lists the axioms of 348 names (the theorems of the table and of `Solution.lean`, every theorem of `AuditExtra/`, and the proposition `SurfacesAreTriangulable`; the script calls them all theorems), and compares the list with `NamelessShapes/AXIOMS.txt`. It does not compare the statements of theorems with this guide; the hashes of Section 4 do. If a file has a changed statement together with a proof of it, the script can still pass.

**What was run for the Lean files of this release, and what was not.** They are those of `shape-spaces-v2.5`, for which the runs were made. The runs in this table, without the last row, were on 1 January 2027, on a rented Linux machine, on the Lean files, the settings and the `check.sh` of this release, with the toolchain and the packages of Section 4 and the compiled Mathlib of `lake exe cache get`. After them only texts changed. Since then these are this page and its three other parts, `README.md`, `TEXT-WITHOUT-NUMBERS.md`, `NamelessShapes/Readings/main-statements/README.md`, `CITATION.cff` and `formalization.yaml`.

| Run | Result |
|---|---|
| `lake build NamelessShapes AuditExtra Challenge Solution Library` from an empty build folder: all 895 Lean files | completed, no error (19954 jobs) |
| `bash check.sh NamelessShapes` | `CHECK PASS: NamelessShapes` (19947 jobs; 348 names, only the three standard axioms; the list is equal to `AXIOMS.txt`) |
| `lake comparator --config comparator.json` | `Your solution is okay!`: the 12 theorems of `Solution.lean` have the statements of `Challenge.lean` and use only the three permitted axioms, and the kernel of Lean accepts the proofs |
| the same comparison with the kernels con-ron and NanoDa of this Lean version added to a copy of `comparator.json` | `Your solution is okay!`: both accept (con-ron 79161 declarations), and the kernel of Lean accepts |
| the same comparison with a changed `Challenge.lean`, in which Theorem 8.9 has the number 8 in the place of 9 | refused, as it must be: "Challenge and solution theorem statement do not match: 'Palomar.theorem_8_9'" |
| the long comparison of 32 statements below, with the sandbox and the kernel of Lean | `Your solution is okay!` |
| `leanchecker` on all 895 modules, with the commands below | not run on this release; on `shape-spaces-v2.4`, which has the same Lean files: no line `FAIL` |

The sandbox was on for `lake comparator`, but the machine does not let `bwrap` make a new `/proc` and a new process space. A small script stood in for `bwrap`: it makes a private process space first and then starts `bwrap` with a read-only view of its `/proc`.

The statements and definitions in this guide were printed from the compiled files of `shape-spaces-v2.2`; no statement or definition of `Library/`, `NamelessShapes/` and `AuditExtra/` has changed since.

**Line numbers.** The line numbers in this guide were computed again for `shape-spaces-v2.4`; the Lean files have not changed since.

**The two files `Challenge.lean` and `Solution.lean` in the root folder.** They belong, with `comparator.json` and `formalization.yaml`, to the Palomar registry of formal proofs. `Challenge.lean` imports Mathlib only. It repeats the definitions of `NamelessShapes/Challenge.lean`, `NamelessShapes/PrintedStatements.lean` and `AuditExtra/Challenge.lean` that it needs, and states 12 theorems, with `sorry` in the place of the proof. Eleven are statements of the paper: Theorems A to E and 8.9, Corollaries 1.1 to 1.4, and the sentence that condition (1.1) is needed. None of them says less than the print; Corollary 1.2, Theorem E and the sentence on (1.1) say more. The twelfth, Corollary 4.5, is not in the paper and comes from the longer edition. `Solution.lean` proves them from `AuditExtra/Solution.lean` and `NamelessShapes/PrintedSolution.lean`. In `shape-spaces-v2.3` these files had 10 theorems, with the weaker forms of Theorems C and D and of Corollary 1.2. This command compares the two; it needs `bwrap`, as below:

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

**What it costs.** Measured on 28 December 2026 on a busy shared machine with 32 processors, Ubuntu 22.04, all from an empty folder, with `LEAN_NUM_THREADS=8`:

| | Release `shape-spaces-v2` (884 Lean files) |
|---|---|
| Time | `lake exe cache get`: 82 seconds, with the download of Lean. `check.sh`: 23 minutes (1356 seconds) |
| Memory | up to 5.8 GB for one Lean process, and up to 20 GB for all processes together at one moment. This is resident memory; it counts the compiled Mathlib, which the processes share, once for each of them |
| Disk | 17 GB in all: the build 5.5 GB, Mathlib and its packages 7.3 GB, Lean 3.1 GB in `~/.elan`, the download cache 0.5 GB in `~/.cache/mathlib` |

For release `shape-spaces-v2.2` we built all 893 Lean files, with `LEAN_NUM_THREADS=4`, on a machine that many other programs used at the same time: the 889 files of `Library/` and `NamelessShapes/` took about one hour, with one interruption after which the build went on, and the four files of `AuditExtra/` took less than one minute. So we have no build of all files of that release from an empty folder without a stop. We have one for the Lean files of `shape-spaces-v2.5`, which are those of this release: all 895 Lean files in 31 minutes, with `LEAN_NUM_THREADS=10`, on a rented machine that ran other builds at the same time.

**Fewer processors or less memory.** `LEAN_NUM_THREADS=4 bash check.sh NamelessShapes` runs at most four Lean processes at one time. It takes longer. Without this line Lean uses all processors of the machine, and each process needs its own memory. We did not test a machine with 16 GB.

`check.sh` runs step 1 without output; `tail -f .lake/build-NamelessShapes.log` in a second shell follows it. The warnings in this log are harmless.

**Look at one theorem yourself.** This prints the theorem, its statement and its axioms from the compiled files, in the form of this guide:

```bash
cat > .lake/look.lean <<'EOF'
import NamelessShapes.Solution
set_option pp.unicode.fun true
set_option pp.funBinderTypes true
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 1000000
#check NamelessShapes.Solution.theorem_A
open NamelessShapes.Challenge in
#print NamelessShapes.Challenge.Theorem_A
#print axioms NamelessShapes.Solution.theorem_A
EOF
lake env lean .lake/look.lean
```

The five `set_option` lines are the options with which Lean printed the statements and definitions of this guide. Without them Lean leaves out types, for example `{x | ...}` in place of `{x : Fin n → ℝ | ...}`. The line `open NamelessShapes.Challenge in` gives the short names, such as `IsPolytope` in place of `NamelessShapes.Challenge.IsPolytope`. With these lines `#print` gives the text of Section 1.1, word for word and line for line.
For another entry, change the import to the file that the entry names, and change the names:

- `#check NAME` gives the text that the guide has after the word `theorem`. A long line can break at another place; the words are the same.
- `#print NAME` gives a definition. Keep the line `open NamelessShapes.Challenge in` for the definitions in the file `NamelessShapes/Challenge.lean`, and leave it out for all others: the guide has the full names there.
- Some definitions in `VERIFY-DEFINITIONS.md` have `_root_.Module` where the command prints `Module`. This is the same name.

**Compare the solution with the challenge (optional).** The Lean toolchain has a program for this, `lake comparator`. It checks that each main theorem of `Solution.lean`, `PrintedSolution.lean` and `AuditExtra/Solution.lean` has exactly the statement in
`Challenge.lean`, `PrintedStatements.lean` or `AuditExtra/Challenge.lean`, that it uses only the three standard axioms, and that the kernel of Lean accepts the whole proof again from an export. The first file below states the main theorems again, from these three files only, without a proof. The names `AuditExtra.Solution.…` are second names, one for each printed form; Theorem 8.9 has only this one.
The `sorry` in it is the place of the proof that the solution must give.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import NamelessShapes.PrintedStatements
import AuditExtra.Challenge
theorem NamelessShapes.Solution.theorem_A : NamelessShapes.Challenge.Theorem_A := sorry
theorem NamelessShapes.Solution.theorem_B : NamelessShapes.Challenge.Theorem_B := sorry
theorem NamelessShapes.Solution.corollary_1_1 : NamelessShapes.Challenge.Corollary_1_1 := sorry
theorem NamelessShapes.Solution.theorem_C : NamelessShapes.Challenge.Theorem_C := sorry
theorem NamelessShapes.Solution.theorem_D : NamelessShapes.Challenge.Theorem_D := sorry
theorem NamelessShapes.Solution.corollary_1_2 : NamelessShapes.Challenge.Corollary_1_2 := sorry
theorem NamelessShapes.Solution.corollary_1_3 : NamelessShapes.Challenge.Corollary_1_3 := sorry
theorem NamelessShapes.Solution.corollary_1_4 : NamelessShapes.Challenge.Corollary_1_4 := sorry
theorem NamelessShapes.Solution.theorem_E : NamelessShapes.Challenge.Theorem_E := sorry
theorem NamelessShapes.Solution.condition_is_needed : NamelessShapes.Challenge.Condition_needed := sorry
theorem NamelessShapes.Solution.theorem_C_print : NamelessShapes.Challenge.Theorem_C_printed := sorry
theorem NamelessShapes.Solution.theorem_D_print : NamelessShapes.Challenge.Theorem_D_printed := sorry
theorem NamelessShapes.Solution.corollary_1_2_print : NamelessShapes.Challenge.Corollary_1_2_printed := sorry
theorem NamelessShapes.Solution.theorem_4_3_print : NamelessShapes.Challenge.Theorem_4_3_printed := sorry
theorem NamelessShapes.Solution.corollary_4_4_print : NamelessShapes.Challenge.Corollary_4_4_printed := sorry
theorem NamelessShapes.Solution.corollary_4_5_print : NamelessShapes.Challenge.Corollary_4_5_printed := sorry
theorem NamelessShapes.Solution.corollary_4_6_print : NamelessShapes.Challenge.Corollary_4_6_printed := sorry
theorem AuditExtra.Solution.Theorem_8_9 : AuditExtra.Challenge.Theorem_8_9 := sorry
theorem AuditExtra.Solution.Theorem_A : AuditExtra.Challenge.Theorem_A := sorry
theorem AuditExtra.Solution.Theorem_B : AuditExtra.Challenge.Theorem_B := sorry
theorem AuditExtra.Solution.Corollary_1_1 : AuditExtra.Challenge.Corollary_1_1 := sorry
theorem AuditExtra.Solution.Theorem_C : AuditExtra.Challenge.Theorem_C := sorry
theorem AuditExtra.Solution.Theorem_D : AuditExtra.Challenge.Theorem_D := sorry
theorem AuditExtra.Solution.Corollary_1_2 : AuditExtra.Challenge.Corollary_1_2 := sorry
theorem AuditExtra.Solution.Corollary_1_3 : AuditExtra.Challenge.Corollary_1_3 := sorry
theorem AuditExtra.Solution.Corollary_1_4 : AuditExtra.Challenge.Corollary_1_4 := sorry
theorem AuditExtra.Solution.Theorem_E : AuditExtra.Challenge.Theorem_E := sorry
theorem AuditExtra.Solution.Theorem_4_3 : AuditExtra.Challenge.Theorem_4_3 := sorry
theorem AuditExtra.Solution.Corollary_4_4 : AuditExtra.Challenge.Corollary_4_4 := sorry
theorem AuditExtra.Solution.Corollary_4_5 : AuditExtra.Challenge.Corollary_4_5 := sorry
theorem AuditExtra.Solution.Corollary_4_6 : AuditExtra.Challenge.Corollary_4_6 := sorry
theorem AuditExtra.Solution.Condition_needed : AuditExtra.Challenge.Condition_needed := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "AuditExtra.Solution", "theorem_names": ["NamelessShapes.Solution.theorem_A", "NamelessShapes.Solution.theorem_B", "NamelessShapes.Solution.corollary_1_1", "NamelessShapes.Solution.theorem_C", "NamelessShapes.Solution.theorem_D", "NamelessShapes.Solution.corollary_1_2", "NamelessShapes.Solution.corollary_1_3", "NamelessShapes.Solution.corollary_1_4", "NamelessShapes.Solution.theorem_E", "NamelessShapes.Solution.condition_is_needed", "NamelessShapes.Solution.theorem_C_print", "NamelessShapes.Solution.theorem_D_print", "NamelessShapes.Solution.corollary_1_2_print", "NamelessShapes.Solution.theorem_4_3_print", "NamelessShapes.Solution.corollary_4_4_print", "NamelessShapes.Solution.corollary_4_5_print", "NamelessShapes.Solution.corollary_4_6_print", "AuditExtra.Solution.Theorem_8_9", "AuditExtra.Solution.Theorem_A", "AuditExtra.Solution.Theorem_B", "AuditExtra.Solution.Corollary_1_1", "AuditExtra.Solution.Theorem_C", "AuditExtra.Solution.Theorem_D", "AuditExtra.Solution.Corollary_1_2", "AuditExtra.Solution.Corollary_1_3", "AuditExtra.Solution.Corollary_1_4", "AuditExtra.Solution.Theorem_E", "AuditExtra.Solution.Theorem_4_3", "AuditExtra.Solution.Corollary_4_4", "AuditExtra.Solution.Corollary_4_5", "AuditExtra.Solution.Corollary_4_6", "AuditExtra.Solution.Condition_needed"], "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
THEOREMS="$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' .lake/compare/VerifyChallenge.lean | tr '\n' ' ')"
BIN="$(dirname "$(elan which lean)")"
lake env lean -o .lake/compare/VerifyChallenge.olean .lake/compare/VerifyChallenge.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/compare"
"$BIN/leanexport" VerifyChallenge -- $KERNEL $THEOREMS > .lake/compare/VerifyChallenge.ndjson
"$BIN/leanexport" AuditExtra.Solution -- $KERNEL $THEOREMS > .lake/compare/Solution.ndjson
unset LEAN_PATH
lake comparator --config .lake/compare/comparator.json --challenge-from-export .lake/compare/VerifyChallenge.ndjson --solution-from-export .lake/compare/Solution.ndjson
```

**In a container.** `lake comparator` runs on Linux only and starts the solution in a sandbox with the program `bwrap` (package `bubblewrap`). Test it first:

```bash
bwrap --ro-bind / / true && echo "the sandbox works"
```

In most containers this fails with `Creating new namespace failed: Operation not permitted`. Then you have two choices. The better one is a virtual machine or a real machine. The other one is to add the option `--inadvisably-no-sandbox` after `lake comparator` in the last line of the block. Lean then prints that the run is not trustworthy: the sandbox protects the verdict against a hostile file that attacks the program itself. So this run shows that the statements agree, that only the three axioms are used and that the kernel accepts the proofs, if you trust that no file here attacks the checker.

Our runs of this long comparison on releases before `shape-spaces-v2.4` were in a container and without the sandbox. On the files of release `shape-spaces-v2.2` we ran the block above with the two options `--paranoid --inadvisably-no-sandbox` for all 32 statements. The program ended with "Your solution is okay!": the 32 statements agree, only the three axioms are used, and all six checkers accept the proofs (the Lean kernel in paranoid mode, lean4lean, nanoda, con-leche, con-ron and the default Lean kernel). This run took 33 minutes. We also ran the comparison with a changed challenge, in which Theorem 8.9 has the number 8 in the place of 9. The program rejected it with "Challenge and solution theorem statement do not match: 'AuditExtra.Solution.Theorem_8_9'". The run on the Lean files of this release is in the table at the start of this section: it had the sandbox, and it used the default kernel of Lean only. The files of this step need about 1 GB of disk.

**Run the kernel again on the compiled files:**

```bash
find Library NamelessShapes AuditExtra -name '*.lean' | sed 's/\.lean$//' | tr / . | sort > .lake/modules.txt
wc -l < .lake/modules.txt                   # the number of modules
xargs -P 4 -I{} sh -c 'lake env leanchecker {} > /dev/null 2>&1 || echo FAIL {}' < .lake/modules.txt
echo "leanchecker: end"                     # no line FAIL before this line: all modules passed
```

For release `shape-spaces-v2.2` we ran `leanchecker` on all 893 modules, one after the other or a few at a time, on a busy machine: all passed. After that run we changed only comments in the four files of `AuditExtra/`, compiled them again and ran `leanchecker` on them again: all four passed. So plan for one or two hours. For the module `NamelessShapes.OnlyTheCentre` it used 2.7 GB of memory; we did not measure the other modules. A smaller number after `-P` runs fewer at one time.

This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` and `SpecificationAudit.md` are our answer; they are not a proof.

**Who read the statements.** The comments of the Lean files have lines `AI reader verdict:` and `Reader:` with the words FAITHFUL, SAME, STRONGER or WEAKER; the first part of `CORRESPONDENCE.md` explains them. The readers were AI systems. They compared the Lean statement with the printed text and did not see the proof.
For the ten main statements (Theorems A to E, Corollaries 1.1 to 1.4 and Theorem 8.9) there are also two newer readings, by AI readers from two makers. They saw the Lean statements without names, comments and proofs, mixed with seven statements that we had changed on purpose. Both found all seven. One reader found no difference in the ten true statements; the other one found one, that Corollary 1.2 has fewer hypotheses in Lean than in print, so that Lean says more. `NamelessShapes/Readings/main-statements/README.md` has the details, also of a first round in which some conventions of the paper were missing.
Each statement of Sections 1.1 to 1.10 has also an older verdict of the first kind. SAME: Theorems A, B and E, Corollaries 1.1, 1.3 and 1.4, and the printed forms of Theorems C and D (`PrintedStatements.lean`). STRONGER: the printed form of Corollary 1.2, and the sentence that (1.1) is needed. WEAKER: the forms of Theorems C and D and of Corollary 1.2 in `NamelessShapes/Challenge.lean`; Section 1 says what they lack and which theorem has it. The notes in Section 1 say where a Lean statement has more than the print. The nine statements of the longer edition have such verdicts too, against the text of that edition. SAME: Theorem 4.3, Corollaries 4.4, 4.5, 4.6 and 5.2 and Theorems 8.16 and 8.19. STRONGER: Lemmas 8.17 and 8.18. For Theorem 4.3 and Corollaries 4.4 to 4.6 the readers saw the theorems of the folder `Fields/`; the printed forms in `PrintedSolution.lean` were written later, and Lean derives them from those theorems. Of these four forms, only Corollary 4.5 has been read without its comments, in the reading that the next sentence describes. On 1 January 2027 an AI reader, who had the 12 statements of the root file `Challenge.lean` without comments and did not have the paper, wrote down in words what they say, and another AI agent compared them with version 2 of the paper: Theorems A, B, C, D and 8.9 and Corollaries 1.1, 1.3 and 1.4 say the same; Corollary 1.2, Theorem E and the sentence on (1.1) say more; none says less; Corollary 4.5 is not in that version, and it says the same as the longer edition.
The folder `NamelessShapes/Readings/` has also the readings of the statements that release `shape-spaces-v2.1` added and of four of the five theorems of `DefinitionTies.lean`. FAITHFUL: `shape_spaces_are_basic_sets`, `spaces_with_names`, `odd_star_symmetry`, `end_point_is_centre`, `only_the_centre`, `rank_le_dimension`, `interval_rank`, `topology_unlabeled`, `same_class_unlabeled`. FAITHFUL ON A SMALLER SCOPE, so the theorem has only a part of the printed text: `odd_actions`, `odd_shapes`, `oriented_shapes`, the entry with `fixed_points_basic`, `basic_maps_fixed_points` and `star_four_legs`, `clause_is_printed`, `graph_homeo`. `Readings/README.md` says what is missing. The theorem `abs_not_basic` of `DefinitionTies.lean` has no reader. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. Compare them yourself.

**A published theorem that is assumed.** No main theorem uses it. The text after Theorem A says that every closed surface occurs. This entry (`NamelessShapes.Remarks.closed_surface`) has the hypothesis `rado`: closed surfaces can be triangulated (Radó 1925).
The triangulation theorem of Łojasiewicz, in the form of Theorem 6.1, has a proof here, which is borrowed in part: the triangulation of a compact semialgebraic set is a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers), and the step from closed sets to the printed form is in `NamelessShapes/Triangulation.lean`.

**Results of related papers.** `Library/` also has theorems of the paper *Universality for projective realization spaces of polytopes and the joint position of marked facets*, reference [15] of the paper ([MF] in these files; DOI 10.5281/zenodo.25703597). It also has steps of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, reference [14] of the paper ([PU] in these files; DOI 10.5281/zenodo.25703394). They are proved here because the proofs above use them. They are results of those papers.

**Text without a Lean statement.** [TEXT-WITHOUT-NUMBERS.md](TEXT-WITHOUT-NUMBERS.md) lists the mathematical sentences of the longer edition that have no number. 32 lines of the list have the word "no", and 5 have the words "in part". Credits to other papers, open questions and the steps inside a printed proof are not in Lean, except the steps in `VERIFY-STATEMENTS.md`. The four longest remarks without a Lean statement are:

- the comparison of the types with the eleven types of Shephard's list, in the introduction and after Theorem 8.9: it is a comparison by hand with a printed table;
- after Question 9.13, the example of the pentagon with the square root of 2;
- in the longer edition, the last paragraph on Theorem 8.16, after its proof: when $s(g)$ exchanges the two facets that contain the polygon, and the example with a group of order two and a finite set $S$;
- in the longer edition, the remark after Theorem 8.19 that the line of its proof is, up to the sign of the parameter, the line of the proof of Theorem 8.13.

**Where Lean and print differ.**

- `NamelessShapes/Challenge.lean` has Theorems C and D and Corollary 1.2 in a form that says less than the print; the `Challenge.lean` of the root folder has the printed forms. Section 1 gives, for each of them, the Lean theorem with the printed form. The comparison program of Section 5 and `check.sh` cover both forms.
- The long comparison of Section 5 covers the 17 statements of `NamelessShapes/Challenge.lean` and `PrintedStatements.lean` and the 15 of `AuditExtra/Challenge.lean`, which are Theorem 8.9 and second names. All other statements you compare by reading `VERIFY-STATEMENTS.md` and `VERIFY-ADDED.md`.
- Some Lean theorems in `VERIFY-STATEMENTS.md` state less than the printed text by themselves, and another theorem in the same entry has the rest. The notes mark them with the word WEAKER and say what is missing.
- For 3 statements there is a second proof (`ShortProofs/`).

**What the audit of the definitions did not settle** (`SpecificationAudit.md`, Section 14). The definitions were compared with the text of the paper and with general knowledge; no book page was opened.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, Mathlib's definitions, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
