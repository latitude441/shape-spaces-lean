# Verification guide, fourth part: statements without a number that the releases `shape-spaces-v2.1` and `shape-spaces-v2.2` add

This file belongs to [VERIFY.md](VERIFY.md), release `shape-spaces-v2.3`. It has the 6 entries for claims in the text without a number that release `shape-spaces-v2.1` added (14 theorems), in the form of [VERIFY-STATEMENTS.md](VERIFY-STATEMENTS.md), and then the definitions that only they use. The last part has the 3 entries (5 theorems) that release `shape-spaces-v2.2` adds to the table. Their proofs are older; no reader has compared them with the print.

The printed text is quoted from `CORRESPONDENCE.md`. The statements, the axioms and the definitions are what Lean prints for the compiled files. The verdicts of the readers are in the notes of each entry; the folder `NamelessShapes/Readings/` has what the readers saw and wrote. Three of the six entries are FAITHFUL ON A SMALLER SCOPE: the note says what is missing.

To see one of them yourself, use the block "Look at one theorem yourself" of `VERIFY.md`, Section 5, with the file that the entry names, for example `import NamelessShapes.SignQuotients` and `#check NamelessShapes.PrintedSentences.interval_rank`.

### text after Corollary 6.7: the centre of a star with an odd number of legs

**Informal statement** (printed text):

> Let a point $p$ of $\mathcal M_0(P)$ have an open neighbourhood that is a star with an odd number of legs and with its centre at $p$. Then $p$ is the class of a realization with a projective symmetry of order two. [...] An end point of $[0,1]$ is an example of such a centre. The condition on the centre is needed: in Figure 1 the whole space on the right is an open neighbourhood of each of its points, but only the centre is the class of a realization with such a symmetry.

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.odd_star_symmetry` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.odd_star_symmetry {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) {m : ℕ} (hm : Odd m) (p : NamelessShapes.Challenge.ShapeSpace₀ v)
  (U : Set (NamelessShapes.Challenge.ShapeSpace₀ v)) (hU : IsOpen U) (hp : p ∈ U)
  (H : ↑U ≃ₜ NamelessShapes.Challenge.Star m)
  (hc :
    ∃ (k : Fin m),
      H ⟨p, hp⟩ =
        Quot.mk (fun (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (k, ⟨0, ⟨le_rfl, one_pos⟩⟩)) :
  ∃ (w : NamelessShapes.Challenge.Realization v) (s : Equiv.Perm V),
    NamelessShapes.Challenge.cls₀ w = p ∧
      s ∈ NamelessShapes.Challenge.Aut v ∧
        s ≠ 1 ∧
          s * s = 1 ∧
            NamelessShapes.Challenge.IsProjIso (↑w) (↑w) s ∧
              ∃ (χ : Fin d → ℤˣ), χ ≠ 1 ∧ ∀ (a : V) (i : Fin d), ↑w (s a) i = ↑↑(χ i) * ↑w a i
```

```text
'NamelessShapes.PrintedSentences.odd_star_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `Odd m` (named `hm`)
  - `IsOpen U` (named `hU`)
  - `p ∈ U` (named `hp`)
  - `∃ (k : Fin m), H ⟨p, hp⟩ = Quot.mk (fun (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (k, ⟨0, ⟨le_rfl, one_pos⟩⟩)` (named `hc`)

**Lean theorem** `NamelessShapes.PrintedSentences.end_point_is_centre` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.end_point_is_centre (e : ↑(Set.Icc 0 1)) (he : ↑e = 0 ∨ ↑e = 1) :
  ∃ (U : Set ↑(Set.Icc 0 1)) (_ : IsOpen U) (h : e ∈ U) (H : ↑U ≃ₜ NamelessShapes.Challenge.Star 1),
    H ⟨e, h⟩ = Quot.mk (fun (p q : Fin 1 × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (0, ⟨0, ⟨le_rfl, one_pos⟩⟩)
```

```text
'NamelessShapes.PrintedSentences.end_point_is_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `↑e = 0 ∨ ↑e = 1` (named `he`)

**Lean theorem** `NamelessShapes.PrintedSentences.only_the_centre` (file `NamelessShapes/OnlyTheCentre.lean`):

```lean
theorem NamelessShapes.PrintedSentences.only_the_centre :
  (∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
        NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover),
        N < Fintype.card V ∧ NamelessShapes.Figure.IsProofPolytope v s Θ) ∧
    ∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v))
      (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover),
      NamelessShapes.Figure.IsProofPolytope v s Θ →
        Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3) ∧
          ∀ (H : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3),
            (∀ (p : NamelessShapes.Challenge.ShapeSpace₀ v),
                ∃ (U : Set (NamelessShapes.Challenge.ShapeSpace₀ v)),
                  U = Set.univ ∧ IsOpen U ∧ p ∈ U ∧ Nonempty (↑U ≃ₜ NamelessShapes.Challenge.Star 3)) ∧
              (∀ (p : NamelessShapes.Challenge.ShapeSpace₀ v),
                  NamelessShapes.PrintedSentences.HasSymmetryOfOrderTwo p ↔
                    H p = NamelessShapes.Figure.pt 0 NamelessShapes.Figure.o) ∧
                ∃ (p : NamelessShapes.Challenge.ShapeSpace₀ v),
                  ¬NamelessShapes.PrintedSentences.HasSymmetryOfOrderTwo p
```

```text
'NamelessShapes.PrintedSentences.only_the_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.PrintedSentences.only_the_identity` (file `NamelessShapes/OnlyTheCentre.lean`):

```lean
theorem NamelessShapes.PrintedSentences.only_the_identity (V : Type) [Finite V] (v : V → Fin 4 → ℝ)
  (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover)
  (h : NamelessShapes.Figure.IsProofPolytope v s Θ)
  (H : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3)
  (w : NamelessShapes.Challenge.Realization v)
  (hw : H (NamelessShapes.Challenge.cls₀ w) ≠ NamelessShapes.Figure.pt 0 NamelessShapes.Figure.o) (τ : Equiv.Perm V)
  (hτ : NamelessShapes.Challenge.IsProjIso (↑w) (↑w) τ) : τ = 1
```

```text
'NamelessShapes.PrintedSentences.only_the_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Figure.IsProofPolytope v s Θ` (named `h`)
  - `H (NamelessShapes.Challenge.cls₀ w) ≠ NamelessShapes.Figure.pt 0 NamelessShapes.Figure.o` (named `hw`)
  - `NamelessShapes.Challenge.IsProjIso (↑w) (↑w) τ` (named `hτ`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Figure.cover`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-cover), [`NamelessShapes.Figure.IsProofPolytope`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-isproofpolytope), [`NamelessShapes.PrintedSentences.HasSymmetryOfOrderTwo`](#def-namelessshapes-printedsentences-hassymmetryofordertwo), [`NamelessShapes.Figure.pt`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-pt), [`NamelessShapes.Figure.o`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-o).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `odd_star_symmetry` FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 5). It says more than the print: on the realization that is found, the symmetry is a change of signs of the coordinates.
- Reader: `end_point_is_centre` FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 6). It is about the space `[0,1]` itself. That `[0,1]` is a space without names is a part of Theorem B.
- Reader: `only_the_centre` FAITHFUL (AI reader, did not see the proof; `Readings/only-the-centre/READING.md`). "The polytope of the figure" is each polytope that the proof of Theorem C can give for the star with three legs (`IsProofPolytope`, as in the entry on the caption of Figure 1); the first clause says that there are such polytopes with more than `N` vertices for each `N`.
- `only_the_identity` is not printed. It says that at the other points each projective symmetry of a realization induces the identity on the vertices. It says nothing on a projective map of infinite order that fixes each vertex.

### text after Corollary 6.7: actions of groups of odd order and free actions

**Informal statement** (printed text):

> Free actions, for which all stabilizers are trivial, and all actions of groups of odd order give no new space, by Theorem 6.6: the space without names is then already a space with names, in general of another polytope (Example 6.5).

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.odd_actions` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.odd_actions (A : Type) [Group A] [Finite A] (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction A ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hA : NamelessShapes.Challenge.ActsByBasicMaps A S)
  (h :
    (∀ (g : A) (y : ↑S), g • y = y → g = 1) ∨
      Odd (Nat.card A) ∨ ∀ (y : ↑S), Odd (Nat.card ↥(MulAction.stabilizer A y))) :
  (∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)),
      NamelessShapes.Challenge.IsBasic R ∧ Nonempty (NamelessShapes.Challenge.OrbitSpace A ↑S ≃ₜ ↑R)) ∧
    (S.Nonempty →
      ∀ (d : ℕ),
        4 ≤ d →
          ∀ (N : ℕ),
            ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
              N < Fintype.card V ∧
                NamelessShapes.Challenge.IsPolytope v ∧
                  Nonempty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.OrbitSpace A ↑S))
```

```text
'NamelessShapes.PrintedSentences.odd_actions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite A` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `NamelessShapes.Challenge.ActsByBasicMaps A S` (named `hA`)
  - `(∀ (g : A) (y : ↑S), g • y = y → g = 1) ∨ Odd (Nat.card A) ∨ ∀ (y : ↑S), Odd (Nat.card ↥(MulAction.stabilizer A y))` (named `h`)

**Lean theorem** `NamelessShapes.PrintedSentences.odd_shapes` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.odd_shapes {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v)
  (h :
    (∀ (w : NamelessShapes.Challenge.Realization v) (s : Equiv.Perm V),
        NamelessShapes.Challenge.IsProjIso (↑w) (↑w) s → s = 1) ∨
      Odd (Nat.card ↥(NamelessShapes.Challenge.Aut v)))
  (e : ℕ) (he : 4 ≤ e) (N : ℕ) :
  ∃ (V' : Type) (x : Fintype V') (v' : V' → Fin e → ℝ),
    N < Fintype.card V' ∧
      NamelessShapes.Challenge.IsPolytope v' ∧
        Nonempty (NamelessShapes.Challenge.ShapeSpace v' ≃ₜ NamelessShapes.Challenge.ShapeSpace₀ v)
```

```text
'NamelessShapes.PrintedSentences.odd_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `(∀ (w : NamelessShapes.Challenge.Realization v) (s : Equiv.Perm V), NamelessShapes.Challenge.IsProjIso (↑w) (↑w) s → s = 1) ∨ Odd (Nat.card ↥(NamelessShapes.Challenge.Aut v))` (named `h`)
  - `4 ≤ e` (named `he`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 7). The scope: finite groups, and all of the sentence but the words "in general of another polytope". No theorem says that the two polytopes are different.
- `odd_actions` is for a finite group that acts on a basic set by basic maps; `odd_shapes` is for the automorphism group of a polytope, so for its space without names.

### sentence of the abstract and Section 1.1: shape spaces with names are the basic sets

**Informal statement** (printed text):

> With labels one gets, again up to homeomorphism, exactly the non-empty real solution sets of finitely many polynomial equations and strict inequalities with rational coefficients, by earlier work and a companion paper.
>
> The normal form of slack matrices [Dob14, GMTW19] shows that $\mathcal M(P)$ is homeomorphic to a *basic set*, that is, to the set of real solutions of finitely many polynomial equations and strict inequalities with rational coefficients. [...] In the companion paper [MF] we show the converse, in a strong form: each non-empty basic set is the shape space of a $d$-polytope, for each $d\ge4$ [MF, Theorem A].

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets :
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
      NamelessShapes.Challenge.IsPolytope v →
        ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)),
          NamelessShapes.Challenge.IsBasic S ∧ S.Nonempty ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S)) ∧
    ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)),
      NamelessShapes.Challenge.IsBasic S →
        S.Nonempty →
          ∀ (d : ℕ),
            4 ≤ d →
              ∀ (N : ℕ),
                ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                  N < Fintype.card V ∧
                    NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S)
```

```text
'NamelessShapes.PrintedSentences.shape_spaces_are_basic_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.PrintedSentences.spaces_with_names` (file `NamelessShapes/ShapeSpacesAndBasicSets.lean`):

```lean
theorem NamelessShapes.PrintedSentences.spaces_with_names (X : Type) [TopologicalSpace X] :
  (∃ (d : ℕ) (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
      NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (X ≃ₜ NamelessShapes.Challenge.ShapeSpace v)) ↔
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)),
      NamelessShapes.Challenge.IsBasic S ∧ S.Nonempty ∧ Nonempty (X ≃ₜ ↑S)
```

```text
'NamelessShapes.PrintedSentences.spaces_with_names' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 4).
- `shape_spaces_are_basic_sets` has the two halves: each polytope of each dimension has a shape space with names that is homeomorphic to a non-empty basic set; each non-empty basic set occurs for each `d ≥ 4`, with more than `N` vertices for each `N`. `spaces_with_names` is the word "exactly".
- The paper cites both halves. Here they have proofs, because the library contains the theorems of [MF] that the paper uses.

### text after Question 9.2: the number q(X)

**Informal statement** (printed text):

> For a non-empty space $X=|\mathcal K|-|\mathcal L|$ let $q(X)$ be the least $r$ such that $X$ is homeomorphic to $S/(\mathbb Z/2)^r$ for a basic set $S$ and an action by basic maps. [...] The proof of Theorem A gives $q(X)\le\dim\mathcal K$, and $q([0,1])=1$ by Theorem B.

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.rank_le_dimension` (file `NamelessShapes/SignQuotients.lean`):

```lean
theorem NamelessShapes.PrintedSentences.rank_le_dimension {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ)
  (hK : NamelessShapes.Challenge.IsComplex K) (hL : NamelessShapes.Challenge.IsComplex L)
  (hd : ∀ F ∈ K, F.card ≤ n + 1) :
  NamelessShapes.PrintedSentences.IsSignQuotient
      (↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L)) n ∧
    NamelessShapes.PrintedSentences.leastRank ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L) ≤
      n
```

```text
'NamelessShapes.PrintedSentences.rank_le_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsComplex K` (named `hK`)
  - `NamelessShapes.Challenge.IsComplex L` (named `hL`)
  - `∀ F ∈ K, F.card ≤ n + 1` (named `hd`)

**Lean theorem** `NamelessShapes.PrintedSentences.interval_rank` (file `NamelessShapes/SignQuotients.lean`):

```lean
theorem NamelessShapes.PrintedSentences.interval_rank :
  NamelessShapes.PrintedSentences.IsSignQuotient (↑(Set.Icc 0 1)) 1 ∧
    NamelessShapes.PrintedSentences.leastRank ↑(Set.Icc 0 1) = 1
```

```text
'NamelessShapes.PrintedSentences.interval_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.PrintedSentences.IsSignQuotient`](#def-namelessshapes-printedsentences-issignquotient), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.PrintedSentences.leastRank`](#def-namelessshapes-printedsentences-leastrank).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: FAITHFUL (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 8).
- `leastRank X` is $q(X)$. In Lean the least element of the empty set is `0`; so each theorem also says that a presentation with the stated `r` exists. The question itself, whether $q$ is bounded, is open and is not in Lean.

### text after Question 9.12: projective maps that preserve the orientation

**Informal statement** (printed text):

> For a given $d\ge1$, which spaces occur without names if the realizations of $d$-polytopes are taken modulo the projective maps that preserve the orientation, that is, if the linear bijection $A$ in Section 2.1 must have a positive determinant? [...] With names the answer is simple: the space consists of two disjoint copies of $\mathcal M(P)$. [...] Its sign does not change under the maps that preserve the orientation, and a reflection changes it. So each class in $\mathcal M(P)$ is divided into two.

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.oriented_shapes` (file `NamelessShapes/OrientedShapes.lean`):

```lean
theorem NamelessShapes.PrintedSentences.oriented_shapes {V : Type} {d : ℕ} {v : V → Fin d → ℝ} [Finite V] (hd : 1 ≤ d)
  (hv : NamelessShapes.Challenge.IsPolytope v) :
  ∃ (H :
    NamelessShapes.PrintedSentences.OrientedShapeSpace v ≃ₜ
      NamelessShapes.Challenge.ShapeSpace v ⊕ NamelessShapes.Challenge.ShapeSpace v),
    (∀ (w : NamelessShapes.Challenge.Realization v),
        H
              (Quot.mk
                (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                  NamelessShapes.PrintedSentences.IsOrientedIso ↑w ↑w')
                w) =
            Sum.inl (NamelessShapes.Challenge.cls w) ∨
          H
              (Quot.mk
                (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                  NamelessShapes.PrintedSentences.IsOrientedIso ↑w ↑w')
                w) =
            Sum.inr (NamelessShapes.Challenge.cls w)) ∧
      ∀ (w w' : NamelessShapes.Challenge.Realization v),
        (∀ (a : V), ↑w' a = NamelessShapes.PrintedSentences.mirrorPoint (↑w a)) →
          H
              (Quot.mk
                (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                  NamelessShapes.PrintedSentences.IsOrientedIso ↑w ↑w')
                w') =
            (H
                (Quot.mk
                  (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                    NamelessShapes.PrintedSentences.IsOrientedIso ↑w ↑w')
                  w)).swap
```

```text
'NamelessShapes.PrintedSentences.oriented_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `1 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.PrintedSentences.OrientedShapeSpace`](#def-namelessshapes-printedsentences-orientedshapespace), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.PrintedSentences.IsOrientedIso`](#def-namelessshapes-printedsentences-isorientediso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.PrintedSentences.mirrorPoint`](#def-namelessshapes-printedsentences-mirrorpoint).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 9). The scope: `d ≥ 1`, as in the question (for `d = 0` the sentence is false), and "its sign" is the copy in which the class lies.
- The print uses the determinant of the vertices of a flag. No theorem here names this determinant or says that it is not `0`; the proof uses a continuous section in its place. The change of sign is stated for the reflection in the first coordinate.
- The question without names is open and is not in Lean.

### text after Question 9.14: the fixed points and the star with four legs

**Informal statement** (printed text):

> The condition on the fixed points is necessary, because the points of a basic set that some basic maps fix form a set that is homeomorphic to a basic set. It is not always satisfied. The star $T_4$ with four legs is homeomorphic to the basic set $\{xy=0,\ x^2+y^2<1\}$. Let a group of order three permute three of the legs and fix the points of the fourth. The set of the fixed points is $T_1=[0,1)$. By Theorem B(i) it is not homeomorphic to a basic set, because each non-empty basic set is a shape space with names.

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.fixed_points_basic` (file `NamelessShapes/SignQuotients.lean`):

```lean
theorem NamelessShapes.PrintedSentences.fixed_points_basic {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν]
  {S : Set (ν → ℝ)} [MulAction G ↑S] (hb : NamelessShapes.Challenge.ActsByBasicMaps G S) (H : Subgroup G) :
  ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)),
    NamelessShapes.Challenge.IsBasic R ∧ Nonempty (↑{y : ↑S | ∀ g ∈ H, g • y = y} ≃ₜ ↑R)
```

```text
'NamelessShapes.PrintedSentences.fixed_points_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hb`)

**Lean theorem** `NamelessShapes.PrintedSentences.basic_maps_fixed_points` (file `NamelessShapes/SignQuotients.lean`):

```lean
theorem NamelessShapes.PrintedSentences.basic_maps_fixed_points {ν : Type} [Finite ν] {S : Set (ν → ℝ)}
  (hS : NamelessShapes.Challenge.IsBasic S) {J : Type} [Finite J] (f : J → ↑S → ↑S)
  (hf : ∀ (j : J), NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) ↦ ↑(f j y)) :
  ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)),
    NamelessShapes.Challenge.IsBasic R ∧ Nonempty (↑{y : ↑S | ∀ (j : J), f j y = y} ≃ₜ ↑R)
```

```text
'NamelessShapes.PrintedSentences.basic_maps_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `Finite J` (instance)
  - `∀ (j : J), NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) ↦ ↑(f j y)` (named `hf`)

**Lean theorem** `NamelessShapes.PrintedSentences.star_four_legs` (file `NamelessShapes/StarFourLegs.lean`):

```lean
theorem NamelessShapes.PrintedSentences.star_four_legs :
  NamelessShapes.Challenge.IsBasic NamelessShapes.PrintedSentences.cross ∧
    ∃ (a : MulAction (Multiplicative (ZMod 3)) ↑NamelessShapes.PrintedSentences.cross) (H :
      NamelessShapes.Challenge.Star 4 ≃ₜ ↑NamelessShapes.PrintedSentences.cross),
      (∀ (g : Multiplicative (ZMod 3)) (k : Fin 4) (t : ↑(Set.Ico 0 1)),
          g • H (Quot.mk (fun (p q : Fin 4 × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (k, t)) =
            H
              (Quot.mk (fun (p q : Fin 4 × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0)
                (NamelessShapes.PrintedSentences.turns (Multiplicative.toAdd g) k, t))) ∧
        (∀ (g : Multiplicative (ZMod 3)), Continuous fun (y : ↑NamelessShapes.PrintedSentences.cross) ↦ g • y) ∧
          (∀ (g : Multiplicative (ZMod 3)),
              NamelessShapes.Challenge.IsSemialgebraic
                {p : Fin 2 ⊕ Fin 2 → ℝ | ∃ (y : ↑NamelessShapes.PrintedSentences.cross), p = Sum.elim ↑y ↑(g • y)}) ∧
            Nonempty
                (↑{y : ↑NamelessShapes.PrintedSentences.cross | ∀ (g : Multiplicative (ZMod 3)), g • y = y} ≃ₜ
                  ↑(Set.Ico 0 1)) ∧
              ∀ (ν : Type) [Finite ν] (B : Set (ν → ℝ)),
                NamelessShapes.Challenge.IsBasic B →
                  IsEmpty
                    (↑{y : ↑NamelessShapes.PrintedSentences.cross | ∀ (g : Multiplicative (ZMod 3)), g • y = y} ≃ₜ ↑B)
```

```text
'NamelessShapes.PrintedSentences.star_four_legs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.PrintedSentences.cross`](#def-namelessshapes-printedsentences-cross), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star), [`NamelessShapes.PrintedSentences.turns`](#def-namelessshapes-printedsentences-turns), [`NamelessShapes.Challenge.IsSemialgebraic`](VERIFY.md#def-namelessshapes-challenge-issemialgebraic).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/text-without-numbers/READING.md`, verdict 10). The scope: "some basic maps" is a finite family of basic maps from the set to itself; an infinite family is not covered. The example with the four legs is stated in full.
- In `star_four_legs` the graphs of the action are semialgebraic over $\mathbb Q$, so the example satisfies the other hypotheses of Question 9.14. The question itself is open and is not in Lean.

## The definitions that only these statements use

The definitions that are not here are in `VERIFY.md`, Section 3, and in `VERIFY-DEFINITIONS.md`; the links lead to them.

### File `NamelessShapes/OnlyTheCentre.lean`

<a id="def-namelessshapes-printedsentences-hassymmetryofordertwo"></a>
**`NamelessShapes.PrintedSentences.HasSymmetryOfOrderTwo`** (line 41). p is the class without names of a realization w with a projective symmetry of order two: a permutation s ≠ 1 of the names with s s = 1 that is induced by a projective map of w to itself.

```lean
def NamelessShapes.PrintedSentences.HasSymmetryOfOrderTwo : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → NamelessShapes.Challenge.ShapeSpace₀ v → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (p : NamelessShapes.Challenge.ShapeSpace₀ v) ↦
  ∃ (w : NamelessShapes.Challenge.Realization v) (s : Equiv.Perm V),
    NamelessShapes.Challenge.cls₀ w = p ∧ s ≠ 1 ∧ s * s = 1 ∧ NamelessShapes.Challenge.IsProjIso (↑w) (↑w) s
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

### File `NamelessShapes/OrientedShapes.lean`

<a id="def-namelessshapes-printedsentences-isorientediso"></a>
**`NamelessShapes.PrintedSentences.IsOrientedIso`** (line 36). A projective map with positive determinant takes `w` to `w'` and keeps the names.

```lean
def NamelessShapes.PrintedSentences.IsOrientedIso : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (w w' : V → Fin d → ℝ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : V → ℝ),
    0 < LinearMap.det ↑g ∧ ∀ (i : V), 0 < k i ∧ g (1, w i) = k i • (1, w' i)
```

<a id="def-namelessshapes-printedsentences-orientedshapespace"></a>
**`NamelessShapes.PrintedSentences.OrientedShapeSpace`** (line 40). The realizations modulo the projective maps that keep the names and preserve the orientation, with the quotient topology.

```lean
@[reducible] def NamelessShapes.PrintedSentences.OrientedShapeSpace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  Quot fun (w w' : NamelessShapes.Challenge.Realization v) ↦ NamelessShapes.PrintedSentences.IsOrientedIso ↑w ↑w'
```

Uses: [`NamelessShapes.PrintedSentences.IsOrientedIso`](#def-namelessshapes-printedsentences-isorientediso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-printedsentences-mirrorpoint"></a>
**`NamelessShapes.PrintedSentences.mirrorPoint`** (line 43). The point x with the sign of its first coordinate changed, for d ≥ 1.

```lean
def NamelessShapes.PrintedSentences.mirrorPoint : {d : ℕ} → (Fin d → ℝ) → Fin d → ℝ :=
fun {d : ℕ} (x : Fin d → ℝ) (k : Fin d) ↦ if ↑k = 0 then -x k else x k
```

### File `NamelessShapes/SignQuotients.lean`

<a id="def-namelessshapes-printedsentences-issignquotient"></a>
**`NamelessShapes.PrintedSentences.IsSignQuotient`** (line 37). X is homeomorphic to S/(Z/2)^r for a basic set S on which (Z/2)^r acts by basic maps.

```lean
def NamelessShapes.PrintedSentences.IsSignQuotient : (X : Type) → [TopologicalSpace X] → ℕ → Prop :=
fun (X : Type) [TopologicalSpace X] (r : ℕ) ↦
  ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (x : MulAction (Fin r → ℤˣ) ↑S),
    NamelessShapes.Challenge.IsBasic S ∧
      NamelessShapes.Challenge.ActsByBasicMaps (Fin r → ℤˣ) S ∧
        Nonempty (X ≃ₜ NamelessShapes.Challenge.OrbitSpace (Fin r → ℤˣ) ↑S)
```

Uses: [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic).

<a id="def-namelessshapes-printedsentences-leastrank"></a>
**`NamelessShapes.PrintedSentences.leastRank`** (line 41). The number q(X): the least r such that X is homeomorphic to S/(Z/2)^r for a basic set S and an action by basic maps.

```lean
def NamelessShapes.PrintedSentences.leastRank : (X : Type) → [TopologicalSpace X] → ℕ :=
fun (X : Type) [TopologicalSpace X] ↦ sInf {r : ℕ | NamelessShapes.PrintedSentences.IsSignQuotient X r}
```

Uses: [`NamelessShapes.PrintedSentences.IsSignQuotient`](#def-namelessshapes-printedsentences-issignquotient).

### File `NamelessShapes/StarFourLegs.lean`

<a id="def-namelessshapes-printedsentences-cross"></a>
**`NamelessShapes.PrintedSentences.cross`** (line 35). The basic set {x y = 0, x^2 + y^2 < 1} of the plane.

```lean
def NamelessShapes.PrintedSentences.cross : Set (Fin 2 → ℝ) :=
{p : Fin 2 → ℝ | p 0 * p 1 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 < 1}
```

<a id="def-namelessshapes-printedsentences-turn"></a>
**`NamelessShapes.PrintedSentences.turn`** (line 47). The three legs 0, 1, 2 are permuted, and the leg 3 is fixed.

```lean
def NamelessShapes.PrintedSentences.turn : Fin 4 → Fin 4 :=
![1, 2, 0, 3]
```

<a id="def-namelessshapes-printedsentences-turns"></a>
**`NamelessShapes.PrintedSentences.turns`** (line 50). The element a of ℤ/3 on the numbers of the legs.

```lean
def NamelessShapes.PrintedSentences.turns : ZMod 3 → Fin 4 → Fin 4 :=
fun (a : ZMod 3) (k : Fin 4) ↦
  if a = 0 then k
  else
    if a = 1 then NamelessShapes.PrintedSentences.turn k
    else NamelessShapes.PrintedSentences.turn (NamelessShapes.PrintedSentences.turn k)
```

Uses: [`NamelessShapes.PrintedSentences.turn`](#def-namelessshapes-printedsentences-turn).

## Added to the table in release `shape-spaces-v2.2`

### text after Theorem 8.1: every automorphism with such a facet or vertex

**Informal statement** (printed text):

> Let $s$ be any automorphism of a polytope $P$ for which there is a facet $A$ as in (i) or a vertex $a$ as in (ii). Then $s$ fixes each class in each compact component of $\mathcal M(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.facet_exchange` (file `NamelessShapes/ReflectionsCompact.lean`):

```lean
theorem NamelessShapes.Reflections.facet_exchange {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v)
  (w : PT4.G.Real v) (hK : IsCompact (connectedComponent (PT4.G.cl w))) {s : V ≃ V} (hs : s ∈ PT4.Grp.combAut v)
  {A : Set V} (hA : PT4Fin.IsFacet v A) (ha : ⇑s '' A ≠ A) (hc : A ∪ ⇑s '' A = Set.univ)
  (hf : ∀ (Z : Set V), PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ ⇑s '' A → ⇑s '' Z = Z) : PU6.IsProjIso (↑w) (↑w) s
```

```text
'NamelessShapes.Reflections.facet_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.

**Lean theorem** `NamelessShapes.Reflections.vertex_exchange` (file `NamelessShapes/ReflectionsCompact.lean`):

```lean
theorem NamelessShapes.Reflections.vertex_exchange {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v)
  (w : PT4.G.Real v) (hK : IsCompact (connectedComponent (PT4.G.cl w))) {s : V ≃ V} (hs : s ∈ PT4.Grp.combAut v) {a : V}
  (ha : s a ≠ a) (hc : ∀ (Z : Set V), PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z)
  (hf : ∀ (b : V), b ≠ a → b ≠ s a → s b = b) : PU6.IsProjIso (↑w) (↑w) s
```

```text
'NamelessShapes.Reflections.vertex_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.

**Differences from the print, and notes:** see the entry with the same title in `NamelessShapes/CORRESPONDENCE.md`.

### Section 8.5: when $\alpha(g)$ is a reflection

**Informal statement** (printed text):

> The element $\alpha(g)$ is a reflection in a hyperplane if and only if $\theta(g)=1$ and $\chi(g)=-1$, or $\theta(g)$ is a reflection of the $n$-gon and $\chi(g)=1$.

**Status:** proved.

**Lean theorem** `NamelessShapes.KeptExact.refl_of_mir` (file `NamelessShapes/KeptCarrier.lean`):

```lean
theorem NamelessShapes.KeptExact.refl_of_mir {n : ℕ} [NeZero n] {w : DihedralGroup n × ℤˣ}
  (h : NamelessShapes.KeptExact.Mir w) : PL.N2.IsRefl (NamelessShapes.KeptExact.tt w)
```

```text
'NamelessShapes.KeptExact.refl_of_mir' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.

**Lean theorem** `NamelessShapes.KeptExact.mir_of_refl` (file `NamelessShapes/KeptCarrier.lean`):

```lean
theorem NamelessShapes.KeptExact.mir_of_refl {n : ℕ} [NeZero n] {w : DihedralGroup n × ℤˣ}
  (h : PL.N2.IsRefl (NamelessShapes.KeptExact.tt w)) : NamelessShapes.KeptExact.Mir w
```

```text
'NamelessShapes.KeptExact.mir_of_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.

**Definitions of the project:**

```lean
def NamelessShapes.KeptExact.Mir : {n : ℕ} → DihedralGroup n × ℤˣ → Prop :=
fun {n : ℕ} (w : DihedralGroup n × ℤˣ) ↦ w.1 = 1 ∧ w.2 = -1 ∨ w.2 = 1 ∧ ∃ (i : ZMod n), w.1 = DihedralGroup.sr i

def NamelessShapes.KeptExact.tt : {n : ℕ} → [NeZero n] → DihedralGroup n × ℤˣ → Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
fun {n : ℕ} [NeZero n] (x : DihedralGroup n × ℤˣ) ↦
  match x with
  | (DihedralGroup.r i, e) =>
    NamelessShapes.KeptExact.BM (NamelessShapes.KeptExact.cu i) (-NamelessShapes.KeptExact.su i)
      (NamelessShapes.KeptExact.su i) (NamelessShapes.KeptExact.cu i) (NamelessShapes.KeptExact.sa e)
      (NamelessShapes.KeptExact.sb e)
  | (DihedralGroup.sr i, e) =>
    NamelessShapes.KeptExact.BM (NamelessShapes.KeptExact.cu i) (-NamelessShapes.KeptExact.su i)
      (-NamelessShapes.KeptExact.su i) (-NamelessShapes.KeptExact.cu i) (NamelessShapes.KeptExact.sa e)
      (NamelessShapes.KeptExact.sb e)
```

**Differences from the print, and notes:** see the entry with the same title in `NamelessShapes/CORRESPONDENCE.md`.

### text after Question 9.2: $q(X)$ and the number of weak inequalities

**Informal statement** (printed text):

> By Corollary 6.3, $q(X)$ is at most the least number of weak inequalities in a description of $X$ as in Theorem A(i).

**Status:** proved.

**Lean theorem** `NamelessShapes.PrintedSentences.weak_is_quotient` (file `NamelessShapes/SignQuotients.lean`):

```lean
theorem NamelessShapes.PrintedSentences.weak_is_quotient {ν : Type} [Finite ν] {k : ℕ} (E : Finset (MvPolynomial ν ℚ))
  (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) :
  NamelessShapes.PrintedSentences.IsSignQuotient (↑(PT4.Cor.Sol E g P)) k
```

```text
'NamelessShapes.PrintedSentences.weak_is_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_8_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_4_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Corollary_4_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditExtra.Solution.Condition_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**.

**Definitions of the project:**

```lean
def PT4.Cor.Sol : {ν : Type} →
  {k : ℕ} → Finset (MvPolynomial ν ℚ) → (Fin k → MvPolynomial ν ℚ) → Finset (MvPolynomial ν ℚ) → Set (ν → ℝ) :=
fun {ν : Type} {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) ↦
  {x : ν → ℝ |
    (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧
      (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h}
```

**Differences from the print, and notes:** see the entry with the same title in `NamelessShapes/CORRESPONDENCE.md`.
