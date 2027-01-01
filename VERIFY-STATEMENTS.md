# Verification guide, second part: the other statements

This file belongs to [VERIFY.md](VERIFY.md), release `shape-spaces-v2.5`. "Section 1", "Section 4" and "Section 5" are sections of that file.

One entry for each row of `CLAIMS.tsv` that Section 1 does not cover, in the order of that table; the six rows that release `shape-spaces-v2.1` added and the three that release `shape-spaces-v2.2` adds are in [VERIFY-ADDED.md](VERIFY-ADDED.md). Theorems C and D and Corollary 1.2 are in Section 1 and stand here once more, with all their Lean names. The printed text is quoted from `CORRESPONDENCE.md`; the first part of that file explains the marks of the references ([MF], [Rad25]) and the words of the readers (SAME, STRONGER, WEAKER). Commit and toolchain: Section 4. Reproduction: Section 5.

A long statement can use many definitions. The entry names those that the statement mentions directly; the text of each definition names those that it uses in turn.

### C, theorem

**Informal statement** (printed text):

> Let $G$ be a finite group that acts on a non-empty basic set $S$ by basic maps, let $d\ge4$, and suppose that $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection. This is so if $G$ is isomorphic to a subgroup of $SO(d)$ or of $O(d-1)$, and for each finite group $G$ if $d>|G|$. For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$ and a homeomorphism $\Theta\colon\mathcal M(P)\to S$ with
>
> $$\Theta(s(g)\,c)=g\,\Theta(c)\qquad\text{for all }g\in G,\ c\in\mathcal M(P),$$
>
> and $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.theorem_C_printed` (file `NamelessShapes/TheoremCGroups.lean`):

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

```text
'NamelessShapes.Reflections.theorem_C_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)

**Lean theorem** `NamelessShapes.Reflections.reflection_free_cases` (file `NamelessShapes/TheoremCGroups.lean`):

```lean
theorem NamelessShapes.Reflections.reflection_free_cases (d : ℕ) (G : Type) [Group G] [Finite G] :
  ((∃ (ρ : G →* NamelessShapes.Challenge.O d),
        Function.Injective ⇑ρ ∧ ∀ (g : G), LinearMap.det ↑(ρ g).toLinearEquiv = 1) →
      NamelessShapes.Reflections.HasReflectionFree d G) ∧
    (1 ≤ d →
        (∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ) →
          NamelessShapes.Reflections.HasReflectionFree d G) ∧
      (Nat.card G < d → NamelessShapes.Reflections.HasReflectionFree d G)
```

```text
'NamelessShapes.Reflections.reflection_free_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)

**Lean theorem** `NamelessShapes.thm_B` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.thm_B :
  (∀ (d : ℕ),
      4 ≤ d →
        ∀ (G : Type) [inst : Group G] [Finite G],
          (∃ (r : G →* PT4.Abs.Ed (d - 1) ≃ₗᵢ[ℝ] PT4.Abs.Ed (d - 1)), Function.Injective ⇑r) →
            ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
              PT4.G.Basic S →
                S.Nonempty →
                  (∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)) →
                    ∀ (N : ℕ),
                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ :
                        PT4.G.Cls v ≃ₜ ↑S) (Θ₀ : PT4.G.Cls0 v ≃ₜ PT4.Cor.Orb G ↑S),
                        N < Fintype.card V ∧
                          PU6.IsPolytope v ∧
                            (∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
                              ∀ (w : PT4.G.Real v),
                                Θ₀ (PT4.G.cl0 w) =
                                  Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : G), g • y = y') (Θ (PT4.G.cl w))) ∧
    ∀ (d : ℕ) (G : Type) [inst : Group G] [Finite G],
      Nat.card G < d → ∃ (r : G →* PT4.Abs.Ed (d - 1) ≃ₗᵢ[ℝ] PT4.Abs.Ed (d - 1)), Function.Injective ⇑r
```

```text
'NamelessShapes.thm_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Solution.theorem_C_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.theorem_C_print : NamelessShapes.Challenge.Theorem_C_printed
```

```text
'NamelessShapes.Solution.theorem_C_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)

**Definitions of the project:** [`NamelessShapes.Reflections.HasReflectionFree`](VERIFY.md#def-namelessshapes-reflections-hasreflectionfree), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic), [`PT4.Equi.BasicMap`](VERIFY-DEFINITIONS.md#def-pt4-equi-basicmap), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls0`](VERIFY-DEFINITIONS.md#def-pt4-g-cls0), [`PT4.Cor.Orb`](VERIFY-DEFINITIONS.md#def-pt4-cor-orb), [`PT4.G.instTopologicalSpaceCls0`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls0), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PL.N1.clsAct`](VERIFY-DEFINITIONS.md#def-pl-n1-clsact), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.cl0`](VERIFY-DEFINITIONS.md#def-pt4-g-cl0), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`NamelessShapes.Challenge.Theorem_C_printed`](VERIFY.md#def-namelessshapes-challenge-theorem-c-printed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `theorem_C_print` SAME as the whole theorem, with the three sufficient conditions (`SO(d)`, `O(d-1)`, `d > |G|`). It is `theorem_C_printed` written with Mathlib and the definitions of `Challenge.lean` only.
- Reader: `thm_B` and `Solution.theorem_C` WEAKER: missing are the groups that embed in `O(d)` without reflections and not in `O(d-1)`, and the case of `SO(d)`. `theorem_C_printed` has them.
- Reader: `theorem_C_printed` SAME. `HasReflectionFree d G` says that `G` is isomorphic to a subgroup of `O(d)` that contains no reflection. The last three clauses are the second sentence; `reflection_free_cases` has them alone.
- `thm_B` and `Theorem_C` of `Challenge.lean` say less than the print: `G` is isomorphic to a subgroup of `O(d-1)`. Their second part says that this is so if `d > |G|`.
- The homeomorphism to `S/G` is included.

### D, theorem

**Informal statement** (printed text):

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

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.theorem_D_basic_marks` (file `NamelessShapes/BasicMarks.lean`):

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

```text
'NamelessShapes.Reflections.theorem_D_basic_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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

**Lean theorem** `NamelessShapes.Reflections.theorem_D_names` (file `NamelessShapes/ProjectiveStabilizer.lean`):

```lean
theorem NamelessShapes.Reflections.theorem_D_names (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G]
  (ρ : G →* NamelessShapes.Challenge.O d) (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hb : NamelessShapes.Challenge.ActsByBasicMaps G S)
  (h11 : ∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) (J : Type) [Finite J]
  [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ)
  (φ : (j : J) → I j → Fin (r j) → ℝ) (hr : ∀ (j : J), r j < d)
  (hφ : ∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j))
  (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j))
  (hF : ∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a)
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

```text
'NamelessShapes.Reflections.theorem_D_names' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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
  - `∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eφ`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eF`)

**Lean theorem** `NamelessShapes.thm_A` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.thm_A (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d)
  (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G ↑S] (hS : PT4.G.Basic S)
  (hn : S.Nonempty) (hb : ∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y))
  (noref : ∀ (g : G), PT4.Syd.IsMirror (ρ g) → ∀ (y : ↑S), g • y ≠ y) (J : Type) [Finite J] [MulAction G J]
  (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ)
  (φ : (j : J) → I j → Fin (r j) → ℝ) (hr : ∀ (j : J), r j < d) (hφ : ∀ (j : J), PU6.IsPolytope (φ j))
  (F : (j : J) → ↑S → PT4.G.Real (φ j))
  (hF : ∀ (j : J) (i : I j) (a : Fin (r j)), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F j y) i a)
  (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
  (eφ :
    ∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
      φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
  (eF :
    ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a))
  (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ : PT4.G.Cls v ≃ₜ ↑S) (W :
    ↑S → PT4.G.Real v) (e : (j : J) → I j → V),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        PL.N1.Realizes ρ v s Θ W ∧
          (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
            (∀ (h : G) (j : J) (i : I (h • j)), e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
              ∀ (w : PT4.G.Real v) (j : J), PT4.G.FaceAs (↑(F j (Θ (PT4.G.cl w)))) (↑w) (e j)
```

```text
'NamelessShapes.thm_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `hρ`)
  - `Finite ν` (instance)
  - `PT4.G.Basic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)` (named `hb`)
  - `∀ (g : G), PT4.Syd.IsMirror (ρ g) → ∀ (y : ↑S), g • y ≠ y` (named `noref`)
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1` (named `free`)
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j < d` (named `hr`)
  - `∀ (j : J), PU6.IsPolytope (φ j)` (named `hφ`)
  - `∀ (j : J) (i : I j) (a : Fin (r j)), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F j y) i a` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eφ`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eF`)

**Lean theorem** `NamelessShapes.Solution.theorem_D_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.theorem_D_print : NamelessShapes.Challenge.Theorem_D_printed
```

```text
'NamelessShapes.Solution.theorem_D_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Reflections.NamesDetermine`](VERIFY.md#def-namelessshapes-reflections-namesdetermine), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic), [`PT4.Equi.BasicMap`](VERIFY-DEFINITIONS.md#def-pt4-equi-basicmap), [`PT4.Syd.IsMirror`](VERIFY-DEFINITIONS.md#def-pt4-syd-ismirror), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.Reg`](VERIFY-DEFINITIONS.md#def-pt4-g-reg), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PL.N1.Realizes`](VERIFY-DEFINITIONS.md#def-pl-n1-realizes), [`PT4.G.FaceAs`](VERIFY-DEFINITIONS.md#def-pt4-g-faceas), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`NamelessShapes.Challenge.Theorem_D_printed`](VERIFY.md#def-namelessshapes-challenge-theorem-d-printed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `theorem_D_print` SAME as the whole theorem, written with Mathlib and the definitions of `Challenge.lean` only. Each coordinate of `F_j` alone is a basic map, and `VertexFixingIsIdentity v` is (iv), written with linear bijections of `ℝ × ℝ^d`. The properties (i) and (ii), that `W` is continuous and that `W(y)` is in the class of `y` are the four clauses of `IsEquivariant`; "without repetition" is the first clause of `IsMarkedFace`.
- Reader: `thm_A` and `Solution.theorem_D` WEAKER: missing are the marked faces whose coordinates are basic maps and not regular, and property (iv). `theorem_D_names` WEAKER: it has (iv), and only the marked faces with basic coordinates are missing. `theorem_D_basic_marks` has both.
- Reader: `theorem_D_basic_marks` SAME as the printed theorem, with basic coordinates and with (iv). `NamesDetermine v` is (iv), written with linear maps of `ℝ × ℝ^d`. `theorem_D_names` is the case of regular coordinates.
- `thm_A` and `Theorem_D` of `Challenge.lean` say less than the print: the coordinates of the marked faces are regular functions, and (iv) is not there.
- `G` is an abstract finite group with an injective homomorphism `ρ` into the group of the linear isometries of `ℝ^d`. `noref` is the condition (1.1).
- The polytope `Φ_j` is given by the list `φ j` of its vertices, in the dimension `r j < d` with the names `I j`. The equality `Φ_(hj) = Φ_j` is written with equalities `eI`, `er` of the sets of names and of the dimensions and with the lists of the vertices.
- In `Statements.lean` the structure `Realizes` holds that `W` is continuous, that the class of `W(y)` is the inverse image of `y` under `Θ`, and the properties (i) and (ii). In `Challenge.lean` this is `IsEquivariant`.
- Property (i) is written in `Statements.lean` with the action of the automorphisms on the classes, and in `Challenge.lean` with pairs of realizations of which one is the renamed other one. `Solution.lean` proves that the two forms are equivalent.
- The marked face is a list `e j` of names, one for each vertex of `Φ_j`. Property (iii) says that `e (h j)` is the image of `e j` under `s(h)`, name by name.
- `StatementD d True` is the theorem with the condition (1.1), and `StatementD d False` is the sentence without it.

### 1.2, corollary

**Informal statement** (printed text):

> Let $P$ and $W(y)$ be as in Theorem D. A projective map that is defined on $\operatorname{conv}W(y)$ takes the set of vertices of $W(y)$ onto itself if and only if it is an element $g\in G$ with $gy=y$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.projective_symmetries_iff` (file `NamelessShapes/ProjectiveSymmetriesIff.lean`):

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

```text
'NamelessShapes.Reflections.projective_symmetries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Reflections.NamesDetermine v` (named `D`)
  - `∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0` (named `hg`)

**Lean theorem** `NamelessShapes.Reflections.projMap_eq` (file `NamelessShapes/ProjectiveSymmetriesIff.lean`):

```lean
theorem NamelessShapes.Reflections.projMap_eq {d : ℕ} {g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)}
  {r : NamelessShapes.Challenge.O d} {c : ℝ} (c0 : c ≠ 0)
  (h : ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, (NamelessShapes.Reflections.coordMap r) x)) (x : Fin d → ℝ) :
  NamelessShapes.Reflections.projMap g x = (NamelessShapes.Reflections.coordMap r) x
```

```text
'NamelessShapes.Reflections.projMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `c ≠ 0` (named `c0`)
  - `∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, (NamelessShapes.Reflections.coordMap r) x)` (named `h`)

**Lean theorem** `NamelessShapes.cor_affine` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.cor_affine {G : Type} [Group G] {d : ℕ} (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) {S : Type}
  [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (s : G ≃* ↥(PT4.Grp.combAut v))
  (Θ : PT4.G.Cls v ≃ₜ S) (W : S → PT4.G.Real v) (H : PL.N1.Realizes ρ v s Θ W) (y : S)
  (T : PT4.Abs.Ed d →ᵃ[ℝ] PT4.Abs.Ed d) :
  ((⇑T '' Set.range fun (a : V) ↦ PT4.Syd.pE (↑(W y) a)) = Set.range fun (a : V) ↦ PT4.Syd.pE (↑(W y) a)) ↔
    ∃ (g : G), g • y = y ∧ ∀ (x : PT4.Abs.Ed d), T x = (ρ g) x
```

```text
'NamelessShapes.cor_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PL.N1.Realizes ρ v s Θ W` (named `H`)

**Lean theorem** `NamelessShapes.Solution.corollary_1_2_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.corollary_1_2_print : NamelessShapes.Challenge.Corollary_1_2_printed
```

```text
'NamelessShapes.Solution.corollary_1_2_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W`
  - `NamelessShapes.Challenge.VertexFixingIsIdentity v`
  - `∀ x ∈ (convexHull ℝ) (Set.range ↑(W y)), (g (1, x)).1 ≠ 0`

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Reflections.NamesDetermine`](VERIFY.md#def-namelessshapes-reflections-namesdetermine), [`NamelessShapes.Reflections.projMap`](VERIFY.md#def-namelessshapes-reflections-projmap), [`NamelessShapes.Reflections.coordMap`](VERIFY.md#def-namelessshapes-reflections-coordmap), [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PL.N1.Realizes`](VERIFY-DEFINITIONS.md#def-pl-n1-realizes), [`PT4.Syd.pE`](VERIFY-DEFINITIONS.md#def-pt4-syd-pe), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`NamelessShapes.Challenge.Corollary_1_2_printed`](VERIFY.md#def-namelessshapes-challenge-corollary-1-2-printed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `corollary_1_2_print` STRONGER: the equivalence is the printed one, and it holds for all `P` and `W` with the properties (i), (ii) and (iv) of Theorem D, for each `d` and each space `S`. It is written with Mathlib and the definitions of `Challenge.lean` only; `VertexFixingIsIdentity` is quoted at Theorem D.
- Reader: `cor_affine` and `Solution.corollary_1_2` WEAKER: missing are the projective maps that are not affine. `projective_symmetries_iff` has them. `projMap_eq` SAME as the words "it is an element `g`": a linear map that is a multiple of `(t, x) ↦ (t, g x)` gives the projective map `g`.
- Reader: `projective_symmetries_iff` SAME: the equivalence for each projective map that is defined on `W(y)`. Its hypotheses are the properties (i), (ii) and (iv) of Theorem D; `NamesDetermine` is (iv). `projMap_eq` is a step: the projective map of a multiple of `g` is the map `g`.
- `cor_affine` and `Corollary_1_2` of `Challenge.lean` are for affine maps only. They do not use (iv), as the text after the proof says.
- Holds in Lean for each polytope and action with the properties that Theorem D gives.

### 2.1, lemma

**Informal statement** (printed text):

> For each polytope $P$ the identity of $\mathrm{Real}(P)$ induces a homeomorphism $\mathcal M(P)/\operatorname{Aut}(P)\to\mathcal M_0(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.lem_forget` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_forget {V : Type} {d : ℕ} {v : V → Fin d → ℝ} :
  ∃ (H : MulAction.orbitRel.Quotient (↥(PT4.Grp.combAut v)) (PT4.G.Cls v) ≃ₜ PT4.G.Cls0 v),
    ∀ (w : PT4.G.Real v), H ⟦PT4.G.cl w⟧ = PT4.G.cl0 w
```

```text
'NamelessShapes.lem_forget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY-DEFINITIONS.md#def-pl-n1-clsact), [`PT4.G.Cls0`](VERIFY-DEFINITIONS.md#def-pt4-g-cls0), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.instTopologicalSpaceCls0`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls0), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PT4.G.cl0`](VERIFY-DEFINITIONS.md#def-pt4-g-cl0).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `lem_forget` STRONGER: `v` can be any list of points, not only a polytope.
- Lean also says that the map comes from the identity of the space of realizations.

### 2.2, lemma

**Informal statement** (printed text):

> Let a finite group $G$ act on a non-empty basic set $S$ by basic maps, and let $\kappa_1$ be a real algebraic number. There are a closed basic set $\hat S\subset\mathbb R^n$, an action of $G$ on $\mathbb R^n$ by permutations of the coordinates that preserves $\hat S$, and an equivariant homeomorphism $\iota\colon S\to\hat S$ whose inverse is regular, such that one coordinate has the constant value $\kappa_1$ on $\hat S$.

**Status:** proved.

**Lean theorem** `NamelessShapes.lem_model` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_model {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G ↑S]
  (hG : ∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
  ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : ↑S ≃ₜ ↑T),
    PT4.G.Basic T ∧
      IsClosed T ∧
        (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun (i : Fin n) ↦ x ((Equiv.symm (π g)) i)) ∈ T) ∧
          (∀ (g : G) (y : ↑S) (i : Fin n), ↑(ι (g • y)) i = ↑(ι y) ((Equiv.symm (π g)) i)) ∧
            (∀ (k : ν), PT4.G.Reg Subtype.val fun (x : { x : Fin n → ℝ // x ∈ T }) ↦ ↑(ι.symm x) k) ∧
              ∃ (j : Fin n), ∀ x ∈ T, x j = κ₁
```

```text
'NamelessShapes.lem_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)` (named `hG`)
  - `IsAlgebraic ℚ κ₁` (named `hκ`)

**Definitions of the project:** [`PT4.Equi.BasicMap`](VERIFY-DEFINITIONS.md#def-pt4-equi-basicmap), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic), [`PT4.G.Reg`](VERIFY-DEFINITIONS.md#def-pt4-g-reg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `lem_model` STRONGER: `S` can be empty. All else is the same.
- `S` may be empty.
- The inverse of `ι` is a projection to coordinates.

### 2.3, lemma

**Informal statement** (printed text):

> Let $G\subset O(d)$ be a finite group. There are $c\in O(d)$ and a real number field $K$ such that all matrices $cgc^{-1}$, $g\in G$, have entries in $K$.

**Status:** proved.

**Lean theorem** `NamelessShapes.lem_field` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_field (d : ℕ) (G : Subgroup ↥(Matrix.orthogonalGroup (Fin d) ℝ)) [Finite ↥G] :
  ∃ (c : ↥(Matrix.orthogonalGroup (Fin d) ℝ)) (K : IntermediateField ℚ ℝ),
    FiniteDimensional ℚ ↥K ∧ ∀ g ∈ G, ∀ (i j : Fin d), ↑(c * g * c⁻¹) i j ∈ K
```

```text
'NamelessShapes.lem_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite ↥G` (instance)

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `lem_field` SAME.
- Holds in each dimension.
- The Lean proof uses an average over the group and a polar decomposition. The printed one uses characters.

### 3.1, lemma

**Informal statement** (printed text):

> Let $M$ be a natural number. There is a $G$-carrier $X$ that does not depend on $y$, with $V_0$ the set of all vertices and with vertices in $K^d$. It has vertices $v_1,\dots,v_M$ such that no facet of $X$ contains two different elements of the set $\{gv_i:g\in G,\ 1\le i\le M\}$, and these $|G|M$ elements are different.

**Status:** proved.

**Lean theorem** `NamelessShapes.lem_base` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_base {d : ℕ} (hd : 4 ≤ d) {G : Type} [Group G] [Finite G]
  (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) (ρi : Function.Injective ⇑ρ) {ν : Type} (S : Set (ν → ℝ))
  [MulAction G ↑S] (κ : ℝ) (j : ν) (hj : ∀ x ∈ S, x j = κ)
  (hK : ∀ (g : G) (i k : Fin d), ((ρ g) (EuclideanSpace.single k 1)).ofLp i ∈ ℚ⟮κ⟯) (M : ℕ) :
  ∃ (V : Type) (x : Fintype V) (pm : G →* Equiv.Perm V) (X : V → Fin d → ℝ) (v : Fin M → V),
    PL.N1.GCarrier ρ S pm (fun (x : ↑S) ↦ X) Set.univ ∧
      (∀ (a : V) (k : Fin d), X a k ∈ ℚ⟮κ⟯) ∧
        (Function.Injective fun (p : G × Fin M) ↦ (pm p.1) (v p.2)) ∧
          ∀ (F : Set V), PT4Fin.IsFacet X F → ∀ (p q : G × Fin M), (pm p.1) (v p.2) ∈ F → (pm q.1) (v q.2) ∈ F → p = q
```

```text
'NamelessShapes.lem_base' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `ρi`)
  - `∀ x ∈ S, x j = κ` (named `hj`)
  - `∀ (g : G) (i k : Fin d), ((ρ g) (EuclideanSpace.single k 1)).ofLp i ∈ ℚ⟮κ⟯` (named `hK`)

**Definitions of the project:** [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PL.N1.GCarrier`](VERIFY-DEFINITIONS.md#def-pl-n1-gcarrier), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `lem_base` SAME. `GCarrier` has the clauses (P1) to (P3) and (G1) to (G4), and the constant family `fun _ => X` says that the carrier does not depend on `y`.
- Stated under the standing reductions of the paper. `K` is the field of one constant coordinate of `S`.

### 3.2, lemma

**Informal statement** (printed text):

> There is a $G$-carrier $X_y$ over $S$ with pairwise disjoint lists $e_j$, $j\in J$, of vertices outside $V_0$ such that $e_{hj}=he_j$, vertex by vertex, and such that $e_j$ is the list of the vertices of a facet of $X_y$ that is projectively equivalent to $F_j(y)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.lem_marks` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_marks {D : ℕ} (hd : 4 ≤ D + 1) {G : Type} [Group G] [Finite G]
  (ρ : G →* PT4.Abs.Ed (D + 1) ≃ₗᵢ[ℝ] PT4.Abs.Ed (D + 1)) (ρi : Function.Injective ⇑ρ) {ν : Type} [Finite ν]
  (S : Set (ν → ℝ)) [MulAction G ↑S] (hS : PT4.G.Basic S) (hn : S.Nonempty)
  (hG : ∀ (g : G) (i : ν), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(g • y) i)
  (noref : ∀ (g : G), PT4.Syd.IsMirror (ρ g) → ∀ (y : ↑S), g • y ≠ y) (κ : ℝ) (j0 : ν) (hj : ∀ x ∈ S, x j0 = κ)
  (hK : ∀ (g : G) (i k : Fin (D + 1)), ((ρ g) (EuclideanSpace.single k 1)).ofLp i ∈ ℚ⟮κ⟯) (J : Type) [Finite J]
  [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ (j : J), Finite (I j)]
  (φ : (j : J) → I j → Fin D → ℝ) (F : (j : J) → ↑S → PT4.G.Real (φ j))
  (hF : ∀ (j : J) (i : I j) (a : Fin D), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F j y) i a)
  (eI : ∀ (h : G) (j : J), I (h • j) = I j)
  (eF :
    ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin D), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) a) :
  ∃ (V : Type) (x : Fintype V) (pm : G →* Equiv.Perm V) (X : ↑S → V → Fin (D + 1) → ℝ) (V0 : Set V) (e :
    (j : J) → I j → V),
    PL.N1.GCarrier ρ S pm X V0 ∧
      (∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
        (∀ (j : J) (i : I j), e j i ∉ V0) ∧
          (∀ (h : G) (j : J) (i : I (h • j)), e (h • j) i = (pm h) (e j (cast (eI h j) i))) ∧
            ∀ (y : ↑S) (j : J), PT4Fin.IsFacet (X y) (Set.range (e j)) ∧ PT4.G.FaceAs (↑(F j y)) (X y) (e j)
```

```text
'NamelessShapes.lem_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ D + 1` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `ρi`)
  - `Finite ν` (instance)
  - `PT4.G.Basic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `∀ (g : G) (i : ν), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(g • y) i` (named `hG`)
  - `∀ (g : G), PT4.Syd.IsMirror (ρ g) → ∀ (y : ↑S), g • y ≠ y` (named `noref`)
  - `∀ x ∈ S, x j0 = κ` (named `hj`)
  - `∀ (g : G) (i k : Fin (D + 1)), ((ρ g) (EuclideanSpace.single k 1)).ofLp i ∈ ℚ⟮κ⟯` (named `hK`)
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1` (named `free`)
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J) (i : I j) (a : Fin D), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F j y) i a` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin D), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) a` (named `eF`)

**Definitions of the project:** [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic), [`PT4.G.Reg`](VERIFY-DEFINITIONS.md#def-pt4-g-reg), [`PT4.Syd.IsMirror`](VERIFY-DEFINITIONS.md#def-pt4-syd-ismirror), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N1.GCarrier`](VERIFY-DEFINITIONS.md#def-pl-n1-gcarrier), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4.G.FaceAs`](VERIFY-DEFINITIONS.md#def-pt4-g-faceas).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `lem_marks` SAME, for the data as after the reductions of Section 3.2. The dimension `d` is `D + 1`.
- Stated under the standing reductions of the paper and the condition on reflections of Theorem D.
- The Lean proof puts all marked facets into one piece. The printed one uses one vertex for each orbit.

### 3.3, lemma

**Informal statement** (printed text):

> The second formula in (3.6) does not depend on the choice of $g$. So $E^r_{gl}[gy](gx)=E^r_l[y](x)$ for all edges $l$ of $\Gamma_0$ and all $g\in G$.

**Status:** proved.

**Lean theorem** `NamelessShapes.cuts_well_defined` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.cuts_well_defined {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)}
  [MulAction G ↑S] {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (hn : ∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (D : PL.N2.CutData G X V0) :
  (∀ (v w : V),
      PL.N2.Eg X V0 v w →
        ∀ (g : G),
          s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) →
            ∀ (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))) (y : ↑S) (z : PT4Fin.Eh (m + 1)),
              (D.Eo (D.rep s(v, w)) r (g⁻¹ • y)) ((PL.N2.ac ↑(ρ g⁻¹)) z) = (D.Ec ρ s(v, w) r y) z) ∧
    ∀ (v w : V),
      PL.N2.Eg X V0 v w →
        ∀ (g : G) (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(g • v, g • w))))
          (r' : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))),
          r ≍ r' →
            ∀ (y : ↑S) (z : PT4Fin.Eh (m + 1)),
              (D.Ec ρ s(g • v, g • w) r (g • y)) ((PL.N2.ac ↑(ρ g)) z) = (D.Ec ρ s(v, w) r' y) z
```

```text
'NamelessShapes.cuts_well_defined' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Definitions of the project:** [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PL.N2.Idx`](VERIFY-DEFINITIONS.md#def-pl-n2-idx), [`PL.N2.turn`](VERIFY-DEFINITIONS.md#def-pl-n2-turn), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PL.N2.CutData.Eo`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-eo), [`PL.N2.ac`](VERIFY-DEFINITIONS.md#def-pl-n2-ac), [`PL.N2.CutData.Ec`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-ec).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `cuts_well_defined` SAME: the first part says that the formula does not depend on `g`, the second part is the last sentence.
- The setting (carrier, slopes, cuts) is written as structures with the formulas of the paper.

### 3.4, lemma

**Informal statement** (printed text):

> The integer $\omega$, the vectors $a^r_l$, the number $\kappa$ and the function $\varepsilon$ can be chosen such that the following holds.
>
> **(a)** $K_y$ is a $d$-polytope, and its face lattice does not depend on $y$. Its vertices are the vertices of $X_y$ outside $V_0$, near which $K_y=X_y$, and the vertices of the facets $Q_v=K_y\cap\{h_v=0\}$. The polytope $Q_v$ is simple, and its facets are given by exactly the forms in $I_v$. The $U_v[y]$ are pairwise disjoint $d$-polytopes with $U_v[y]\cap K_y=Q_v$, and all facet forms and cuts that are not in $I_v$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v[y]$.
>
> **(b)** For each $v\in V_0$ the family $\sigma_v[y]=(h_v[y];I_v[y])$, $y\in S$, is a family of stars that has hosts for each $N$.

**Status:** proved.

**Lean theorem** `NamelessShapes.SameCuts.lemma_3_4_rational` (file `NamelessShapes/SameCuts.lean`):

```lean
theorem NamelessShapes.SameCuts.lemma_3_4_rational {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i) :
  ∃ (D : PL.N2.CutData G X V0) (ω : ℕ),
    NamelessShapes.SameCuts.RationalCuts D ∧
      (∀ v ∈ V0,
          NamelessShapes.SameCuts.RegularCoefficients (PL.N2.hv D ω v) ∧
            ∀ p ∈ PL.N2.IN D v, NamelessShapes.SameCuts.RegularCoefficients (PL.N2.fm ρ D p)) ∧
        NamelessShapes.CarrierStars.ClaimsAB ρ D ω
```

```text
'NamelessShapes.SameCuts.lemma_3_4_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)

**Lean theorem** `NamelessShapes.lem_star` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.lem_star {D : ℕ} {G Q A Φ st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ]
  [MulAction G A] [MulAction G Φ] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)} (hD : 3 ≤ D)
  (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  {x : ↑(PT4.Ari.Basic E0 H0) → A ⊕ G × Q → PT4.Dm.EV (D + 2)} {h : ↑(PT4.Ari.Basic E0 H0) → Φ → PT4.Dm.EV (D + 2)}
  {Z : Φ → A ⊕ G × Q → Prop} (TF : PT4.Jc.TopFam E0 H0 x h Z)
  (x1 : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (V : A ⊕ G × Q), x y V 0 = 1) (S : PL.N2.St.GC Z) :
  ∃ (L : Type) (x_1 : Fintype L) (x_2 : MulAction G L) (J : Q → Type) (x_3 : (q : Q) → Fintype (J q)) (C :
    PT4.Jc.CombJ D (G × Q) Φ L A fun (v : G × Q) ↦ J v.2),
    ((∀ (v : G × Q) (f : Φ), Z f (Sum.inr v) ↔ ∃ (m : Fin (D + 1)), C.Hv v m = f) ∧
        (∀ (l : L), PT4.Jc.Edg Z (C.e0 l) (C.e1 l)) ∧
          (∀ (v w : G × Q), PT4.Jc.Edg Z v w → ∃ (l : L), s(v, w) = s(C.e0 l, C.e1 l)) ∧
            (∀ (l : L) (f : Φ), Z f (Sum.inr (C.e0 l)) ∧ Z f (Sum.inr (C.e1 l)) ↔ ∃ (i : Fin D), C.tri l i = f) ∧
              (∀ (g : G) (l : L) (i : Fin D), C.tri (g • l) i = g • C.tri l i) ∧
                ∀ (g : G) (l : L), s(C.e0 (g • l), C.e1 (g • l)) = s(PT4.Syd.sh g (C.e0 l), PT4.Syd.sh g (C.e1 l))) ∧
      ∀ (μ : MulAction.orbitRel.Quotient G L → Type) [inst : (o : MulAction.orbitRel.Quotient G L) → Fintype (μ o)]
        (K : MulAction.orbitRel.Quotient G L → Type) [∀ (o : MulAction.orbitRel.Quotient G L), Finite (K o)]
        (th : ↑(PT4.Ari.Basic E0 H0) → L → PT4.Dm.EV (D + 2))
        (w : ↑(PT4.Ari.Basic E0 H0) → (l : L) → Fin 3 ⊕ μ (PL.N2.St.orbO G l) → ℝ)
        (tr : (o : MulAction.orbitRel.Quotient G L) → K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)),
        (∀ (l : L) (a : Fin (D + 2)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ th y l a) →
          (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (l : L), th y l ⬝ᵥ x y (Sum.inr (C.e0 l)) = -1) →
            (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (l : L), th y l ⬝ᵥ x y (Sum.inr (C.e1 l)) = 1) →
              (∀ (l : L) (r : Fin 3 ⊕ μ (PL.N2.St.orbO G l)),
                  PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ w y l r) →
                (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (l : L) (r : Fin 3 ⊕ μ (PL.N2.St.orbO G l)), |w y l r| ≤ 1) →
                  (∀ (o : MulAction.orbitRel.Quotient G L) (k : K o),
                      (tr o k).1 ≠ Sum.inl 0 ∧ (tr o k).2 ≠ Sum.inl 0) →
                    ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → Fin 3 ⊕ μ o → Fin D → ℝ) (κ : ℚ) (c : ℕ) (m : ℕ),
                      ((∀ (o : MulAction.orbitRel.Quotient G L) (r : Fin 3 ⊕ μ o) (i : Fin D),
                            0 < Tb o r i ∧ ∃ (x : ℚ), Tb o r i = ↑x) ∧
                          (∀ (o : MulAction.orbitRel.Quotient G L) (k : K o) (i : Fin D),
                              Tb o (Sum.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧
                            ∃ (δ : ℝ), ∀ (o : MulAction.orbitRel.Quotient G L), PT4.Fdm.TabR δ (Tb o)) ∧
                        (0 < κ ∧ κ < 1) ∧
                          (0 < c ∧ 0 < m) ∧
                            PL.N2.St.Concl C Tb h (Pi.single 0 1)
                              (fun (y : ↑(PT4.Ari.Basic E0 H0)) (a : A) ↦ x y (Sum.inl a)) th w ↑κ
                              fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (↑c * (1 + ∑ i : st, ↑y i ^ 2) ^ m)⁻¹
```

```text
'NamelessShapes.lem_star' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ D` (named `hD`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PT4.Jc.TopFam E0 H0 x h Z` (named `TF`)
  - `∀ (y : ↑(PT4.Ari.Basic E0 H0)) (V : A ⊕ G × Q), x y V 0 = 1` (named `x1`)
  - `PL.N2.St.GC Z` (named `S`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.SameCuts.RationalCuts`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-rationalcuts), [`NamelessShapes.SameCuts.RegularCoefficients`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-regularcoefficients), [`PL.N2.hv`](VERIFY-DEFINITIONS.md#def-pl-n2-hv), [`PL.N2.FN`](VERIFY-DEFINITIONS.md#def-pl-n2-fn), [`PL.N2.IN`](VERIFY-DEFINITIONS.md#def-pl-n2-in), [`PL.N2.fm`](VERIFY-DEFINITIONS.md#def-pl-n2-fm), [`NamelessShapes.CarrierStars.ClaimsAB`](VERIFY-DEFINITIONS.md#def-namelessshapes-carrierstars-claimsab), [`PT4.Dm.EV`](VERIFY-DEFINITIONS.md#def-pt4-dm-ev), [`PT4.Jc.TopFam`](VERIFY-DEFINITIONS.md#def-pt4-jc-topfam), [`PL.N2.St.GC`](VERIFY-DEFINITIONS.md#def-pl-n2-st-gc), [`PT4.Jc.CombJ`](VERIFY-DEFINITIONS.md#def-pt4-jc-combj), [`PT4.Jc.Edg`](VERIFY-DEFINITIONS.md#def-pt4-jc-edg), [`PT4.Syd.sh`](VERIFY-DEFINITIONS.md#def-pt4-syd-sh), [`PL.N2.St.orbO`](VERIFY-DEFINITIONS.md#def-pl-n2-st-orbo), [`PT4.Fdm.TabR`](VERIFY-DEFINITIONS.md#def-pt4-fdm-tabr), [`PL.N2.St.Concl`](VERIFY-DEFINITIONS.md#def-pl-n2-st-concl).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `lemma_3_4_rational` in `SameCuts.lean` is the full printed lemma, for any `G`-carrier. Reader: SAME. Its Lean text is in the entry "Lemma 3.4 for a $G$-carrier" in the last part of this file.
- Reader: `lem_star` WEAKER: missing are the sentence that `K_y = X_y` near the vertices outside `V_0`, the sentence that the cells `U_v` are `d`-polytopes with `U_v ∩ K_y = Q_v`, and the form for a `G`-carrier. `lemma_3_4_rational` has all of them.
- Holds for all regular slopes in `[-1, 1]` and all regular forms with the values `-1` and `1` at the ends, which is more general than the print. The cuts are in the notation of the carrier.
- The depth in the Lean statement is one explicit function: `ε(y) = 1/(c(1 + |y|²)^m)` with natural numbers `c, m ≥ 1`. The conclusion is stated for this function. The library also has the statement for each regular positive function below a bound (`star` in `CutStarC.lean`).
- The integer `ω` in the form `h_v` is 40 in Lean.
- "Hosts" in (b) are hosts for each number `N`, with at least `N` vertices.

### 3.5, lemma

**Informal statement** (printed text):

> Let $l$ be an edge of $\Gamma_0$, let $y',y''\in S$, and let $A$ be a linear bijection of $E$ such that $p[y'']\circ A\approx p[y']$ for each of the forms $p=H$, $H\supset l$, and $p=E^r_l$, $1\le r\le R$.
>
> **(a)** If $l$ is free, then $y''=y'$ and $A$ is a positive multiple of the identity.
>
> **(b)** If $l$ is a mirror edge with the reflection $s$, then either $y''=y'$ and $A$ is a positive multiple of the identity, or $y''=sy'$ and $A$ is a positive multiple of $s$.

**Status:** proved.

**Lean theorem** `NamelessShapes.edge_knows` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.edge_knows {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)}
  [MulAction G ↑S] {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ S) (hn : ∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (D : PL.N2.CutData G X V0) {v w : V} (e : PL.N2.Eg X V0 v w) (y' y'' : ↑S)
  (A : PT4Fin.Eh (m + 1) ≃ₗ[ℝ] PT4Fin.Eh (m + 1))
  (hH : ∀ (Z : Set V), PL.N2.Fc X Z → v ∈ Z → w ∈ Z → PL.N2.Ap (PL.N2.HF (X y'') Z ∘ₗ ↑A) (PL.N2.HF (X y') Z))
  (hE :
    ∀ (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))), PL.N2.Ap (D.Ec ρ s(v, w) r y'' ∘ₗ ↑A) (D.Ec ρ s(v, w) r y')) :
  ((∀ (g : G), s(g • v, g • w) = s(v, w) → g = 1) →
      y'' = y' ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (z : PT4Fin.Eh (m + 1)), A z = c • z) ∧
    ∀ (s : G),
      s ≠ 1 →
        s(s • v, s • w) = s(v, w) →
          (y'' = y' ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (z : PT4Fin.Eh (m + 1)), A z = c • z) ∨
            y'' = s • y' ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (z : PT4Fin.Eh (m + 1)), A z = c • (PL.N2.ac ↑(ρ s)) z
```

```text
'NamelessShapes.edge_knows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ S` (named `nf`)
  - `∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `PL.N2.Eg X V0 v w` (named `e`)
  - `∀ (Z : Set V), PL.N2.Fc X Z → v ∈ Z → w ∈ Z → PL.N2.Ap (PL.N2.HF (X y'') Z ∘ₗ ↑A) (PL.N2.HF (X y') Z)` (named `hH`)
  - `∀ (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))), PL.N2.Ap (D.Ec ρ s(v, w) r y'' ∘ₗ ↑A) (D.Ec ρ s(v, w) r y')` (named `hE`)

**Definitions of the project:** [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PL.N2.Fc`](VERIFY-DEFINITIONS.md#def-pl-n2-fc), [`PL.N2.Ap`](VERIFY-DEFINITIONS.md#def-pl-n2-ap), [`PL.N2.HF`](VERIFY-DEFINITIONS.md#def-pl-n2-hf), [`PL.N2.Idx`](VERIFY-DEFINITIONS.md#def-pl-n2-idx), [`PL.N2.turn`](VERIFY-DEFINITIONS.md#def-pl-n2-turn), [`PL.N2.CutData.Ec`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-ec), [`PL.N2.ac`](VERIFY-DEFINITIONS.md#def-pl-n2-ac).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `edge_knows` SAME, both parts, for each edge of the graph.
- No difference in content.

### 3.6, lemma

**Informal statement** (printed text):

> Every realization $w$ of $P$ is equivalent to $P_y$ for exactly one $y\in S$.

**Status:** proved.

**Lean theorem** `NamelessShapes.every_and_homeo` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.every_and_homeo {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl' : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j) :
  ∃ (D : PL.N2.CutData G X V0),
    ∀ (N : ℕ),
      Nonempty (PL.N2.HostSys ρ D 40 N) ∧
        ∀ (H : PL.N2.HostSys ρ D 40 N),
          Nonempty (PL.N2.Glued H) ∧
            ∀ (P : PL.N2.Glued H) (y0 : ↑(PT4.Ari.Basic E0 H0)),
              (∀ (w : PT4.G.Real (P.P y0)),
                  ∃! y : ↑(PT4.Ari.Basic E0 H0), PU6.IsProjIso (P.P y) (↑w) (Equiv.refl (PL.N2.Nm H))) ∧
                ∃ (Θ : PT4.G.Cls (P.P y0) ≃ₜ ↑(PT4.Ari.Basic E0 H0)),
                  (∀ (w : PT4.G.Real (P.P y0)) (y : ↑(PT4.Ari.Basic E0 H0)),
                      PU6.IsProjIso (P.P y) (↑w) (Equiv.refl (PL.N2.Nm H)) → Θ (PT4.G.cl w) = y) ∧
                    ∀ (g : G) (c : PT4.G.Cls (P.P y0)),
                      Θ (PT4.W10.act (PT4.G.comb_symm (PL.N2.sg_comb C P hn g y0)) c) = g • Θ c
```

```text
'NamelessShapes.every_and_homeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PT4.W10.act`](VERIFY-DEFINITIONS.md#def-pt4-w10-act), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `every_and_homeo` SAME: the clause with exactly one `y`. It also gives the cuts, the hosts and the polytopes.
- Lemmas 3.6 and 3.7 are one Lean theorem.
- It has no hypothesis from [MF]: the cuts, the hosts and the glued polytopes exist by proof.

### 3.7, lemma

**Informal statement** (printed text):

> The map $\Theta\colon\mathcal M(P)\to S$ with $\Theta([w])=y$ for $w\sim P_y$ is a homeomorphism, and $\Theta(s(g)c)=g\,\Theta(c)$ for all classes $c$ and all $g\in G$.

**Status:** proved.

**Lean theorem** `NamelessShapes.every_and_homeo` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.every_and_homeo {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl' : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j) :
  ∃ (D : PL.N2.CutData G X V0),
    ∀ (N : ℕ),
      Nonempty (PL.N2.HostSys ρ D 40 N) ∧
        ∀ (H : PL.N2.HostSys ρ D 40 N),
          Nonempty (PL.N2.Glued H) ∧
            ∀ (P : PL.N2.Glued H) (y0 : ↑(PT4.Ari.Basic E0 H0)),
              (∀ (w : PT4.G.Real (P.P y0)),
                  ∃! y : ↑(PT4.Ari.Basic E0 H0), PU6.IsProjIso (P.P y) (↑w) (Equiv.refl (PL.N2.Nm H))) ∧
                ∃ (Θ : PT4.G.Cls (P.P y0) ≃ₜ ↑(PT4.Ari.Basic E0 H0)),
                  (∀ (w : PT4.G.Real (P.P y0)) (y : ↑(PT4.Ari.Basic E0 H0)),
                      PU6.IsProjIso (P.P y) (↑w) (Equiv.refl (PL.N2.Nm H)) → Θ (PT4.G.cl w) = y) ∧
                    ∀ (g : G) (c : PT4.G.Cls (P.P y0)),
                      Θ (PT4.W10.act (PT4.G.comb_symm (PL.N2.sg_comb C P hn g y0)) c) = g • Θ c
```

```text
'NamelessShapes.every_and_homeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PT4.W10.act`](VERIFY-DEFINITIONS.md#def-pt4-w10-act), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `every_and_homeo` SAME: the homeomorphism and its equivariance.
- A part of the Lean theorem of Lemma 3.6.

### 4.1, lemma

**Informal statement** (printed text):

> An automorphism of a polytope that preserves each face of one complete flag is the identity.

**Status:** proved.

**Lean theorem** `NamelessShapes.automorphism_fixing_flag` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.automorphism_fixing_flag {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v)
  {F : Fin d → Set V} (hF : PL.N2.Flag.CompleteFlag v F) {σ : Equiv.Perm V} (hσ : PU6.IsCombIso v v σ)
  (hk : ∀ (i : Fin d), ⇑σ '' F i = F i) : σ = 1
```

```text
'NamelessShapes.automorphism_fixing_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `PL.N2.Flag.CompleteFlag v F` (named `hF`)
  - `PU6.IsCombIso v v σ` (named `hσ`)
  - `∀ (i : Fin d), ⇑σ '' F i = F i` (named `hk`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PL.N2.Flag.CompleteFlag`](VERIFY-DEFINITIONS.md#def-pl-n2-flag-completeflag), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `automorphism_fixing_flag` SAME.
- No difference in content.

### 4.a, step

**Informal statement** (printed text):

> $\alpha$ maps the set of all cube vertices to itself and the set of all sides to itself.

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (NamelessShapes.Remarks.steps_for_the_polytope has the step for the printed polytope with no hypothesis on hosts; the first theorem has the hypotheses Large and Facts, which hold together by PL.N2.Ex.steps_ex)

**Lean theorem** `NamelessShapes.three_kinds` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.three_kinds {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
  (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α : Equiv.Perm W} (hα : PU6.IsCombIso P P α) :
  ⇑α '' {w : W | L.Cube w} = {w : W | L.Cube w} ∧ ⇑α '' {w : W | L.Side w} = {w : W | L.Side w}
```

```text
'NamelessShapes.three_kinds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `H.Facts b` (named `F`)
  - `PU6.IsCombIso P P α` (named `hα`)

**Lean theorem** `PL.N2.Ex.steps_ex` (file `Library/NamelessSpaces/ExactSetup.lean`):

```lean
theorem PL.N2.Ex.steps_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0)
  (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (T : PL.N2.Gl.DatX ρ X V0)
  (y0 : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (Sr : PL.N2.Ex.Src r) (b : ℕ) (N0 : ℕ),
    ∀ (N : ℕ) (hN : Sr.L + 10 ≤ N),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ T.D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            (Sr.host N hN).Facts b ∧
              ∀ (P : PL.N2.Glued H),
                ∃ (L : PL.N2.Ex.Large (Sr.host N hN) G (PL.N2.Nm H) (P.P y0) b), ∀ (g : G), L.act g = PL.N2.sg C H g
```

```text
'PL.N2.Ex.steps_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Ex.Large.Cube`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-cube), [`PL.N2.Ex.Large.Side`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-side), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PL.N2.Ex.Src`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src), [`PL.N2.Ex.Cols`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-cols), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Ex.Src.host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src-host), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `three_kinds` SAME, for each polytope with the hypotheses `Large` and `Facts`. `steps_ex` alone WEAKER: it says only that these two hypotheses hold for the glued polytope with large hosts, and none of the five steps. `steps_for_the_polytope` has the steps for this polytope.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

### 4.b, step

**Informal statement** (printed text):

> There is a $g\in G$ such that $s(g)^{-1}\alpha$ maps the sides $a_t$ of the host at $v_0$ to themselves, in their cyclic order up to a rotation or a reflection, and in the same way the sides $b_c$ of this host, and the cube vertices of this host to themselves.

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (NamelessShapes.Remarks.steps_for_the_polytope has the step for the printed polytope with no hypothesis on hosts; the first theorem has the hypotheses Large and Facts, which hold together by PL.N2.Ex.steps_ex)

**Lean theorem** `NamelessShapes.full_facets_and_cycles` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.full_facets_and_cycles {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ}
  {b : ℕ} (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α : Equiv.Perm W} (hα : PU6.IsCombIso P P α) :
  ∃ (g : G), L.Keeps ((L.act g)⁻¹ * α)
```

```text
'NamelessShapes.full_facets_and_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `H.Facts b` (named `F`)
  - `PU6.IsCombIso P P α` (named `hα`)

**Lean theorem** `PL.N2.Ex.steps_ex` (file `Library/NamelessSpaces/ExactSetup.lean`):

```lean
theorem PL.N2.Ex.steps_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0)
  (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (T : PL.N2.Gl.DatX ρ X V0)
  (y0 : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (Sr : PL.N2.Ex.Src r) (b : ℕ) (N0 : ℕ),
    ∀ (N : ℕ) (hN : Sr.L + 10 ≤ N),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ T.D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            (Sr.host N hN).Facts b ∧
              ∀ (P : PL.N2.Glued H),
                ∃ (L : PL.N2.Ex.Large (Sr.host N hN) G (PL.N2.Nm H) (P.P y0) b), ∀ (g : G), L.act g = PL.N2.sg C H g
```

```text
'PL.N2.Ex.steps_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Ex.Large.Keeps`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-keeps), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PL.N2.Ex.Src`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src), [`PL.N2.Ex.Cols`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-cols), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Ex.Src.host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src-host), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Second proof** `PL.N2.Ex.Large.full_facets_and_cycles_short` (file `NamelessShapes/ShortProofs/CubeCycles.lean`):

```lean
theorem PL.N2.Ex.Large.full_facets_and_cycles_short {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r}
  {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α : Equiv.Perm W}
  (hα : PU6.IsCombIso P P α) : ∃ (g : G), L.Keeps ((L.act g)⁻¹ * α)
```

```text
'PL.N2.Ex.Large.full_facets_and_cycles_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `full_facets_and_cycles` and `full_facets_and_cycles_short` SAME, for each polytope with the hypotheses `Large` and `Facts`. `Keeps` is the conclusion: the sides `a_t` and the sides `b_c` go to themselves up to a rotation or a reflection of the order, and the cube vertices of the host go to themselves.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).
- Second proof: `PL.N2.Ex.Large.full_facets_and_cycles_short` in `ShortProofs/CubeCycles.lean`, with the same statement. It follows the printed proof. The test with five third sides is used from the start; the file proves that it is equivalent to the count of the common full facets.

### 4.c, step

**Informal statement** (printed text):

> $\alpha'$ fixes each side.

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (NamelessShapes.Remarks.steps_for_the_polytope has the step for the printed polytope with no hypothesis on hosts; the first theorem has the hypotheses Large and Facts, which hold together by PL.N2.Ex.steps_ex)

**Lean theorem** `NamelessShapes.sides_fixed` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.sides_fixed {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
  (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α' : Equiv.Perm W} (hα : PU6.IsCombIso P P α')
  (K : L.Keeps α') :
  (∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a i)) ∧
    ∀ (j : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b j)) = L.lg (1, PL.N2.Ex.Host.U.b j)
```

```text
'NamelessShapes.sides_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `H.Facts b` (named `F`)
  - `PU6.IsCombIso P P α'` (named `hα`)
  - `L.Keeps α'` (named `K`)

**Lean theorem** `PL.N2.Ex.steps_ex` (file `Library/NamelessSpaces/ExactSetup.lean`):

```lean
theorem PL.N2.Ex.steps_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0)
  (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (T : PL.N2.Gl.DatX ρ X V0)
  (y0 : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (Sr : PL.N2.Ex.Src r) (b : ℕ) (N0 : ℕ),
    ∀ (N : ℕ) (hN : Sr.L + 10 ≤ N),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ T.D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            (Sr.host N hN).Facts b ∧
              ∀ (P : PL.N2.Glued H),
                ∃ (L : PL.N2.Ex.Large (Sr.host N hN) G (PL.N2.Nm H) (P.P y0) b), ∀ (g : G), L.act g = PL.N2.sg C H g
```

```text
'PL.N2.Ex.steps_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Ex.Large.Keeps`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-keeps), [`PL.N2.Ex.Host.nA`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.U`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-u), [`PL.N2.Ex.Host.nB`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-nb), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PL.N2.Ex.Src`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src), [`PL.N2.Ex.Cols`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-cols), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Ex.Src.host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src-host), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `sides_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

### 4.d, step

**Informal statement** (printed text):

> $\alpha'$ fixes each cube vertex.

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (NamelessShapes.Remarks.steps_for_the_polytope has the step for the printed polytope with no hypothesis on hosts; the first theorem has the hypotheses Large and Facts, which hold together by PL.N2.Ex.steps_ex)

**Lean theorem** `NamelessShapes.cube_fixed` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.cube_fixed {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
  (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α' : Equiv.Perm W} (hα : PU6.IsCombIso P P α')
  (K : L.Keeps α') (i : Fin r) (t : Bool) : α' (L.lg (1, PL.N2.Ex.Host.U.c i t)) = L.lg (1, PL.N2.Ex.Host.U.c i t)
```

```text
'NamelessShapes.cube_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `H.Facts b` (named `F`)
  - `PU6.IsCombIso P P α'` (named `hα`)
  - `L.Keeps α'` (named `K`)

**Lean theorem** `PL.N2.Ex.steps_ex` (file `Library/NamelessSpaces/ExactSetup.lean`):

```lean
theorem PL.N2.Ex.steps_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0)
  (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (T : PL.N2.Gl.DatX ρ X V0)
  (y0 : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (Sr : PL.N2.Ex.Src r) (b : ℕ) (N0 : ℕ),
    ∀ (N : ℕ) (hN : Sr.L + 10 ≤ N),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ T.D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            (Sr.host N hN).Facts b ∧
              ∀ (P : PL.N2.Glued H),
                ∃ (L : PL.N2.Ex.Large (Sr.host N hN) G (PL.N2.Nm H) (P.P y0) b), ∀ (g : G), L.act g = PL.N2.sg C H g
```

```text
'PL.N2.Ex.steps_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Ex.Large.Keeps`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-keeps), [`PL.N2.Ex.Host.U`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-u), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PL.N2.Ex.Src`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src), [`PL.N2.Ex.Cols`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-cols), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Ex.Src.host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src-host), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `cube_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

### 4.e, step

**Informal statement** (printed text):

> $\alpha'$ is the identity.

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (NamelessShapes.Remarks.steps_for_the_polytope has the step for the printed polytope with no hypothesis on hosts; the first theorem has the hypotheses Large and Facts, which hold together by PL.N2.Ex.steps_ex)

**Lean theorem** `NamelessShapes.flag_fixed` (file `NamelessShapes/Statements.lean`):

```lean
theorem NamelessShapes.flag_fixed {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
  (L : PL.N2.Ex.Large H G W P b) [Finite W] (F : H.Facts b) {α' : Equiv.Perm W} (hα : PU6.IsCombIso P P α')
  (K : L.Keeps α') : α' = 1
```

```text
'NamelessShapes.flag_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `H.Facts b` (named `F`)
  - `PU6.IsCombIso P P α'` (named `hα`)
  - `L.Keeps α'` (named `K`)

**Lean theorem** `PL.N2.Ex.steps_ex` (file `Library/NamelessSpaces/ExactSetup.lean`):

```lean
theorem PL.N2.Ex.steps_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0)
  (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (T : PL.N2.Gl.DatX ρ X V0)
  (y0 : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (Sr : PL.N2.Ex.Src r) (b : ℕ) (N0 : ℕ),
    ∀ (N : ℕ) (hN : Sr.L + 10 ≤ N),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ T.D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            (Sr.host N hN).Facts b ∧
              ∀ (P : PL.N2.Glued H),
                ∃ (L : PL.N2.Ex.Large (Sr.host N hN) G (PL.N2.Nm H) (P.P y0) b), ∀ (g : G), L.act g = PL.N2.sg C H g
```

```text
'PL.N2.Ex.steps_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Ex.Large.Keeps`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large-keeps), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PL.N2.Ex.Src`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src), [`PL.N2.Ex.Cols`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-cols), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Ex.Src.host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-src-host), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `flag_fixed` SAME, for each polytope with the hypotheses `Large` and `Facts`.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

### 4.2, corollary

**Informal statement** (printed text):

> Let $P$, $s$ and $\Theta$ be as in Theorem D. There is a homeomorphism $\Psi\colon\mathcal A(P)\to S\times\mathbb R^d$ whose first component is the map to $\mathcal M(P)\cong S$, and a renaming by $s(g)$ becomes the map $(y,u)\mapsto(gy,gu)$. In particular the space of realizations modulo all affine maps is homeomorphic to $(S\times\mathbb R^d)/G$, and it has $S/G$ as a strong deformation retract.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.affine_classes` (file `NamelessShapes/AffineClasses.lean`):

```lean
theorem NamelessShapes.Reflections.affine_classes {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d)
  {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v)
  (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (D : NamelessShapes.Reflections.NamesDetermine v) :
  ∃ (Ψ : NamelessShapes.Reflections.AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d)),
    (∀ (w : NamelessShapes.Challenge.Realization v),
        (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).1 = Θ (NamelessShapes.Challenge.cls w)) ∧
      ∀ (h : G) (w w' : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed (↑(s h)) w w' →
          Ψ (Quot.mk NamelessShapes.Reflections.AffEq w') =
            (h • (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).1,
              (ρ h) (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).2)
```

```text
'NamelessShapes.Reflections.affine_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Reflections.NamesDetermine v` (named `D`)

**Lean theorem** `NamelessShapes.Reflections.affine_classes_printed` (file `NamelessShapes/AffineClassesAll.lean`):

```lean
theorem NamelessShapes.Reflections.affine_classes_printed {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d)
  {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v)
  (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (D : NamelessShapes.Reflections.NamesDetermine v) :
  ∃ (Ψ : NamelessShapes.Reflections.AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d)) (Ψ₀ :
    NamelessShapes.Reflections.AffineSpace₀ v ≃ₜ NamelessShapes.Reflections.PairOrbits ρ S),
    (∀ (w : NamelessShapes.Challenge.Realization v),
        (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).1 = Θ (NamelessShapes.Challenge.cls w)) ∧
      (∀ (h : G) (w w' : NamelessShapes.Challenge.Realization v),
          NamelessShapes.Challenge.IsRenamed (↑(s h)) w w' →
            Ψ (Quot.mk NamelessShapes.Reflections.AffEq w') =
              (h • (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).1,
                (ρ h) (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w)).2)) ∧
        (∀ (w : NamelessShapes.Challenge.Realization v),
            Ψ₀
                (Quot.mk
                  (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                    ∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (t : Fin d → ℝ),
                      Function.Bijective ⇑L ∧ ∀ (a : V), ↑w' (σ a) = L (↑w a) + t)
                  w) =
              Quot.mk (fun (p q : S × EuclideanSpace ℝ (Fin d)) ↦ ∃ (h : G), q = (h • p.1, (ρ h) p.2))
                (Ψ (Quot.mk NamelessShapes.Reflections.AffEq w))) ∧
          ∃ (i : C(NamelessShapes.Challenge.OrbitSpace G S, NamelessShapes.Reflections.AffineSpace₀ v)) (r :
            C(NamelessShapes.Reflections.AffineSpace₀ v, NamelessShapes.Challenge.OrbitSpace G S)),
            (∀ (w : NamelessShapes.Challenge.Realization v),
                r
                    (Quot.mk
                      (fun (w w' : NamelessShapes.Challenge.Realization v) ↦
                        ∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (t : Fin d → ℝ),
                          Function.Bijective ⇑L ∧ ∀ (a : V), ↑w' (σ a) = L (↑w a) + t)
                      w) =
                  Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') (Θ (NamelessShapes.Challenge.cls w))) ∧
              (∀ (o : NamelessShapes.Challenge.OrbitSpace G S), r (i o) = o) ∧
                Nonempty
                  ((ContinuousMap.id (NamelessShapes.Reflections.AffineSpace₀ v)).HomotopyRel (i.comp r)
                    (Set.range ⇑i))
```

```text
'NamelessShapes.Reflections.affine_classes_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Reflections.NamesDetermine v` (named `D`)

**Lean theorem** `NamelessShapes.Reflections.pairOrbits_retract` (file `NamelessShapes/AffineClassesAll.lean`):

```lean
theorem NamelessShapes.Reflections.pairOrbits_retract {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d)
  (S : Type) [TopologicalSpace S] [MulAction G S] :
  ∃ (i : C(NamelessShapes.Challenge.OrbitSpace G S, NamelessShapes.Reflections.PairOrbits ρ S)) (r :
    C(NamelessShapes.Reflections.PairOrbits ρ S, NamelessShapes.Challenge.OrbitSpace G S)),
    (∀ (y : S),
        i (Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') y) =
          Quot.mk (fun (p q : S × EuclideanSpace ℝ (Fin d)) ↦ ∃ (h : G), q = (h • p.1, (ρ h) p.2)) (y, 0)) ∧
      (∀ (p : S × EuclideanSpace ℝ (Fin d)),
          r (Quot.mk (fun (p q : S × EuclideanSpace ℝ (Fin d)) ↦ ∃ (h : G), q = (h • p.1, (ρ h) p.2)) p) =
            Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') p.1) ∧
        (∀ (o : NamelessShapes.Challenge.OrbitSpace G S), r (i o) = o) ∧
          Nonempty
            ((ContinuousMap.id (NamelessShapes.Reflections.PairOrbits ρ S)).HomotopyRel (i.comp r) (Set.range ⇑i))
```

```text
'NamelessShapes.Reflections.pairOrbits_retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Reflections.NamesDetermine`](VERIFY.md#def-namelessshapes-reflections-namesdetermine), [`NamelessShapes.Reflections.AffineSpace`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-affinespace), [`NamelessShapes.Reflections.AffEq`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-affeq), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Reflections.AffineSpace₀`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-affinespace-sub0), [`NamelessShapes.Reflections.PairOrbits`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-pairorbits), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `pairOrbits_retract` SAME as the end of the last sentence: `(S × ℝ^d)/G` has `S/G` as a strong deformation retract. `affine_classes` WEAKER: missing is the last sentence, which `affine_classes_printed` has.
- Reader: `affine_classes_printed` SAME, with the last sentence. `affine_classes` has the statement without the last sentence, and `pairOrbits_retract` is a step for that sentence.
- The hypotheses are the properties (i), (ii) and (iv) of Theorem D. `NamesDetermine` (in `ProjectiveStabilizer.lean`) is (iv), written with linear maps of `ℝ × ℝ^d`.

### 4.3, theorem

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge4$, let $K=\mathbb Q(\kappa_1)$ be a real number field, and let $G$ be a finite subgroup of $GL_d(K)$. Let $G$ act on a non-empty basic set $S$ by regular maps, such that no reflection in $G$ fixes a point of $S$. Let $J$, $\Phi_j$ and $F_j(y)$ be as in Theorem D, where the coordinates of the $F_j(y)$ are regular functions on $S$. For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$, realizations $W(y)$ in the classes $\Theta^{-1}(y)$, $y\in S$, and pairwise disjoint lists $e_j$, $j\in J$, of vertices of $P$ with the properties (i) to (iv) of Theorem D, where in (ii) the linear map $g$ takes the place of the isometry, and with the following properties.
>
> **(a)** The coordinates of $\Theta([w])$ and the constant $\kappa_1$ are regular in the coordinates of the realization $w$ of $P$. The coordinates of $W(y)$ are regular functions of the point $(y,\kappa_1)$ of the basic set $S\times\{\kappa_1\}$.
>
> **(b)** For each subfield $L$ of $\mathbb R$ and each $y\in S$ the class $\Theta^{-1}(y)$ is over $L$ if and only if $K(y)\subseteq L$. The same is true for its image in $\mathcal M_0(P)$, and $K(gy)=K(y)$ for all $g\in G$.
>
> **(c)** If the constant function $\kappa_1$ is regular on $S$, for example if $K=\mathbb Q$, then $\Theta$ is regular in both directions.

**Status:** proved.

**Lean theorem** `NamelessShapes.Solution.theorem_4_3_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.theorem_4_3_print : NamelessShapes.Challenge.Theorem_4_3_printed
```

```text
'NamelessShapes.Solution.theorem_4_3_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)
  - `IsAlgebraic ℚ κ`
  - `Function.Injective ⇑A`
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯`
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S`
  - `S.Nonempty`
  - `∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k`
  - `∀ (g : G), NamelessShapes.Challenge.IsLinearReflection (A g) → ∀ (y : ↑S), g • y ≠ y`
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1`
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j < d`
  - `∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)`
  - `∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a`
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)`
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)`

**Lean theorem** `NamelessShapes.Fields.theorem_F` (file `NamelessShapes/Fields/TheoremF.lean`):

```lean
theorem NamelessShapes.Fields.theorem_F {d : ℕ} (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
  (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) (hA : Function.Injective ⇑A)
  (hK : ∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hG : ∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k)
  (hr : ∀ (g : G), NamelessShapes.Fields.FixesHyperplane (A g) → ∀ (y : ↑S), g • y ≠ y) (J : Type) [Finite J]
  [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ)
  (φ : (j : J) → I j → Fin (r j) → ℝ) (hrd : ∀ (j : J), r j < d)
  (hφ : ∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j))
  (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j))
  (hF : ∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a)
  (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
  (eF :
    ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a))
  (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v) (e :
    (j : J) → I j → V),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        ((∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
              NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ∧
            (∀ (y : ↑S), Θ (NamelessShapes.Challenge.cls (W y)) = y) ∧
              ∀ (g : G) (y : ↑S) (a : V), (A g) (↑(W y) a) = ↑(W (g • y)) (↑(s g) a)) ∧
          ((∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
              (∀ (h : G) (j : J) (i : I (h • j)), e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                (∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                    NamelessShapes.Challenge.IsMarkedFace (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w) (e j)) ∧
                  NamelessShapes.Reflections.NamesDetermine v) ∧
            ((∀ (k : ν),
                  NamelessShapes.Fields.IsRegularOfRealization v fun (w : NamelessShapes.Challenge.Realization v) ↦
                    ↑(Θ (NamelessShapes.Challenge.cls w)) k) ∧
                (NamelessShapes.Fields.IsRegularOfRealization v fun (x : NamelessShapes.Challenge.Realization v) ↦
                    κ) ∧
                  ∀ (a : V) (k : Fin d),
                    ∃ (p : MvPolynomial (ν ⊕ Unit) ℚ) (q : MvPolynomial (ν ⊕ Unit) ℚ),
                      ∀ (y : ↑S),
                        (MvPolynomial.aeval (Sum.elim ↑y fun (x : Unit) ↦ κ)) q ≠ 0 ∧
                          ↑(W y) a k =
                            (MvPolynomial.aeval (Sum.elim ↑y fun (x : Unit) ↦ κ)) p /
                              (MvPolynomial.aeval (Sum.elim ↑y fun (x : Unit) ↦ κ)) q) ∧
              (∀ (L : Subfield ℝ),
                  (∀ (w₀ : NamelessShapes.Challenge.Realization v),
                      (∃ (w : NamelessShapes.Challenge.Realization v),
                          NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls w₀ ∧
                            ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔
                        κ ∈ L ∧ ∀ (k : ν), ↑(Θ (NamelessShapes.Challenge.cls w₀)) k ∈ L) ∧
                    (∀ (w₀ : NamelessShapes.Challenge.Realization v),
                        (∃ (w : NamelessShapes.Challenge.Realization v),
                            NamelessShapes.Challenge.cls₀ w = NamelessShapes.Challenge.cls₀ w₀ ∧
                              ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔
                          κ ∈ L ∧ ∀ (k : ν), ↑(Θ (NamelessShapes.Challenge.cls w₀)) k ∈ L) ∧
                      ∀ (g : G) (y : ↑S), (∀ (k : ν), ↑(g • y) k ∈ L) ↔ ∀ (k : ν), ↑y k ∈ L) ∧
                ((NamelessShapes.Challenge.IsRegular fun (x : ↑S) ↦ κ) →
                  NamelessShapes.RegularMaps.IsRegularBothWays Θ)
```

```text
'NamelessShapes.Fields.theorem_F' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `IsAlgebraic ℚ κ` (named `hκ`)
  - `Function.Injective ⇑A` (named `hA`)
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯` (named `hK`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k` (named `hG`)
  - `∀ (g : G), NamelessShapes.Fields.FixesHyperplane (A g) → ∀ (y : ↑S), g • y ≠ y` (named `hr`)
  - `Finite J` (instance)
  - `∀ (h : G) (j : J), h • j = j → h = 1` (named `free`)
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j < d` (named `hrd`)
  - `∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)` (named `hφ`)
  - `∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eF`)

**Lean theorem** `NamelessShapes.Fields.fields_with_group` (file `NamelessShapes/Fields/FieldsWithGroup.lean`):

```lean
theorem NamelessShapes.Fields.fields_with_group (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
  (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) (hA : Function.Injective ⇑A)
  (hK : ∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hG : ∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k)
  (hκS : NamelessShapes.Challenge.IsRegular fun (x : ↑S) ↦ κ)
  (hr : ∀ (g : G), NamelessShapes.Fields.FixesHyperplane (A g) → ∀ (y : ↑S), g • y ≠ y) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        NamelessShapes.RegularMaps.IsRegularBothWays Θ ∧
          (∀ (y : ↑S), Θ (NamelessShapes.Challenge.cls (W y)) = y) ∧
            (∀ (a : V) (k : Fin d), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(W y) a k) ∧
              (∀ (g : G) (y : ↑S) (a : V), (A g) (↑(W y) a) = ↑(W (g • y)) (↑(s g) a)) ∧
                ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
                  NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                    Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)
```

```text
'NamelessShapes.Fields.fields_with_group' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑A` (named `hA`)
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯` (named `hK`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k` (named `hG`)
  - `NamelessShapes.Challenge.IsRegular fun (x : ↑S) ↦ κ` (named `hκS`)
  - `∀ (g : G), NamelessShapes.Fields.FixesHyperplane (A g) → ∀ (y : ↑S), g • y ≠ y` (named `hr`)

**Definitions of the project:** [`NamelessShapes.Challenge.Theorem_4_3_printed`](VERIFY-DEFINITIONS.md#def-namelessshapes-challenge-theorem-4-3-printed), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Fields.FixesHyperplane`](VERIFY-DEFINITIONS.md#def-namelessshapes-fields-fixeshyperplane), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Reflections.NamesDetermine`](VERIFY.md#def-namelessshapes-reflections-namesdetermine), [`NamelessShapes.Fields.IsRegularOfRealization`](VERIFY-DEFINITIONS.md#def-namelessshapes-fields-isregularofrealization), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.RegularMaps.IsRegularBothWays`](VERIFY-DEFINITIONS.md#def-namelessshapes-regularmaps-isregularbothways).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `theorem_F` SAME. Its clause (iv) says more: it is for each linear map that has all vectors `(1, w_a)` as eigenvectors, with any eigenvalues (`NamesDetermine`), and not only for projective maps.
- Reader: `fields_with_group` STRONGER than the case of (c) with `J` empty: the hypothesis that `κ` is algebraic is not there, and the realizations with regular coordinates are the ones that the group moves.
- `theorem_4_3_print` is the printed form, with Mathlib, the definitions of `Challenge.lean` and four more definitions in `PrintedStatements.lean`. It was written after the reading and has no reading of its own. It has the text of `theorem_F` with two changes: the hypothesis $\Phi_{hj}=\Phi_j$ of Theorem D is there, and clause (iv) is `VertexFixingIsIdentity`, as in `Theorem_D_printed`. Lean derives it from `theorem_F`.
- The number `κ` is $\kappa_1$, a real algebraic number, and $K$ is `IntermediateField.adjoin ℚ {κ}`. The finite subgroup of $GL_d(K)$ is a finite group with an injective homomorphism `A` into the linear bijections of $\mathbb R^d$ whose matrices have entries in $K$. `IsLinearReflection` and `FixesHyperplane` are the word "reflection" of Section 4.3; no inner product is used.
- In (a), "regular in the coordinates of the realization" is `IsRegularInRealization`: one quotient of two polynomials with rational coefficients, whose denominator has no zero. The coordinates of `W(y)` are regular functions of the point $(y,\kappa_1)$, not of $y$ alone.
- In (b), $K(y)\subseteq L$ is: `κ` and all coordinates of $y$ are in `L`. The class is that of a realization `w₀`, and $y=\Theta([w_0])$. $K(gy)=K(y)$ is: for each `L`, the coordinates of $gy$ are in `L` if and only if those of $y$ are.
- The remark after the theorem that the group must act by regular maps in (c) has no Lean statement.
- The Lean proof finds the invariant polytope in another way than the print (`Fields/InvariantPolytope.lean`): its vertices are the images of the first unit vector under explicit reflections. The statements do not depend on this.

### 4.4, corollary

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge4$, let $K$ be a real number field, and let $G$ be a finite subgroup of $GL_d(K)$ that contains no reflection. For each $N$ there are a projectively unique $d$-polytope $P$ with more than $N$ vertices and with the least field of realization $K$, and an isomorphism $s\colon G\to\operatorname{Aut}(P)$. Some realization $w$ of $P$ has all its coordinates in $K$, and each $g\in G$ takes the vertex $w_a$ to the vertex $w_{s(g)a}$, for all names $a$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Solution.corollary_4_4_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.corollary_4_4_print : NamelessShapes.Challenge.Corollary_4_4_printed
```

```text
'NamelessShapes.Solution.corollary_4_4_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d`
  - `Finite G` (instance)
  - `FiniteDimensional ℚ ↥K` (instance)
  - `Function.Injective ⇑A`
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ K`
  - `∀ (g : G), ¬NamelessShapes.Challenge.IsLinearReflection (A g)`

**Lean theorem** `NamelessShapes.Fields.corollary_F1` (file `NamelessShapes/Fields/OnePoint.lean`):

```lean
theorem NamelessShapes.Fields.corollary_F1 (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (K : Subfield ℝ)
  [FiniteDimensional ℚ ↥K] (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) (hA : Function.Injective ⇑A)
  (hK : ∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ K)
  (hr : ∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
          (∀ (L : Subfield ℝ),
              (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ K ≤ L) ∧
            ∃ (w : NamelessShapes.Challenge.Realization v),
              (∀ (a : V) (k : Fin d), ↑w a k ∈ K) ∧ ∀ (g : G) (a : V), (A g) (↑w a) = ↑w (↑(s g) a)
```

```text
'NamelessShapes.Fields.corollary_F1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `FiniteDimensional ℚ ↥K` (instance)
  - `Function.Injective ⇑A` (named `hA`)
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ K` (named `hK`)
  - `∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)` (named `hr`)

**Lean theorem** `NamelessShapes.Fields.one_point` (file `NamelessShapes/Fields/OnePoint.lean`):

```lean
theorem NamelessShapes.Fields.one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ) (hκ : IsAlgebraic ℚ κ)
  (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) (hA : Function.Injective ⇑A)
  (hK : ∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯)
  (hr : ∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
          (∀ (L : Subfield ℝ),
              (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ κ ∈ L) ∧
            ∃ (w : NamelessShapes.Challenge.Realization v),
              (∀ (L : Subfield ℝ), κ ∈ L → ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ∧
                ∀ (g : G) (a : V), (A g) (↑w a) = ↑w (↑(s g) a)
```

```text
'NamelessShapes.Fields.one_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `IsAlgebraic ℚ κ` (named `hκ`)
  - `Function.Injective ⇑A` (named `hA`)
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯` (named `hK`)
  - `∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)` (named `hr`)

**Lean theorem** `NamelessShapes.Fields.fields_one_point` (file `NamelessShapes/Fields/OnePoint.lean`):

```lean
theorem NamelessShapes.Fields.fields_one_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (κ : ℝ)
  (hκ : IsAlgebraic ℚ κ) (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) (hA : Function.Injective ⇑A)
  (hK : ∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯)
  (hr : ∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
          Nonempty (G ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧
            ∀ (L : Subfield ℝ),
              (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ κ ∈ L
```

```text
'NamelessShapes.Fields.fields_one_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `IsAlgebraic ℚ κ` (named `hκ`)
  - `Function.Injective ⇑A` (named `hA`)
  - `∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯` (named `hK`)
  - `∀ (g : G), ¬NamelessShapes.Fields.FixesHyperplane (A g)` (named `hr`)

**Definitions of the project:** [`NamelessShapes.Challenge.Corollary_4_4_printed`](VERIFY-DEFINITIONS.md#def-namelessshapes-challenge-corollary-4-4-printed), [`NamelessShapes.Fields.FixesHyperplane`](VERIFY-DEFINITIONS.md#def-namelessshapes-fields-fixeshyperplane), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `corollary_F1` SAME. `one_point` SAME, for $K=\mathbb Q(\kappa_1)$. `fields_one_point` is a part of `one_point`, without the realization that the group keeps.
- `corollary_4_4_print` is `corollary_F1` in the words of `PrintedStatements.lean`; Lean accepts one for the other after the definitions are unfolded. It was written after the reading and has no reading of its own.
- A real number field is a subfield `K` of `ℝ` of finite degree over `ℚ`. "Projectively unique" is `Subsingleton (ShapeSpace v)`: the space of the classes with names has at most one point, and it is not empty, because `v` is a realization. "The least field of realization $K$" is `HasLeastField v K`.

### 4.5, corollary

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $G$ be a finite group, let $K$ be a real number field, and let $d\ge\max(4,|G|-1)$. For each $N$ there is a projectively unique $d$-polytope with more than $N$ vertices, with an automorphism group isomorphic to $G$ and with the least field of realization $K$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Solution.corollary_4_5_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.corollary_4_5_print : NamelessShapes.Challenge.Corollary_4_5_printed
```

```text
'NamelessShapes.Solution.corollary_4_5_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `FiniteDimensional ℚ ↥K` (instance)
  - `max 4 (Nat.card G - 1) ≤ d`

**Lean theorem** `NamelessShapes.Fields.corollary_F2` (file `NamelessShapes/Fields/EveryGroup.lean`):

```lean
theorem NamelessShapes.Fields.corollary_F2 (G : Type) [Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ ↥K] (d : ℕ)
  (hd : 4 ≤ d) (hG : Nat.card G ≤ d + 1) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
          Nonempty (G ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧
            ∀ (L : Subfield ℝ),
              (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ K ≤ L
```

```text
'NamelessShapes.Fields.corollary_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `FiniteDimensional ℚ ↥K` (instance)
  - `4 ≤ d` (named `hd`)
  - `Nat.card G ≤ d + 1` (named `hG`)

**Definitions of the project:** [`NamelessShapes.Challenge.Corollary_4_5_printed`](VERIFY-DEFINITIONS.md#def-namelessshapes-challenge-corollary-4-5-printed), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `corollary_F2` SAME. Its hypotheses `4 ≤ d` and `Nat.card G ≤ d + 1` are $d\ge\max(4,|G|-1)$.
- `corollary_4_5_print` has this inequality as printed. It was written after the reading and has no reading of its own. `HasLeastField` is in the entry for Corollary 4.4.
- The example of order five after the corollary has no Lean statement of its own. It is the case $|G|=5$, $d=4$, $K=\mathbb Q$ of the corollary.
- The Lean proof uses the functions on the group modulo the constants in place of the vectors with the sum of coordinates $0$ (`Fields/RationalMatrices.lean`).

### 4.6, corollary

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $r\ge3$, and let $K$ be a real number field. The least dimension of a projectively unique polytope with the least field of realization $K$ whose automorphism group contains $(\mathbb Z/2)^r$ is $r+1$. In dimension $r+1$ there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to $(\mathbb Z/2)^r$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Solution.corollary_4_6_print` (file `NamelessShapes/PrintedSolution.lean`):

```lean
theorem NamelessShapes.Solution.corollary_4_6_print : NamelessShapes.Challenge.Corollary_4_6_printed
```

```text
'NamelessShapes.Solution.corollary_4_6_print' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ r`
  - `FiniteDimensional ℚ ↥K` (instance)

**Lean theorem** `NamelessShapes.Fields.corollary_F3` (file `NamelessShapes/Fields/EveryGroup.lean`):

```lean
theorem NamelessShapes.Fields.corollary_F3 (r : ℕ) (hr : 3 ≤ r) (K : Subfield ℝ) [FiniteDimensional ℚ ↥K] :
  IsLeast
      {d : ℕ |
        ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
          NamelessShapes.Challenge.IsPolytope v ∧
            Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
              (∃ (φ : (Fin r → ℤˣ) →* ↥(NamelessShapes.Challenge.Aut v)), Function.Injective ⇑φ) ∧
                ∀ (L : Subfield ℝ),
                  (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ K ≤ L}
      (r + 1) ∧
    ∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin (r + 1) → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
              Nonempty ((Fin r → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧
                ∀ (L : Subfield ℝ),
                  (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin (r + 1)), ↑w a k ∈ L) ↔ K ≤ L
```

```text
'NamelessShapes.Fields.corollary_F3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ r` (named `hr`)
  - `FiniteDimensional ℚ ↥K` (instance)

**Definitions of the project:** [`NamelessShapes.Challenge.Corollary_4_6_printed`](VERIFY-DEFINITIONS.md#def-namelessshapes-challenge-corollary-4-6-printed), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `corollary_F3` STRONGER than the first sentence of the corollary: it has a second part, on the polytopes of dimension `r + 1` with more than `N` vertices. This second part is the second sentence of the print, so the theorem says the same as the two sentences together.
- `corollary_4_6_print` is `corollary_F3` in the words of `PrintedStatements.lean`; Lean accepts one for the other after the definitions are unfolded. It was written after the reading and has no reading of its own. `HasLeastField` is in the entry for Corollary 4.4.
- $(\mathbb Z/2)^r$ is the group `Fin r → ℤˣ` of the lists of `r` signs. "Contains" is an injective homomorphism. "The least dimension is" is `IsLeast`. The lower bound is Corollary 8.8 (`least_dimension`), which needs no condition on the field.

### 5.1, corollary

**Informal statement** (printed text):

> Let $d\ge4$, let $G\subset O(d)$ be a finite group that acts on a non-empty basic set $S$ by basic maps, and suppose (1.1). For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, with $s$, $\Theta$ and $W$ as in Theorem D(i) and (ii), and a vertex $a$ of $P$ with the following property for each subgroup $H\subseteq G$. The automorphisms of $P$ that preserve the set $U_H=\{s(h)a:h\in H\}$ are the elements of $s(H)$, and $\Theta$ induces a homeomorphism of the space of classes modulo these automorphisms onto $S/H$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.distinguished_vertices` (file `NamelessShapes/DistinguishedVertices.lean`):

```lean
theorem NamelessShapes.Reflections.distinguished_vertices (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G]
  (ρ : G →* NamelessShapes.Challenge.O d) (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hb : NamelessShapes.Challenge.ActsByBasicMaps G S)
  (h11 : ∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v) (a : V),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        NamelessShapes.Challenge.IsEquivariant ρ v s Θ W ∧
          ∀ (H : Subgroup G),
            (∀ (g : G), ⇑↑(s g) '' (fun (h : G) ↦ ↑(s h) a) '' ↑H = (fun (h : G) ↦ ↑(s h) a) '' ↑H ↔ g ∈ H) ∧
              ∃ (Ψ :
                (Quot fun (c c' : NamelessShapes.Challenge.ShapeSpace v) ↦
                    ∃ (σ : ↥(NamelessShapes.Challenge.Aut v)),
                      ⇑↑σ '' (fun (h : G) ↦ ↑(s h) a) '' ↑H = (fun (h : G) ↦ ↑(s h) a) '' ↑H ∧
                        ∃ (w : NamelessShapes.Challenge.Realization v) (w' : NamelessShapes.Challenge.Realization v),
                          NamelessShapes.Challenge.IsRenamed (↑σ) w w' ∧
                            c = NamelessShapes.Challenge.cls w ∧ c' = NamelessShapes.Challenge.cls w') ≃ₜ
                  NamelessShapes.Challenge.OrbitSpace ↥H ↑S),
                ∀ (c : NamelessShapes.Challenge.ShapeSpace v),
                  Ψ
                      (Quot.mk
                        (fun (c c' : NamelessShapes.Challenge.ShapeSpace v) ↦
                          ∃ (σ : ↥(NamelessShapes.Challenge.Aut v)),
                            ⇑↑σ '' (fun (h : G) ↦ ↑(s h) a) '' ↑H = (fun (h : G) ↦ ↑(s h) a) '' ↑H ∧
                              ∃ (w : NamelessShapes.Challenge.Realization v) (w' :
                                NamelessShapes.Challenge.Realization v),
                                NamelessShapes.Challenge.IsRenamed (↑σ) w w' ∧
                                  c = NamelessShapes.Challenge.cls w ∧ c' = NamelessShapes.Challenge.cls w')
                        c) =
                    Quot.mk (fun (y y' : ↑S) ↦ ∃ (g : ↥H), g • y = y') (Θ c)
```

```text
'NamelessShapes.Reflections.distinguished_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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

**Lean theorem** `NamelessShapes.Reflections.subgroup_quotient` (file `NamelessShapes/ReflectionFreeGroups.lean`):

```lean
theorem NamelessShapes.Reflections.subgroup_quotient {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] {S : Type}
  [TopologicalSpace S] [MulAction G S] (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (E :
    ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
        Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w))
  (H : Subgroup G) :
  ∃ (Ψ :
    (Quot fun (c c' : NamelessShapes.Challenge.ShapeSpace v) ↦
        ∃ h ∈ H,
          ∃ (w : NamelessShapes.Challenge.Realization v) (w' : NamelessShapes.Challenge.Realization v),
            NamelessShapes.Challenge.IsRenamed (↑(s h)) w w' ∧
              c = NamelessShapes.Challenge.cls w ∧ c' = NamelessShapes.Challenge.cls w') ≃ₜ
      NamelessShapes.Challenge.OrbitSpace (↥H) S),
    ∀ (c : NamelessShapes.Challenge.ShapeSpace v),
      Ψ
          (Quot.mk
            (fun (c c' : NamelessShapes.Challenge.ShapeSpace v) ↦
              ∃ h ∈ H,
                ∃ (w : NamelessShapes.Challenge.Realization v) (w' : NamelessShapes.Challenge.Realization v),
                  NamelessShapes.Challenge.IsRenamed (↑(s h)) w w' ∧
                    c = NamelessShapes.Challenge.cls w ∧ c' = NamelessShapes.Challenge.cls w')
            c) =
        Quot.mk (fun (y y' : S) ↦ ∃ (g : ↥H), g • y = y') (Θ c)
```

```text
'NamelessShapes.Reflections.subgroup_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' → Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)` (named `E`)

**Lean theorem** `NamelessShapes.Reflections.orbit_homeo` (file `NamelessShapes/ReflectionFreeGroups.lean`):

```lean
theorem NamelessShapes.Reflections.orbit_homeo {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] [Finite V]
  {S : Type} [TopologicalSpace S] [MulAction G S] (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (E :
    ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
        Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) :
  ∃ (Θ₀ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.OrbitSpace G S),
    ∀ (w : NamelessShapes.Challenge.Realization v),
      Θ₀ (NamelessShapes.Challenge.cls₀ w) =
        Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') (Θ (NamelessShapes.Challenge.cls w))
```

```text
'NamelessShapes.Reflections.orbit_homeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' → Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)` (named `E`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: the three theorems together cover the statement.

### 5.2, corollary

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $d\ge5$, let $f\colon S\to T$ be a regular map between non-empty basic sets, and let $N$ be a natural number. There are a $d$-polytope $P$ and a $(d-1)$-polytope $Q$, each with more than $N$ vertices and with no automorphism other than $1$, a marked facet $e$ of $P$ of the type of $Q$, and homeomorphisms $\Theta\colon\mathcal M(P)\to S$ and $\Psi\colon\mathcal M(Q)\to T$, regular in both directions, such that in every realization $w$ of $P$ the shape of the facet $e$ is the point $\Psi^{-1}(f(\Theta([w])))$ of $\mathcal M(Q)$. Since $\mathcal M_0(P)=\mathcal M(P)$ and $\mathcal M_0(Q)=\mathcal M(Q)$, the same holds for the shapes without names. For $d\le4$ the statement is false.

**Status:** proved.

**Lean theorem** `NamelessShapes.RegularMaps.regular_maps_without_names` (file `NamelessShapes/RegularMapsWithoutNames.lean`):

```lean
theorem NamelessShapes.RegularMaps.regular_maps_without_names (d : ℕ) : NamelessShapes.RegularMaps.EveryRegularMap d ↔ 5 ≤ d
```

```text
'NamelessShapes.RegularMaps.regular_maps_without_names' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.RegularMaps.EveryRegularMap`](VERIFY-DEFINITIONS.md#def-namelessshapes-regularmaps-everyregularmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `regular_maps_without_names` SAME: the equivalence is the claim for `d ≥ 5` together with the last sentence of the print.
- `5 ≤ d` from right to left is the first part of the print; from left to right it is the last sentence, that the statement is false for `d ≤ 4`.
- `Θ` and `Ψ` are regular in both directions: `Θ([w])` is regular in the coordinates of `w`, and some choice of one realization in each class is regular on `S`.
- `HasFaceShape Q w e c` says that the list `e` is a marked face of `w` whose shape is the point `c` of the shape space of `Q`. A fixed list that is a facet of `P` is a facet of each realization of `P`.
- The equality of the spaces with and without names is the equality `Θ₀ (cls₀ w) = Θ (cls w)` for homeomorphisms `Θ₀` and `Θ`, and the same for `Ψ`.
- The print proves the case `d ≤ 4` with a space of two points: the shape space of a polytope of dimension at most 3 is connected. The Lean proof uses the same two points and the library theorem that such a polytope never has a shape space with exactly two points. It has no hypothesis.

### 6.1, theorem

**Informal statement** (printed text):

> Let $B$ be a bounded semialgebraic set in $\mathbb R^m$. There are a finite simplicial complex $\mathcal K$ and a homeomorphism from $|\mathcal K|$ onto the closure of $B$ that takes each open simplex into $B$ or into the complement of $B$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Triangulation.theorem_6_1` (file `NamelessShapes/Triangulation.lean`):

```lean
theorem NamelessShapes.Triangulation.theorem_6_1 : NamelessShapes.Triangulation.Theorem_6_1
```

```text
'NamelessShapes.Triangulation.theorem_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Bornology.IsBounded B`
  - `NamelessShapes.Challenge.IsRealSemialgebraic B`

**Definitions of the project:** [`NamelessShapes.Triangulation.Theorem_6_1`](VERIFY-DEFINITIONS.md#def-namelessshapes-triangulation-theorem-6-1).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The paper cites this theorem (Łojasiewicz 1964, Theorem 3) and does not prove it. The Lean proof has two parts. The triangulation of a compact semialgebraic set with finitely many closed semialgebraic subsets is a third-party proof,
  a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers); it is in `Library/ThirdParty/Semialgebraic/`. The step from closed sets to a set `B` that is not closed is in `Triangulation.lean`.
- A finite simplicial complex is an abstract complex on a finite vertex set. The open simplex of `F` is the set of the points of its space with the support `F`. "Semialgebraic" is over `ℝ`.
- The original theorem of Łojasiewicz says more than the printed Theorem 6.1: it treats finitely many sets at the same time, the complex lies in the same space as the set, the homeomorphism is semialgebraic, and it is an analytic
  isomorphism on each open simplex. These claims have no Lean proof here, and the paper does not use them.
- The library has a proposition `PT4.Cor.Lojasiewicz` (in `Library/NamelessSpacesExact/Main.lean`) with a complex in the same space `ℝ^m` as `B`. It is stronger than the printed theorem, and it has no proof here. Part (iv) of
  `NamelessShapes.thm_C` and of `Short4.A.thm_C_short` has it as a hypothesis. `Solution.theorem_A` does not use it.

### 6.2, example

**Informal statement** (printed text):

> Not every semialgebraic set is a shape space, with or without names. Let $X$ be an open triangle together with one of its corners. The corner has no compact neighbourhood in $X$. So $X$ is not locally compact, and by Theorem A(iii) it is not homeomorphic to any $\mathcal M_0(P)$. It is not homeomorphic to any $\mathcal M(P)$ either, because basic sets are locally compact.

**Status:** proved.

**Lean theorem** `NamelessShapes.Examples.example_6_2` (file `NamelessShapes/ExampleNotLocallyCompact.lean`):

```lean
theorem NamelessShapes.Examples.example_6_2 : NamelessShapes.Examples.Example_6_2
```

```text
'NamelessShapes.Examples.example_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Examples.Example_6_2`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-example-6-2).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The statement is for each open triangle and each choice of the corner: the first corner in the list `a`, `b`, `c` is the corner that belongs to `X`. A triangle is given by three affinely independent points of `ℝ²`.
- The paper does not say over which field `X` is semialgebraic. The Lean statement has it over `ℝ` for each triangle, and over `ℚ` for the triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`.
- That basic sets are locally compact is a clause of the statement.

### 6.3, corollary

**Informal statement** (printed text):

> Let $X\subset\mathbb R^n$ be as in Theorem A(i), with the weak inequalities $g_1,\dots,g_k\ge0$, let $d\ge\max(4,k+1)$, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices, an isomorphism of $\{1,-1\}^k$ onto $\operatorname{Aut}(P)$ and a homeomorphism $\mathcal M_0(P)\cong X$ with this property. The stabilizer of a class with names over the point $x\in X$ consists of the $u\in\{1,-1\}^k$ with $g_j(x)=0$ for all $j$ with $u_j=-1$. Each class with names contains a realization on which its stabilizer acts by isometries.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.symmetry_loci_printed` (file `NamelessShapes/SymmetryLociAll.lean`):

```lean
theorem NamelessShapes.Reflections.symmetry_loci_printed (d k n : ℕ) (hd : max 4 (k + 1) ≤ d)
  (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
  (hX :
    X =
      {x : Fin n → ℝ |
        (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧
          (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h})
  (hn : X.Nonempty) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v)) (Φ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑X),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        ∀ (w : NamelessShapes.Challenge.Realization v),
          (∀ (u : Fin k → ℤˣ),
              (∀ (w' : NamelessShapes.Challenge.Realization v),
                  NamelessShapes.Challenge.IsRenamed (↑(s u)) w w' →
                    NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w) ↔
                ∀ (j : Fin k), u j = -1 → (MvPolynomial.aeval ↑(Φ (NamelessShapes.Challenge.cls₀ w))) (g j) = 0) ∧
            (∀ (u : Fin k → ℤˣ),
                NamelessShapes.Challenge.IsProjIso ↑w ↑w ↑(s u) ↔
                  ∀ (j : Fin k), u j = -1 → (MvPolynomial.aeval ↑(Φ (NamelessShapes.Challenge.cls₀ w))) (g j) = 0) ∧
              ∃ (w' : NamelessShapes.Challenge.Realization v),
                NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w ∧
                  ∀ (u : Fin k → ℤˣ),
                    (∃ (r : NamelessShapes.Challenge.O d),
                        ∀ (a : V),
                          r (NamelessShapes.Challenge.point (↑w' a)) =
                            NamelessShapes.Challenge.point (↑w' (↑(s u) a))) ↔
                      ∀ (w₂ : NamelessShapes.Challenge.Realization v),
                        NamelessShapes.Challenge.IsRenamed (↑(s u)) w w₂ →
                          NamelessShapes.Challenge.cls w₂ = NamelessShapes.Challenge.cls w
```

```text
'NamelessShapes.Reflections.symmetry_loci_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `max 4 (k + 1) ≤ d` (named `hd`)
  - `X = {x : Fin n → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h}` (named `hX`)
  - `X.Nonempty` (named `hn`)

**Lean theorem** `NamelessShapes.Reflections.symmetric_iff_fixed` (file `NamelessShapes/SymmetryLociAll.lean`):

```lean
theorem NamelessShapes.Reflections.symmetric_iff_fixed {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (σ : ↥(NamelessShapes.Challenge.Aut v)) (w : NamelessShapes.Challenge.Realization v) :
  NamelessShapes.Challenge.IsProjIso ↑w ↑w ↑σ ↔
    ∀ (w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑σ) w w' → NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w
```

```text
'NamelessShapes.Reflections.symmetric_iff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)

**Lean theorem** `NamelessShapes.Reflections.symmetry_loci` (file `NamelessShapes/SymmetryLoci.lean`):

```lean
theorem NamelessShapes.Reflections.symmetry_loci (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (E P : Finset (MvPolynomial (Fin n) ℚ))
  (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
  (hX :
    X =
      {x : Fin n → ℝ |
        (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧
          (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h})
  (hn : X.Nonempty) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v)) (Φ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑X),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        (∀ (w : NamelessShapes.Challenge.Realization v) (u : Fin k → ℤˣ),
            (∀ (w' : NamelessShapes.Challenge.Realization v),
                NamelessShapes.Challenge.IsRenamed (↑(s u)) w w' →
                  NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w) ↔
              ∀ (j : Fin k), u j ≠ 1 → (MvPolynomial.aeval ↑(Φ (NamelessShapes.Challenge.cls₀ w))) (g j) = 0) ∧
          ∀ (x : ↑X),
            ∃ (w : NamelessShapes.Challenge.Realization v),
              Φ (NamelessShapes.Challenge.cls₀ w) = x ∧
                ∀ (u : Fin k → ℤˣ),
                  (∃ (r : NamelessShapes.Challenge.O d),
                      ∀ (a : V),
                        r (NamelessShapes.Challenge.point (↑w a)) = NamelessShapes.Challenge.point (↑w (↑(s u) a))) ↔
                    ∀ (j : Fin k), u j ≠ 1 → (MvPolynomial.aeval ↑x) (g j) = 0
```

```text
'NamelessShapes.Reflections.symmetry_loci' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `max 4 (k + 1) ≤ d` (named `hd`)
  - `X = {x : Fin n → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h}` (named `hX`)
  - `X.Nonempty` (named `hn`)

**Definitions of the project:** [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `symmetric_iff_fixed` SAME as the sentence of Section 1.5 that an automorphism comes from a projective symmetry exactly for the classes that it fixes. `symmetry_loci` WEAKER: missing is that each class, not only one over each point `x`, has a realization on which its stabilizer acts by isometries. `symmetry_loci_printed` has it.
- Reader: `symmetry_loci_printed` SAME. `symmetry_loci` is a weaker form: it gives such a realization in one class over each `x`.
- `symmetric_iff_fixed` is a step: an automorphism is a projective symmetry of `w` if and only if it fixes the class of `w`.

### 6.4, example

**Informal statement** (printed text):

> The dimension of the space is no obstacle in dimension $4$. A closed ball of any dimension is given by the one inequality $1-\sum x_i^2\ge0$. So for each $n\ge0$ it is homeomorphic to $\mathcal M_0(P)$ for a $4$-polytope $P$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.closed_ball` (file `NamelessShapes/ReflectionFreeGroups.lean`):

```lean
theorem NamelessShapes.Reflections.closed_ball (n d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Metric.closedBall 0 1))
```

```text
'NamelessShapes.Reflections.closed_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER: each `d ≥ 4` and more than `N` vertices.

### 6.5, example

**Informal statement** (printed text):

> Let the group with two elements act on the sphere $S^n\subset\mathbb R^{n+1}$ by $x\mapsto-x$. Theorem C gives a $4$-polytope $P$ with exactly two automorphisms for which $\mathcal M(P)$ is homeomorphic to $S^n$ and $\mathcal M_0(P)$ to the real projective space of dimension $n$. The other automorphism acts on $S^n$ by $x\mapsto-x$, which has no fixed point. Hence no class with names is symmetric here, and the map $\mathcal M(P)\to\mathcal M_0(P)$ that forgets the names is a double covering.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.sphere_double_covering` (file `NamelessShapes/SphereCovering.lean`):

```lean
theorem NamelessShapes.Reflections.sphere_double_covering (n d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nat.card ↥(NamelessShapes.Challenge.Aut v) = 2 ∧
          ∃ (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑(Metric.sphere 0 1)) (Θ₀ :
            NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ Quot fun (x y : ↑(Metric.sphere 0 1)) ↦ y = x ∨ ↑y = -↑x),
            (∀ (w : NamelessShapes.Challenge.Realization v),
                Θ₀ (NamelessShapes.Challenge.cls₀ w) =
                  Quot.mk (fun (x y : ↑(Metric.sphere 0 1)) ↦ y = x ∨ ↑y = -↑x)
                    (Θ (NamelessShapes.Challenge.cls w))) ∧
              (∀ σ ∈ NamelessShapes.Challenge.Aut v,
                  σ ≠ 1 →
                    ∀ (w w' : NamelessShapes.Challenge.Realization v),
                      NamelessShapes.Challenge.IsRenamed σ w w' →
                        ↑(Θ (NamelessShapes.Challenge.cls w')) = -↑(Θ (NamelessShapes.Challenge.cls w))) ∧
                (∀ σ ∈ NamelessShapes.Challenge.Aut v,
                    σ ≠ 1 →
                      ∀ (w : NamelessShapes.Challenge.Realization v),
                        ¬NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ) ∧
                  ∃ (p : NamelessShapes.Challenge.ShapeSpace v → NamelessShapes.Challenge.ShapeSpace₀ v),
                    (∀ (w : NamelessShapes.Challenge.Realization v),
                        p (NamelessShapes.Challenge.cls w) = NamelessShapes.Challenge.cls₀ w) ∧
                      IsCoveringMap p ∧ ∀ (c : NamelessShapes.Challenge.ShapeSpace₀ v), Nat.card ↑(p ⁻¹' {c}) = 2
```

```text
'NamelessShapes.Reflections.sphere_double_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Lean theorem** `NamelessShapes.Reflections.free_covering` (file `NamelessShapes/SphereCovering.lean`):

```lean
theorem NamelessShapes.Reflections.free_covering {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] [Finite G]
  {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [MulAction G S]
  (cs : ∀ (g : G), Continuous fun (y : S) ↦ g • y) (free : ∀ (g : G) (y : S), g • y = y → g = 1)
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (Θ₀ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.OrbitSpace G S)
  (h :
    ∀ (w : NamelessShapes.Challenge.Realization v),
      Θ₀ (NamelessShapes.Challenge.cls₀ w) =
        Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') (Θ (NamelessShapes.Challenge.cls w))) :
  ∃ (p : NamelessShapes.Challenge.ShapeSpace v → NamelessShapes.Challenge.ShapeSpace₀ v),
    (∀ (w : NamelessShapes.Challenge.Realization v),
        p (NamelessShapes.Challenge.cls w) = NamelessShapes.Challenge.cls₀ w) ∧
      IsCoveringMap p ∧ ∀ (c : NamelessShapes.Challenge.ShapeSpace₀ v), Nat.card ↑(p ⁻¹' {c}) = Nat.card G
```

```text
'NamelessShapes.Reflections.free_covering' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `T2Space S` (instance)
  - `LocallyCompactSpace S` (instance)
  - `∀ (g : G), Continuous fun (y : S) ↦ g • y` (named `cs`)
  - `∀ (g : G) (y : S), g • y = y → g = 1` (named `free`)
  - `∀ (w : NamelessShapes.Challenge.Realization v), Θ₀ (NamelessShapes.Challenge.cls₀ w) = Quot.mk (fun (y y' : S) ↦ ∃ (g : G), g • y = y') (Θ (NamelessShapes.Challenge.cls w))` (named `h`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `free_covering` STRONGER than the last sentence: each free action of a finite group on a locally compact Hausdorff space gives a covering with `|G|` sheets.
- Reader: `sphere_double_covering` SAME, with the double covering; it holds for each `d ≥ 4` and with more than `N` vertices. `free_covering` is its step for each free action.

### 6.6, theorem

**Informal statement** (printed text):

> Let a finite group $A$ act on a basic set $S$ by basic maps. The orbits of the points whose stabilizers have odd order form an open subset of $S/A$, and this subset is homeomorphic to a basic set.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.odd_part_basic` (file `NamelessShapes/OddStabilizers.lean`):

```lean
theorem NamelessShapes.Reflections.odd_part_basic {A ν : Type} [Group A] [Finite A] [Finite ν] {S : Set (ν → ℝ)}
  [MulAction A ↑S] (hA : ∀ (g : A), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)) :
  IsOpen {c : MulAction.orbitRel.Quotient A ↑S | ∀ (y : ↑S), ⟦y⟧ = c → Odd (Nat.card ↥(MulAction.stabilizer A y))} ∧
    ∃ (κ : Type) (x : Fintype κ) (R : Set (κ → ℝ)),
      PT4.G.Basic R ∧
        Nonempty
          (↑{c : MulAction.orbitRel.Quotient A ↑S |
                ∀ (y : ↑S), ⟦y⟧ = c → Odd (Nat.card ↥(MulAction.stabilizer A y))} ≃ₜ
            ↑R)
```

```text
'NamelessShapes.Reflections.odd_part_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite A` (instance)
  - `Finite ν` (instance)
  - `∀ (g : A), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)` (named `hA`)

**Definitions of the project:** [`PT4.Equi.BasicMap`](VERIFY-DEFINITIONS.md#def-pt4-equi-basicmap), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: covered. The set can be empty, in the text and in Lean.

### 6.7, corollary

**Informal statement** (printed text):

> Let $P$ be a polytope of any dimension.
>
> **(i)** The images in $\mathcal M_0(P)$ of the classes in $\mathcal M(P)$ whose stabilizers in $\operatorname{Aut}(P)$ have odd order form an open subset of $\mathcal M_0(P)$ that is homeomorphic to a basic set.
>
> **(ii)** If the order of $\operatorname{Aut}(P)$ is odd, then for each $e\ge4$ there is an $e$-polytope $P'$ such that $\mathcal M(P')$ and $\mathcal M_0(P')$ are homeomorphic to $\mathcal M_0(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.odd_part_shape` (file `NamelessShapes/OddStabilizers.lean`):

```lean
theorem NamelessShapes.Reflections.odd_part_shape {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) :
  IsOpen
      {c : PT4.G.Cls0 v |
        ∀ (w : PT4.G.Real v),
          PT4.G.cl0 w = c → Odd (Nat.card ↥(MulAction.stabilizer (↥(PT4.Grp.combAut v)) (PT4.G.cl w)))} ∧
    ∃ (κ : Type) (x : Fintype κ) (R : Set (κ → ℝ)),
      PT4.G.Basic R ∧
        Nonempty
          (↑{c : PT4.G.Cls0 v |
                ∀ (w : PT4.G.Real v),
                  PT4.G.cl0 w = c → Odd (Nat.card ↥(MulAction.stabilizer (↥(PT4.Grp.combAut v)) (PT4.G.cl w)))} ≃ₜ
            ↑R)
```

```text
'NamelessShapes.Reflections.odd_part_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)

**Lean theorem** `NamelessShapes.Reflections.odd_group` (file `NamelessShapes/OddStabilizers.lean`):

```lean
theorem NamelessShapes.Reflections.odd_group {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (ho : Odd (Nat.card ↥(NamelessShapes.Challenge.Aut v))) (e : ℕ)
  (he : 4 ≤ e) :
  ∃ (V' : Type) (x : Fintype V') (v' : V' → Fin e → ℝ),
    NamelessShapes.Challenge.IsPolytope v' ∧
      Nonempty (NamelessShapes.Challenge.ShapeSpace v' ≃ₜ NamelessShapes.Challenge.ShapeSpace₀ v) ∧
        Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v' ≃ₜ NamelessShapes.Challenge.ShapeSpace₀ v)
```

```text
'NamelessShapes.Reflections.odd_group' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `Odd (Nat.card ↥(NamelessShapes.Challenge.Aut v))` (named `ho`)
  - `4 ≤ e` (named `he`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Cls0`](VERIFY-DEFINITIONS.md#def-pt4-g-cls0), [`PT4.G.instTopologicalSpaceCls0`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls0), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.cl0`](VERIFY-DEFINITIONS.md#def-pt4-g-cl0), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY-DEFINITIONS.md#def-pl-n1-clsact), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PT4.G.Basic`](VERIFY-DEFINITIONS.md#def-pt4-g-basic), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `odd_part_shape` SAME as part (i): the stabilizers of the classes over one point are conjugate, so "all classes over the point" and "one class over the point" say the same.
- Reader: covered. `odd_part_shape` is (i) and `odd_group` is (ii).
- The set in `odd_part_shape` has the classes without names for which every class with names over it has a stabilizer of odd order. The classes with names over one class without names form one orbit of `Aut(P)`, so their stabilizers are conjugate, and this is the printed set.

### 7.1, example

**Informal statement** (printed text):

> The simplest case is the interval $[0,1]$, or $[0,1)$. By Theorem B it is the shape space of no polytope with names. The proof of Theorem A(i) shows how it occurs without names. Write $[0,1)$ as $\{x:x\ge0,\ x<1\}$. The space with names is the parabola arc $\{(x,z):z^2=x,\ x<1\}$, an open interval. The group with two elements acts by $z\mapsto-z$. The polytope has exactly two automorphisms. For $d=4$ the matrix $\rho=\mathrm{diag}(-1,-1,1,1)$, by which this proof represents the group, takes the chosen realization $W(x,z)$ to $W(x,-z)$, and the vertices are permuted by the second automorphism. For $z\ne0$ these are two classes with names and one class without names. For $z=0$ the realization $W(0,0)$ has the symmetry $\rho$. The end point $0$ of $[0,1)$ is thus the class of a symmetric polytope.
>
> The closed interval occurs in the same way (Figure 15). Write $[-1,1]$ as $\{x:1-x^2\ge0\}$. The space with names is the circle $x^2+z^2=1$, and both end points are classes of symmetric polytopes. The group with two elements can also act on the circle by $(x,z)\mapsto(-x,-z)$. By Theorem C this action occurs too. Then the space without names is again a circle, and no realization has a projective symmetry that moves a vertex.
>
> Two kinds of reflections must be kept apart. The map $(x,z)\mapsto(x,-z)$ is a reflection of the *space of shapes*. The matrix $\rho$, which acts on the *polytopes*, is a rotation of $\mathbb R^4$ and not a reflection. Condition (1.1) and Theorem E are about reflections of the second kind only.
>
> Caption of Figure 15: A circle becomes an interval. Theorem A(i) with the inequality $1-x^2\ge0$ gives a $4$-polytope with exactly two automorphisms, $1$ and $-1$. Its shape space with names is a circle (left). The second automorphism exchanges the upper half (solid) and the lower half (dashed), as the double arrows show. It fixes two classes, the black points on the dotted axis. So the shape space without names is a closed interval (right), and its end points are the classes with a symmetric realization.
>

**Status:** proved.

**Lean theorem** `NamelessShapes.Examples.example_7_1` (file `NamelessShapes/ExampleInterval.lean`):

```lean
theorem NamelessShapes.Examples.example_7_1 : NamelessShapes.Examples.Example_7_1
```

```text
'NamelessShapes.Examples.example_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Examples.closed_interval` (file `NamelessShapes/CircleExample.lean`):

```lean
theorem NamelessShapes.Examples.closed_interval :
  {x : ℝ | 0 ≤ 1 - x ^ 2} = Set.Icc (-1) 1 ∧
    ∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ :
        NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.circle) (Θ₀ :
        NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Icc (-1) 1)) (W :
        ↑NamelessShapes.Examples.circle → NamelessShapes.Challenge.Realization v),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            σ ≠ 1 ∧
              (∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
                Continuous W ∧
                  (∀ (y : ↑NamelessShapes.Examples.circle), Θ (NamelessShapes.Challenge.cls (W y)) = y) ∧
                    (∀ (w w' : NamelessShapes.Challenge.Realization v),
                        NamelessShapes.Challenge.IsRenamed σ w w' →
                          Θ (NamelessShapes.Challenge.cls w') =
                            NamelessShapes.Examples.upsideDown (Θ (NamelessShapes.Challenge.cls w))) ∧
                      (∀ (w : NamelessShapes.Challenge.Realization v),
                          ↑(Θ₀ (NamelessShapes.Challenge.cls₀ w)) = ↑(Θ (NamelessShapes.Challenge.cls w)) 0) ∧
                        (∀ (w w' : NamelessShapes.Challenge.Realization v),
                            NamelessShapes.Challenge.IsRenamed σ w w' →
                              (NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w ↔
                                Θ (NamelessShapes.Challenge.cls w) = NamelessShapes.Examples.endPoint 1 ∨
                                  Θ (NamelessShapes.Challenge.cls w) = NamelessShapes.Examples.endPoint (-1))) ∧
                          (∀ (w : NamelessShapes.Challenge.Realization v),
                              (∃ (τ : Equiv.Perm V), τ ≠ 1 ∧ NamelessShapes.Challenge.IsProjIso (↑w) (↑w) τ) ↔
                                Θ (NamelessShapes.Challenge.cls w) = NamelessShapes.Examples.endPoint 1 ∨
                                  Θ (NamelessShapes.Challenge.cls w) = NamelessShapes.Examples.endPoint (-1)) ∧
                            ∀ (u : ℤˣ),
                              ↑(Θ₀ (NamelessShapes.Challenge.cls₀ (W (NamelessShapes.Examples.endPoint u)))) = ↑↑u ∧
                                ∀ (a : V) (k : Fin 4),
                                  ![-1, -1, 1, 1] k * ↑(W (NamelessShapes.Examples.endPoint u)) a k =
                                    ↑(W (NamelessShapes.Examples.endPoint u)) (σ a) k
```

```text
'NamelessShapes.Examples.closed_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Examples.closed_interval_in_the_same_way` (file `NamelessShapes/ClosedIntervalSameWay.lean`):

```lean
theorem NamelessShapes.Examples.closed_interval_in_the_same_way (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.circle) (Θ₀ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Icc (-1) 1)) (W :
    ↑NamelessShapes.Examples.circle → NamelessShapes.Challenge.Realization v),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        σ ≠ 1 ∧
          (∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
            Continuous W ∧
              (∀ (y : ↑NamelessShapes.Examples.circle), Θ (NamelessShapes.Challenge.cls (W y)) = y) ∧
                (∀ (w w' : NamelessShapes.Challenge.Realization v),
                    NamelessShapes.Challenge.IsRenamed σ w w' →
                      Θ (NamelessShapes.Challenge.cls w') =
                        NamelessShapes.Examples.upsideDown (Θ (NamelessShapes.Challenge.cls w))) ∧
                  (∀ (w : NamelessShapes.Challenge.Realization v),
                      ↑(Θ₀ (NamelessShapes.Challenge.cls₀ w)) = ↑(Θ (NamelessShapes.Challenge.cls w)) 0) ∧
                    (∀ (y : ↑NamelessShapes.Examples.circle) (a : V) (k : Fin 4),
                        ![-1, -1, 1, 1] k * ↑(W y) a k = ↑(W (NamelessShapes.Examples.upsideDown y)) (σ a) k) ∧
                      (∀ (y : ↑NamelessShapes.Examples.circle),
                          ↑y 1 ≠ 0 →
                            NamelessShapes.Challenge.cls (W y) ≠
                                NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.upsideDown y)) ∧
                              NamelessShapes.Challenge.cls₀ (W y) =
                                  NamelessShapes.Challenge.cls₀ (W (NamelessShapes.Examples.upsideDown y)) ∧
                                ∀ (w : NamelessShapes.Challenge.Realization v),
                                  NamelessShapes.Challenge.cls₀ w = NamelessShapes.Challenge.cls₀ (W y) ↔
                                    NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (W y) ∨
                                      NamelessShapes.Challenge.cls w =
                                        NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.upsideDown y))) ∧
                        ∀ (u : ℤˣ),
                          ↑(Θ₀ (NamelessShapes.Challenge.cls₀ (W (NamelessShapes.Examples.endPoint u)))) = ↑↑u ∧
                            ∀ (a : V) (k : Fin 4),
                              ![-1, -1, 1, 1] k * ↑(W (NamelessShapes.Examples.endPoint u)) a k =
                                ↑(W (NamelessShapes.Examples.endPoint u)) (σ a) k
```

```text
'NamelessShapes.Examples.closed_interval_in_the_same_way' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Examples.antipodal_circle` (file `NamelessShapes/CircleExample.lean`):

```lean
theorem NamelessShapes.Examples.antipodal_circle (d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (σ : Equiv.Perm V) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.circle) (Θ₀ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑NamelessShapes.Examples.circle),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        σ ≠ 1 ∧
          (∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
            (∀ (w w' : NamelessShapes.Challenge.Realization v),
                NamelessShapes.Challenge.IsRenamed σ w w' →
                  Θ (NamelessShapes.Challenge.cls w') =
                    NamelessShapes.Examples.antipode (Θ (NamelessShapes.Challenge.cls w))) ∧
              (∀ (w : NamelessShapes.Challenge.Realization v),
                  ↑(Θ₀ (NamelessShapes.Challenge.cls₀ w)) =
                    ![↑(Θ (NamelessShapes.Challenge.cls w)) 0 ^ 2 - ↑(Θ (NamelessShapes.Challenge.cls w)) 1 ^ 2,
                      2 * ↑(Θ (NamelessShapes.Challenge.cls w)) 0 * ↑(Θ (NamelessShapes.Challenge.cls w)) 1]) ∧
                ∀ (w : NamelessShapes.Challenge.Realization v) (τ : Equiv.Perm V),
                  NamelessShapes.Challenge.IsProjIso (↑w) (↑w) τ → ∀ (a : V), τ a = a
```

```text
'NamelessShapes.Examples.antipodal_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`NamelessShapes.Examples.Example_7_1`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-example-7-1), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Examples.circle`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-circle), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Examples.upsideDown`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-upsidedown), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Examples.endPoint`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-endpoint), [`NamelessShapes.Examples.antipode`](VERIFY-DEFINITIONS.md#def-namelessshapes-examples-antipode).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `example_7_1` is the first paragraph. The second paragraph and Figure 15 are the two theorems of `CircleExample.lean` and the theorem of `ClosedIntervalSameWay.lean`. The third paragraph explains the two kinds of reflections and has no theorem.
- Reader: `closed_interval` SAME as the first three sentences of the second paragraph and the caption of Figure 15. That `ρ` takes `W(x, z)` to `W(x, -z)` is stated at the two end points only; the text says "in the same way" there, and the next theorem has it at each point.
- Reader: `closed_interval_in_the_same_way` SAME as the second paragraph up to "both end points are classes of symmetric polytopes": one polytope has exactly two automorphisms, `ρ` takes `W(x, z)` to `W(x, -z)` for each point of the circle, and for `z ≠ 0` these are two classes with names and one class without names. It has more than `N` vertices for each `N`, which the print does not say.
- Reader: `antipodal_circle` STRONGER than the last three sentences: each `d ≥ 4`, more than `N` vertices, and the map that forgets the names is `(x, z) ↦ (x² - z², 2xz)`.
- "The shape space of no polytope with names" is stated for polytopes of each dimension.
- That `[0,1]` occurs without names is stated for `d = 4`. The paper does not name the dimension.
- For each `N` one `4`-polytope with more than `N` vertices has all the properties of `IsIntervalPolytope`. The matrix of the paper is for `d = 4`.
- A point of the arc is a function `y` on `{0, 1}` with `x = y 0` and `z = y 1`.
- The sentence that the proof of Theorem A (i) shows how the interval occurs is not a mathematical claim. The construction is the last part of the statement.

### 8.1, theorem

**Informal statement** (printed text):

> Let $P$, $T$, $w$ and $s$ be as in Theorem E, and let the component of $[w]$ in $\mathcal M(P)$ be compact. Then one of the following holds.
>
> **(i)** There is a facet $A$ with $s(A)\ne A$ such that each vertex is in $A$ or in $s(A)$, and $s$ preserves every facet other than $A$ and $s(A)$.
>
> **(ii)** There is a vertex $a$ with $s(a)\ne a$ such that each facet contains $a$ or $s(a)$, and $s$ fixes every vertex other than $a$ and $s(a)$.
>
> In both cases $s$ fixes each class in each compact component of $\mathcal M(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.theorem_E_sharp` (file `NamelessShapes/ReflectionsCompact.lean`):

```lean
theorem NamelessShapes.Reflections.theorem_E_sharp (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : PU6.IsPolytope v)
  (w : PT4.G.Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T)
  (hs : ⇑T '' Set.range ↑w = Set.range ↑w) :
  ∃! s : Equiv.Perm V,
    (∀ (a : V), T (↑w a) = ↑w (s a)) ∧
      s ∈ PT4.Grp.combAut v ∧
        (IsCompact (connectedComponent (PT4.G.cl w)) →
          ((∃ (A : Set V),
                PT4Fin.IsFacet v A ∧
                  PT4Fin.IsFacet v (⇑s '' A) ∧
                    ⇑s '' A ≠ A ∧
                      A ∪ ⇑s '' A = Set.univ ∧
                        ∀ (Z : Set V), PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ ⇑s '' A → ⇑s '' Z = Z) ∨
              ∃ (a : V),
                s a ≠ a ∧
                  (∀ (Z : Set V), PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ (b : V), b ≠ a → b ≠ s a → s b = b) ∧
            ∀ (w' w'' : PT4.G.Real v),
              IsCompact (connectedComponent (PT4.G.cl w')) →
                NamelessShapes.Challenge.IsRenamed s w' w'' → PT4.G.cl w'' = PT4.G.cl w')
```

```text
'NamelessShapes.Reflections.theorem_E_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `⇑T '' Set.range ↑w = Set.range ↑w` (named `hs`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: covered; the theorem contains Theorem E. `combAut v` is the group of the automorphisms, and `cl w` is the class of `w`.

### 8.2, corollary

**Informal statement** (printed text):

> Let $S$ be compact, and let $P$, $s$, $\Theta$, $W$ have the properties (i) and (ii) of Theorem D, for a finite group $G\subset O(d)$ that acts on $S$. A reflection in $G$ that fixes one point of $S$ fixes all points of $S$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.reflection_acts_trivially` (file `NamelessShapes/ReflectionsCompact.lean`):

```lean
theorem NamelessShapes.Reflections.reflection_acts_trivially {G : Type} [Group G] {d : ℕ}
  (ρ : G →* NamelessShapes.Challenge.O d) {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type}
  [Finite V] (v : V → Fin d → ℝ) (hv : PU6.IsPolytope v) (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ : PT4.G.Cls v ≃ₜ S)
  (W : S → PT4.G.Real v) (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (g : G)
  (hg : NamelessShapes.Challenge.IsReflection (ρ g)) (y₀ : S) (h₀ : g • y₀ = y₀) (y : S) : g • y = y
```

```text
'NamelessShapes.Reflections.reflection_acts_trivially' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CompactSpace S` (instance)
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Challenge.IsReflection (ρ g)` (named `hg`)
  - `g • y₀ = y₀` (named `h₀`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER: `S` is any compact space, and `G` need not be finite. `IsEquivariant ρ v s Θ W` is the pair of the properties (i) and (ii) of Theorem D.

### 8.3, corollary

**Informal statement** (printed text):

> Let $d\ge4$, and let a finite group $G\subset O(d)$ act faithfully by basic maps on a non-empty compact basic set $S$. There are $P$, $s$, $\Theta$ and $W$ with the properties (i) and (ii) of Theorem D if and only if (1.1) holds.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.compact_condition` (file `NamelessShapes/ReflectionFreeGroups.lean`):

```lean
theorem NamelessShapes.Reflections.compact_condition (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G]
  (ρ : G →* NamelessShapes.Challenge.O d) (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hb : NamelessShapes.Challenge.ActsByBasicMaps G S) (hK : IsCompact S)
  (hf : ∀ (g : G), (∀ (y : ↑S), g • y = y) → g = 1) :
  (∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) ↔
    ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
      NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsPolytope v ∧ NamelessShapes.Challenge.IsEquivariant ρ v s Θ W
```

```text
'NamelessShapes.Reflections.compact_condition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `hρ`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hb`)
  - `IsCompact S` (named `hK`)
  - `∀ (g : G), (∀ (y : ↑S), g • y = y) → g = 1` (named `hf`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The hypothesis `hf` says that the action is faithful, and the left side of the equivalence is (1.1).

### 8.4, corollary

**Informal statement** (printed text):

> Let $d\ge3$, and let $P$ be a $d$-polytope for which $\mathcal M(P)$ is compact. Then no realization of $P$ is mapped to itself by all signed permutations of the coordinates.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.no_signed_permutations` (file `NamelessShapes/SignedPermutations.lean`):

```lean
theorem NamelessShapes.Reflections.no_signed_permutations {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (hK : CompactSpace (NamelessShapes.Challenge.ShapeSpace v))
  (w : NamelessShapes.Challenge.Realization v) : ¬NamelessShapes.Remarks.SignedPermutationsKeep ↑w
```

```text
'NamelessShapes.Reflections.no_signed_permutations' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `3 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `CompactSpace (NamelessShapes.Challenge.ShapeSpace v)` (named `hK`)

**Lean theorem** `NamelessShapes.Reflections.cube_not_compact` (file `NamelessShapes/SignedPermutations.lean`):

```lean
theorem NamelessShapes.Reflections.cube_not_compact {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v)
  (hK : IsCompact (connectedComponent (NamelessShapes.Challenge.cls w))) {c : ℝ} (c0 : 0 < c)
  (hR :
    Set.range ↑w = {x : Fin d → ℝ | ∃ (i : Fin d), x = Pi.single i c ∨ x = Pi.single i (-c)} ∨
      Set.range ↑w = {x : Fin d → ℝ | ∀ (i : Fin d), x i = c ∨ x i = -c}) :
  False
```

```text
'NamelessShapes.Reflections.cube_not_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `3 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `IsCompact (connectedComponent (NamelessShapes.Challenge.cls w))` (named `hK`)
  - `0 < c` (named `c0`)
  - `Set.range ↑w = {x : Fin d → ℝ | ∃ (i : Fin d), x = Pi.single i c ∨ x = Pi.single i (-c)} ∨ Set.range ↑w = {x : Fin d → ℝ | ∀ (i : Fin d), x i = c ∨ x i = -c}` (named `hR`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Remarks.SignedPermutationsKeep`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-signedpermutationskeep), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `no_signed_permutations` SAME. `SignedPermutationsKeep` is defined in `CrossPolytopeOrCube.lean`.
- `cube_not_compact` is the step for the cross-polytope and the cube, for a class in a compact component.

### 8.5, lemma

**Informal statement** (printed text):

> Let $w$ be a realization of a $d$-polytope $P$, and let $\Gamma\subseteq\operatorname{Aut}(P)$ be isomorphic to $(\mathbb Z/2)^m$ and fix the class $[w]\in\mathcal M(P)$. Then there is a realization $w'\sim w$ on which each $\gamma\in\Gamma$ acts by a change of signs: for each $\gamma$ there is a diagonal matrix $\chi(\gamma)$ with entries $\pm1$ and $w'_{\gamma a}=\chi(\gamma)w'_a$ for all names $a$. The map $\chi$ is an injective homomorphism. In particular $m\le d$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.diagonal_lemma` (file `NamelessShapes/DiagonalLemma.lean`):

```lean
theorem NamelessShapes.Reflections.diagonal_lemma {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v) {m : ℕ}
  (φ : (Fin m → ℤˣ) →* Equiv.Perm V) (inj : Function.Injective ⇑φ)
  (hφ : ∀ (u : Fin m → ℤˣ), NamelessShapes.Challenge.IsProjIso (↑w) (↑w) (φ u)) :
  (∀ (u : Fin m → ℤˣ), φ u ∈ NamelessShapes.Challenge.Aut v) ∧
    (∃ (w' : NamelessShapes.Challenge.Realization v) (χ : (Fin m → ℤˣ) →* Fin d → ℤˣ),
        NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w ∧
          Function.Injective ⇑χ ∧ ∀ (u : Fin m → ℤˣ) (a : V) (i : Fin d), ↑w' ((φ u) a) i = ↑↑(χ u i) * ↑w' a i) ∧
      m ≤ d
```

```text
'NamelessShapes.Reflections.diagonal_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `Function.Injective ⇑φ` (named `inj`)
  - `∀ (u : Fin m → ℤˣ), NamelessShapes.Challenge.IsProjIso (↑w) (↑w) (φ u)` (named `hφ`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME, with the last sentence on `χ`. That the group fixes the class is written as: each `φ u` is a projective map of `w` to itself. By `symmetric_iff_fixed` this is the same.

### 8.6, theorem

**Informal statement** (printed text):

> Let $d\ge3$, let $P$ be a $d$-polytope, and let $\Gamma\subseteq\operatorname{Aut}(P)$ be isomorphic to $(\mathbb Z/2)^d$. Then $\Gamma$ fixes no class that lies in a compact component of $\mathcal M(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.rank_bound` (file `NamelessShapes/RankBound.lean`):

```lean
theorem NamelessShapes.Reflections.rank_bound {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hd : 3 ≤ d)
  (hv : PU6.IsPolytope v) (w : PT4.G.Real v) (hK : IsCompact (connectedComponent (PT4.G.cl w)))
  (φ : (Fin d → ℤˣ) →* Equiv.Perm V) (hφ : Function.Injective ⇑φ)
  (h : ∀ (u : Fin d → ℤˣ), PU6.IsProjIso (↑w) (↑w) (φ u)) : False
```

```text
'NamelessShapes.Reflections.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `3 ≤ d` (named `hd`)
  - `PU6.IsPolytope v` (named `hv`)
  - `IsCompact (connectedComponent (PT4.G.cl w))` (named `hK`)
  - `Function.Injective ⇑φ` (named `hφ`)
  - `∀ (u : Fin d → ℤˣ), PU6.IsProjIso (↑w) (↑w) (φ u)` (named `h`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The hypothesis `h` says that the group fixes the class of `w`.

### 8.7, corollary

**Informal statement** (printed text):

> Let $d\ge3$, and let a $d$-polytope $P$ have a finite and odd number of classes with names. Then $\operatorname{Aut}(P)$ has no subgroup isomorphic to $(\mathbb Z/2)^d$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.odd_classes` (file `NamelessShapes/RankBound.lean`):

```lean
theorem NamelessShapes.Reflections.odd_classes {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hd : 3 ≤ d)
  (hv : PU6.IsPolytope v) [Finite (PT4.G.Cls v)] (ho : Odd (Nat.card (PT4.G.Cls v)))
  (φ : (Fin d → ℤˣ) →* ↥(PT4.Grp.combAut v)) : ¬Function.Injective ⇑φ
```

```text
'NamelessShapes.Reflections.odd_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `3 ≤ d` (named `hd`)
  - `PU6.IsPolytope v` (named `hv`)
  - `Finite (PT4.G.Cls v)` (instance)
  - `Odd (Nat.card (PT4.G.Cls v))` (named `ho`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME.

### 8.8, corollary

**Informal statement** (printed text):

> Let $r\ge3$. The least dimension of a projectively unique polytope whose automorphism group contains $(\mathbb Z/2)^r$ is $r+1$. In dimension $r+1$ there are such polytopes with arbitrarily many vertices whose automorphism group is isomorphic to $(\mathbb Z/2)^r$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.least_dimension` (file `NamelessShapes/RankBound.lean`):

```lean
theorem NamelessShapes.Reflections.least_dimension (r : ℕ) (hr : 3 ≤ r) :
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
      NamelessShapes.Challenge.IsPolytope v →
        Subsingleton (NamelessShapes.Challenge.ShapeSpace v) →
          ∀ (φ : (Fin r → ℤˣ) →* ↥(NamelessShapes.Challenge.Aut v)), Function.Injective ⇑φ → r + 1 ≤ d) ∧
    ∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin (r + 1) → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
              Nonempty ((Fin r → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v))
```

```text
'NamelessShapes.Reflections.least_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ r` (named `hr`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. A projectively unique polytope is one with one class: `Subsingleton (ShapeSpace v)`.

### 8.9, theorem

**Informal statement** (printed text):

> Let $P$ be a $4$-polytope, and let an affine reflection take the set of the vertices of a realization $w$ of $P$ onto itself. If the component of $[w]$ in $\mathcal M(P)$ is compact, then $P$ is projectively unique, and $P$ has at most nine vertices. The product of two triangles shows that nine is attained.

**One statement with all clauses:** `AuditExtra.Solution.Theorem_8_9`; [VERIFY.md](VERIFY.md), Section 1.11, has it. The two theorems below are the parts from which it is proved.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.mirror_compact_four` (file `NamelessShapes/MirrorDimensionFour.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_compact_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v)
  (T : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T)
  (hs : ⇑T '' Set.range ↑w = Set.range ↑w) (hK : IsCompact (connectedComponent (NamelessShapes.Challenge.cls w))) :
  NamelessShapes.Remarks.ProjectivelyUnique v ∧
    Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1 ∧ Fintype.card V ≤ 9
```

```text
'NamelessShapes.Reflections.mirror_compact_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `⇑T '' Set.range ↑w = Set.range ↑w` (named `hs`)
  - `IsCompact (connectedComponent (NamelessShapes.Challenge.cls w))` (named `hK`)

**Lean theorem** `NamelessShapes.Reflections.nine_attained` (file `NamelessShapes/MirrorDimensionFour.lean`):

```lean
theorem NamelessShapes.Reflections.nine_attained :
  NamelessShapes.Challenge.IsPolytope NamelessShapes.Reflections.triTri ∧
    Fintype.card (Fin 3 × Fin 3) = 9 ∧
      NamelessShapes.Remarks.ProjectivelyUnique NamelessShapes.Reflections.triTri ∧
        Nat.card (NamelessShapes.Challenge.ShapeSpace NamelessShapes.Reflections.triTri) = 1 ∧
          ∃ (T : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ),
            NamelessShapes.Challenge.IsAffineReflection T ∧
              ⇑T '' Set.range NamelessShapes.Reflections.triTri = Set.range NamelessShapes.Reflections.triTri
```

```text
'NamelessShapes.Reflections.nine_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Remarks.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-projectivelyunique), [`NamelessShapes.Reflections.triTri`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-tritri).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The introduction prints this theorem too, without a number and in the same words ("mirrors").
- Reader: `mirror_compact_four` SAME as the first two sentences, `nine_attained` SAME as the last one.
- "Projectively unique" is stated in both senses of the paper: each isomorphism of the face lattice to that of a polytope comes from a projective map, and the shape space with names has one point.
- `triTri` is the product of the triangle `(0,0), (1,0), (0,1)` with itself. All triangles are affinely equivalent.
- The Lean proof is not the printed one: it uses escaping paths of the slack matrix (`Library/MirrorCompact/`), and the paper uses the section with the mirror, the theorem of Steinitz and cohomology with compact support.

### 8.10, corollary

**Informal statement** (printed text):

> Let a finite group $G\subset O(4)$ act by basic maps, faithfully or not, on a non-empty compact basic set $S$, and let $N\ge9$. There are a $4$-polytope $P$ with more than $N$ vertices and $s$, $\Theta$, $W$ with the properties (i) and (ii) of Theorem D if and only if (1.1) holds.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.compact_condition_four` (file `NamelessShapes/MirrorDimensionFour.lean`):

```lean
theorem NamelessShapes.Reflections.compact_condition_four (G : Type) [Group G] [Finite G]
  (ρ : G →* NamelessShapes.Challenge.O 4) (hρ : Function.Injective ⇑ρ) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hb : NamelessShapes.Challenge.ActsByBasicMaps G S) (hK : IsCompact S) (N : ℕ) (hN : 9 ≤ N) :
  (∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) ↔
    ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
      NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v),
      N < Fintype.card V ∧ NamelessShapes.Challenge.IsPolytope v ∧ NamelessShapes.Challenge.IsEquivariant ρ v s Θ W
```

```text
'NamelessShapes.Reflections.compact_condition_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Function.Injective ⇑ρ` (named `hρ`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hb`)
  - `IsCompact S` (named `hK`)
  - `9 ≤ N` (named `hN`)

**Lean theorem** `NamelessShapes.Reflections.no_reflection_four` (file `NamelessShapes/MirrorDimensionFour.lean`):

```lean
theorem NamelessShapes.Reflections.no_reflection_four {G : Type} [Group G] (ρ : G →* NamelessShapes.Challenge.O 4) {S : Type}
  [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v)
  (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (hN : 9 < Fintype.card V) (g : G)
  (hg : NamelessShapes.Challenge.IsReflection (ρ g)) (y : S) : g • y ≠ y
```

```text
'NamelessShapes.Reflections.no_reflection_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CompactSpace S` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `9 < Fintype.card V` (named `hN`)
  - `NamelessShapes.Challenge.IsReflection (ρ g)` (named `hg`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `compact_condition_four` SAME. The left side of the equivalence is (1.1). The action need not be faithful, so there is no hypothesis on it.
- Reader: `no_reflection_four` STRONGER than the "only if" half: `S` is any compact space, `G` need not be finite, and the homomorphism to `O(4)` need not be injective.

### 8.11, theorem

**Informal statement** (printed text):

> Let $d\ge5$, let $S$ be a non-empty basic set, let $\rho\in O(d)$ be a reflection, and let $N$ be a natural number. There are a $d$-polytope $P$ with more than $N$ vertices whose automorphisms are exactly $1$ and one element $s\ne1$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$ and realizations $W(y)$ in the class $\Theta^{-1}(y)$, continuous in $y\in S$, such that $$\rho(W(y)_a)=W(y)_{s(a)}\qquad\text{for all }y\in S\text{ and all names }a.$$ In particular $s$ fixes each class in $\mathcal M(P)$. For $d=4$, compact $S$ and $N\ge9$ there are no such $P$, $s$, $\Theta$ and $W$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.mirror_fixes_shapes` (file `NamelessShapes/MirrorFixesShapes.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_fixes_shapes (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty) (r : NamelessShapes.Challenge.O d)
  (hr : NamelessShapes.Challenge.IsReflection r) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        s ≠ 1 ∧
          (∀ (σ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
            Continuous W ∧
              (∀ (y : ↑S), NamelessShapes.Challenge.cls (W y) = Θ.symm y) ∧
                (∀ (y : ↑S) (a : V),
                    r (NamelessShapes.Challenge.point (↑(W y) a)) = NamelessShapes.Challenge.point (↑(W y) (s a))) ∧
                  ∀ (w w' : NamelessShapes.Challenge.Realization v),
                    NamelessShapes.Challenge.IsRenamed s w w' →
                      NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w
```

```text
'NamelessShapes.Reflections.mirror_fixes_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `5 ≤ d` (named `hd`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `NamelessShapes.Challenge.IsReflection r` (named `hr`)

**Lean theorem** `NamelessShapes.Reflections.mirror_fixes_shapes_not_four` (file `NamelessShapes/MirrorFixesShapes.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_fixes_shapes_not_four (S : Type) [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  (N : ℕ) (hN : 9 ≤ N) :
  ¬∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : Equiv.Perm V) (r : NamelessShapes.Challenge.O 4) (x_1 :
      NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v),
      N < Fintype.card V ∧
        NamelessShapes.Challenge.IsPolytope v ∧
          NamelessShapes.Challenge.IsReflection r ∧
            ∀ (y : S) (a : V),
              r (NamelessShapes.Challenge.point (↑(W y) a)) = NamelessShapes.Challenge.point (↑(W y) (s a))
```

```text
'NamelessShapes.Reflections.mirror_fixes_shapes_not_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CompactSpace S` (instance)
  - `Nonempty S` (instance)
  - `9 ≤ N` (named `hN`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `mirror_fixes_shapes` SAME as the theorem without its last sentence. The last clause says that `s` fixes each class.
- Reader: `mirror_fixes_shapes_not_four` STRONGER than the last sentence: `S` is any non-empty compact space, and nothing is assumed on the automorphisms, on the classes of the `W(y)` or on the continuity of `W`.
- The proof is the printed one with another family `F(y)`: the paper moves some vertices of a cyclic polytope, and the file takes wedges over a polygon. The steps on the wedge are in `MirrorWedge.lean`.

### 8.12, corollary

**Informal statement** (printed text):

> Let $d\ge5$, let $\rho\in O(d)$ be a reflection, and let $N$ be a natural number.
>
> (a) Let the group $\{1,\rho\}$ act trivially on a non-empty basic set $S$. There are a $d$-polytope $P$ with more than $N$ vertices and $s$, $\Theta$, $W$ with the properties (i) and (ii) of Theorem D, although (1.1) does not hold.
>
> (b) There is a projectively unique $d$-polytope with more than $N$ vertices that has exactly two automorphisms and that $\rho$ maps to itself.
>
> A projectively unique $4$-polytope that an affine reflection maps to itself has at most nine vertices.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.mirror_trivial_action` (file `NamelessShapes/MirrorFixesShapes.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_trivial_action (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ))
  (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty) (N : ℕ) [MulAction ℤˣ ↑S]
  (ht : ∀ (g : ℤˣ) (y : ↑S), g • y = y) (ρ : ℤˣ →* NamelessShapes.Challenge.O d)
  (hρ : NamelessShapes.Challenge.IsReflection (ρ (-1))) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W : ↑S → NamelessShapes.Challenge.Realization v),
    N < Fintype.card V ∧ NamelessShapes.Challenge.IsPolytope v ∧ NamelessShapes.Challenge.IsEquivariant ρ v s Θ W
```

```text
'NamelessShapes.Reflections.mirror_trivial_action' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `5 ≤ d` (named `hd`)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `∀ (g : ℤˣ) (y : ↑S), g • y = y` (named `ht`)
  - `NamelessShapes.Challenge.IsReflection (ρ (-1))` (named `hρ`)

**Lean theorem** `NamelessShapes.Reflections.mirror_unique` (file `NamelessShapes/MirrorFixesShapes.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_unique (d : ℕ) (hd : 5 ≤ d) (r : NamelessShapes.Challenge.O d)
  (hr : NamelessShapes.Challenge.IsReflection r) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        NamelessShapes.Remarks.ProjectivelyUnique v ∧
          Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1 ∧
            s ≠ 1 ∧
              (∀ (σ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧
                ∀ (a : V), r (NamelessShapes.Challenge.point (v a)) = NamelessShapes.Challenge.point (v (s a))
```

```text
'NamelessShapes.Reflections.mirror_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `5 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsReflection r` (named `hr`)

**Lean theorem** `NamelessShapes.Reflections.mirror_unique_four` (file `NamelessShapes/MirrorFixesShapes.lean`):

```lean
theorem NamelessShapes.Reflections.mirror_unique_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (hu : NamelessShapes.Remarks.ProjectivelyUnique v)
  (T : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T)
  (hs : ⇑T '' Set.range v = Set.range v) : Fintype.card V ≤ 9
```

```text
'NamelessShapes.Reflections.mirror_unique_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Remarks.ProjectivelyUnique v` (named `hu`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `⇑T '' Set.range v = Set.range v` (named `hs`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Remarks.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-projectivelyunique), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: all three SAME, as (a), (b) and the last sentence.
- (a): the group `{1, ρ}` is written as `ℤˣ = {1, -1}` with a homomorphism to `O(d)` that takes `-1` to the reflection. That (1.1) does not hold is no clause of its own: the action is trivial and `S` is not empty, so the reflection fixes a point.
- In the last sentence the affine reflection may be oblique. "Maps the polytope to itself" is stated for the set of the vertices.

### 8.13, theorem

**Informal statement** (printed text):

> Let $P$ be a $d$-polytope, $d\ge1$, let $T$ be an affine reflection that takes the set of vertices of a realization $w$ of $P$ onto itself, and let $s\in\operatorname{Aut}(P)$ be the automorphism with $T(w_a)=w_{s(a)}$. Then (i) or (ii) of Theorem 8.1 holds for $s$, or there is a homeomorphism $c$ from $\mathbb R$ onto a closed subset of $\mathcal M(P)$ with $$c(0)=[w],\qquad s\,c(t)=c(-t)\quad\text{for all }t\in\mathbb R .$$

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.reversed_line` (file `NamelessShapes/ReversedLine.lean`):

```lean
theorem NamelessShapes.Reflections.reversed_line (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v)
  (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T)
  (hs : ⇑T '' Set.range ↑w = Set.range ↑w) :
  ∃! s : Equiv.Perm V,
    (∀ (a : V), T (↑w a) = ↑w (s a)) ∧
      s ∈ NamelessShapes.Challenge.Aut v ∧
        (NamelessShapes.Reflections.IsExchange v s ∨
          ∃ (c : ℝ → NamelessShapes.Challenge.ShapeSpace v),
            Topology.IsClosedEmbedding c ∧
              c 0 = NamelessShapes.Challenge.cls w ∧
                ∀ (t : ℝ) (x x' : NamelessShapes.Challenge.Realization v),
                  NamelessShapes.Challenge.cls x = c t →
                    NamelessShapes.Challenge.IsRenamed s x x' → NamelessShapes.Challenge.cls x' = c (-t))
```

```text
'NamelessShapes.Reflections.reversed_line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `⇑T '' Set.range ↑w = Set.range ↑w` (named `hs`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Reflections.IsExchange`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-isexchange), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. `IsExchange v s` is "(i) or (ii) of Theorem 8.1", and a homeomorphism onto a closed subset is `Topology.IsClosedEmbedding`. `x` and `x'` are realizations with `[x] = c(t)` and `x' = s x`, so the last clause is `s c(t) = c(-t)`.
- Lean also states that `s` is the only permutation with `T(w_a) = w_(s(a))` and that it is an automorphism. `d ≥ 1` is no hypothesis, because it follows from the existence of `T`.
- The Lean proof is not the printed one: it moves slack matrices and gives one closed embedding of the product of the set of the fixed classes and `ℝ` (`PT4.Fl.nTop`); the paper uses the ratios of cycles.

### 8.14, corollary

**Informal statement** (printed text):

> Let a finite group $G\subset O(d)$ act on $S$, let a reflection $g\in G$ fix a point $y$ of $S$, and let $P$, $s$, $\Theta$, $W$ have the properties (i) and (ii) of Theorem D. Then (i) or (ii) of Theorem 8.1 holds for $s(g)$, or there is a homeomorphism $c$ from $\mathbb R$ onto a closed subset of $S$ with $c(0)=y$ and $g\,c(t)=c(-t)$ for all $t$. In the last case $y$ is the only point of $c(\mathbb R)$ that $g$ fixes.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.reversed_line_equivariant` (file `NamelessShapes/ReversedLine.lean`):

```lean
theorem NamelessShapes.Reflections.reversed_line_equivariant {G : Type} [Group G] {d : ℕ}
  (ρ : G →* NamelessShapes.Challenge.O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V]
  (v : V → Fin d → ℝ) (hv : PU6.IsPolytope v) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v)
  (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (g : G) (hg : NamelessShapes.Challenge.IsReflection (ρ g))
  (y : S) (hy : g • y = y) :
  NamelessShapes.Reflections.IsExchange v ↑(s g) ∨
    ∃ (c : ℝ → S),
      Topology.IsClosedEmbedding c ∧ c 0 = y ∧ (∀ (t : ℝ), g • c t = c (-t)) ∧ ∀ (t : ℝ), g • c t = c t → c t = y
```

```text
'NamelessShapes.Reflections.reversed_line_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Challenge.IsReflection (ρ g)` (named `hg`)
  - `g • y = y` (named `hy`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Reflections.IsExchange`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-isexchange).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The hypotheses are more general: `S` is any topological space, `G` need not be finite, and `ρ` need not be injective. The last clause is the sentence on the only fixed point.

### 8.15, corollary

**Informal statement** (printed text):

> Let $n\ge3$, let a finite group $G$ act on a compact space $S$, and let $\theta\colon G\to\mathrm{Dih}(n)$ be a homomorphism. Let $P$ be a $4$-polytope with more than nine vertices, $s\colon G\to\operatorname{Aut}(P)$ an isomorphism and $\Theta\colon\mathcal M(P)\to S$ a homeomorphism with $\Theta(s(g)c)=g\,\Theta(c)$. Let $e=(e_k)_{k\in\mathbb Z/n}$ be a list of vertices of $P$ with $s(g)e_k=e_{\theta(g)k}$ that in every realization $w$ is a marked face with the shape $p(\Theta[w])$, for convex $n$-gons $p(y)$, $y\in S$, with the vertices $p(y)_k$ in cyclic order.
>
> Exactly two facets $A$ and $B$ of $P$ contain $e$. Let $\chi(g)=-1$ if $s(g)$ exchanges $A$ and $B$, and $\chi(g)=1$ if not. Then $\chi\colon G\to\{1,-1\}$ is a homomorphism, $(\theta,\chi)$ is injective, and for each $g\ne1$ that fixes a point of $S$
>
> (a) $\theta(g)\ne1$, and
>
> (b) if $\theta(g)$ is a reflection of the $n$-gon, then $\chi(g)=-1$.
>
> In particular, an automorphism other than $1$ that fixes a class moves some vertex of the marked polygon.

**Status:** proved.

**Lean theorem** `NamelessShapes.KeptPolygon.kept_polygon` (file `NamelessShapes/KeptPolygon.lean`):

```lean
theorem NamelessShapes.KeptPolygon.kept_polygon {G : Type} [Group G] {S : Type} [TopologicalSpace S] [CompactSpace S]
  [MulAction G S] {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n) (p : S → ZMod n → Fin 2 → ℝ)
  (hF : ∀ (y : S), NamelessShapes.KeptPolygon.IsPolygon n (p y)) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (hV : 9 < Fintype.card V) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (heq :
    ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
        Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w))
  (e : ZMod n → V) (hth : ∀ (g : G) (k : ZMod n), ↑(s g) (e k) = e (((NamelessShapes.KeptPolygon.dact n) (th g)) k))
  (hm :
    ∀ (w : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsMarkedFace (p (Θ (NamelessShapes.Challenge.cls w))) (↑w) e) :
  ∃ (χ : G →* ℤˣ),
    (∃ (A : Set V) (B : Set V),
        A ≠ B ∧
          (∀ (F : Set V), NamelessShapes.Challenge.IsFacet v F ∧ Set.range e ⊆ F ↔ F = A ∨ F = B) ∧
            ∀ (g : G),
              χ g = 1 ∧ ⇑↑(s g) '' A = A ∧ ⇑↑(s g) '' B = B ∨ χ g = -1 ∧ ⇑↑(s g) '' A = B ∧ ⇑↑(s g) '' B = A) ∧
      (Function.Injective fun (g : G) ↦ (th g, χ g)) ∧
        ∀ (g : G), g ≠ 1 → ∀ (y : S), g • y = y → th g ≠ 1 ∧ ∀ (i : ZMod n), th g = DihedralGroup.sr i → χ g = -1
```

```text
'NamelessShapes.KeptPolygon.kept_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `CompactSpace S` (instance)
  - `3 ≤ n` (named `hn`)
  - `∀ (y : S), NamelessShapes.KeptPolygon.IsPolygon n (p y)` (named `hF`)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `9 < Fintype.card V` (named `hV`)
  - `∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' → Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)` (named `heq`)
  - `∀ (g : G) (k : ZMod n), ↑(s g) (e k) = e (((NamelessShapes.KeptPolygon.dact n) (th g)) k)` (named `hth`)
  - `∀ (w : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsMarkedFace (p (Θ (NamelessShapes.Challenge.cls w))) (↑w) e` (named `hm`)

**Definitions of the project:** [`NamelessShapes.KeptPolygon.IsPolygon`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-ispolygon), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.KeptPolygon.dact`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-dact), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. That `G` is finite follows from the isomorphism with `Aut(P)`, and that it acts by continuous maps follows from the equation for `Θ`, so neither is a hypothesis.
- `Dih(n)` is `DihedralGroup n` of Mathlib, and `dact` is its action on the names: `r i` is `k ↦ k + i`, and the reflection `sr i` is `k ↦ -k - i`.
- The last printed sentence has no clause of its own. It is the clause `th g ≠ 1`, because the vertices `e_k` are different and `n ≥ 3`.

### 8.16, theorem

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $n\ge3$, let a finite group $G$ act by basic maps on a non-empty basic set $S$, and let $\theta\colon G\to\mathrm{Dih}(n)$ be a homomorphism. For $y\in S$ let $p(y)$ be a convex $n$-gon in the plane with the vertices $p_k(y)$, $k\in\mathbb Z/n$, in cyclic order. Suppose that $y\mapsto(p_k(y))_{k\in\mathbb Z/n}$ is a basic map from $S$ to $\mathbb R^{2n}$ and that for all $g\in G$ and $y\in S$ a projective map takes $p(y)$ to $p(gy)$ and each vertex $p_k(y)$ to $p_{\theta(g)k}(gy)$. Consider the following two conditions.
>
> (a) For each $N$ there are a $4$-polytope $P$ with more than $N$ vertices, an isomorphism $s\colon G\to\operatorname{Aut}(P)$, a homeomorphism $\Theta\colon\mathcal M(P)\to S$ with $\Theta(s(g)c)=g\,\Theta(c)$, and a list $e=(e_k)_{k\in\mathbb Z/n}$ of vertices of $P$ with $s(g)e_k=e_{\theta(g)k}$, such that in every realization $w$ of $P$ the list $e$ is a marked face with the shape $p(\Theta([w]))$.
>
> (b) There is a homomorphism $\chi\colon G\to\{1,-1\}$ such that $(\theta,\chi)$ is injective and such that each $g\ne1$ that fixes a point of $S$ has the following two properties: $\theta(g)\ne1$; and if $\theta(g)$ is a reflection of the $n$-gon, then $\chi(g)=-1$.
>
> Then (b) implies (a). If $S$ is compact, the two conditions are equivalent, and it is enough to have (a) for one $N\ge9$.

**Status:** proved.

**Lean theorem** `NamelessShapes.KeptExact.kept_if` (file `NamelessShapes/KeptExact.lean`):

```lean
theorem NamelessShapes.KeptExact.kept_if {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)}
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (ne : S.Nonempty)
  (hG : NamelessShapes.Challenge.ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
  (p : ↑S → ZMod n → Fin 2 → ℝ)
  (hp : NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (q : ZMod n × Fin 2) ↦ p y q.1 q.2)
  (hF : ∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y))
  (eqv :
    ∀ (g : G) (y : ↑S),
      NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g)))
  (cd : NamelessShapes.KeptExact.Condition (↑S) th) (N : ℕ) : NamelessShapes.KeptExact.PreservedPolygon (↑S) th p N
```

```text
'NamelessShapes.KeptExact.kept_if' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hG`)
  - `3 ≤ n` (named `hn`)
  - `NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (q : ZMod n × Fin 2) ↦ p y q.1 q.2` (named `hp`)
  - `∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y)` (named `hF`)
  - `∀ (g : G) (y : ↑S), NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g))` (named `eqv`)
  - `NamelessShapes.KeptExact.Condition (↑S) th` (named `cd`)

**Lean theorem** `NamelessShapes.KeptExact.kept_iff` (file `NamelessShapes/KeptExact.lean`):

```lean
theorem NamelessShapes.KeptExact.kept_iff {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)}
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (ne : S.Nonempty) (cS : IsCompact S)
  (hG : NamelessShapes.Challenge.ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
  (p : ↑S → ZMod n → Fin 2 → ℝ)
  (hp : NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (q : ZMod n × Fin 2) ↦ p y q.1 q.2)
  (hF : ∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y))
  (eqv :
    ∀ (g : G) (y : ↑S),
      NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g))) :
  ((∀ (N : ℕ), NamelessShapes.KeptExact.PreservedPolygon (↑S) th p N) ↔ NamelessShapes.KeptExact.Condition (↑S) th) ∧
    ((∃ (N : ℕ), 9 ≤ N ∧ NamelessShapes.KeptExact.PreservedPolygon (↑S) th p N) ↔
      NamelessShapes.KeptExact.Condition (↑S) th)
```

```text
'NamelessShapes.KeptExact.kept_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `ne`)
  - `IsCompact S` (named `cS`)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hG`)
  - `3 ≤ n` (named `hn`)
  - `NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (q : ZMod n × Fin 2) ↦ p y q.1 q.2` (named `hp`)
  - `∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y)` (named `hF`)
  - `∀ (g : G) (y : ↑S), NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g))` (named `eqv`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.KeptPolygon.IsPolygon`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-ispolygon), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.KeptPolygon.dact`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-dact), [`NamelessShapes.KeptExact.Condition`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptexact-condition), [`NamelessShapes.KeptExact.PreservedPolygon`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptexact-preservedpolygon).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `kept_if` SAME, `kept_iff` SAME. `kept_if` is the clause "(b) implies (a)", for each `N` and for `S` compact or not; `kept_iff` has the two clauses for compact `S`.
- `PreservedPolygon S th p N` is condition (a) for one number `N`, and `Condition S th` is condition (b).
- `IsPolygon` and `dact` are those of Corollary 8.15: the points are the vertices of a convex polygon and each set `{k, k+1}` is an edge; the reflections of the `n`-gon are the elements `sr i`.
- The hypothesis `hS` is printed; the Lean proof does not use it.
- The Lean proof takes other weights than the print. The sentences after the proof (the exchange of the two facets and the example with two elements) have no theorem of their own.

### 8.17, lemma

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $p(y)$, $y\in S$, be as in Theorem 8.16. There are convex $n$-gons $q(y)$ with the vertices $q_k(y)\in\mathbb R^2$, $k\in\mathbb Z/n$, whose coordinates are basic maps on $S$, such that $q(y)$ is projectively equivalent to $p(y)$, vertex by vertex, and
> $$
> q_{\theta(g)k}(gy)=t(\theta(g))\,q_k(y)\qquad(g\in G,\ k\in\mathbb Z/n,\ y\in S).
> $$

**Status:** proved.

**Lean theorem** `NamelessShapes.KeptExact.normal_form` (file `NamelessShapes/KeptLemmas.lean`):

```lean
theorem NamelessShapes.KeptExact.normal_form {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)}
  [MulAction G ↑S] (hG : NamelessShapes.Challenge.ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n)
  (th : G →* DihedralGroup n) (p : ↑S → ZMod n → Fin 2 → ℝ)
  (hp : NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (a : ZMod n × Fin 2) ↦ p y a.1 a.2)
  (hF : ∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y))
  (eqv :
    ∀ (g : G) (y : ↑S),
      NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g))) :
  ∃ (t : DihedralGroup n → ↥(Matrix.orthogonalGroup (Fin 2) ℝ)) (q : ↑S → ZMod n → Fin 2 → ℝ),
    (∀ (σ : DihedralGroup n) (k : ZMod n),
        (↑(t σ)).mulVec (NamelessShapes.KeptExact.regPoint n k) =
          NamelessShapes.KeptExact.regPoint n (((NamelessShapes.KeptPolygon.dact n) σ) k)) ∧
      (NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (a : ZMod n × Fin 2) ↦ q y a.1 a.2) ∧
        (∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (q y)) ∧
          (∀ (y : ↑S), NamelessShapes.Challenge.IsProjIso (p y) (q y) (Equiv.refl (ZMod n))) ∧
            ∀ (g : G) (k : ZMod n) (y : ↑S),
              q (g • y) (((NamelessShapes.KeptPolygon.dact n) (th g)) k) = (↑(t (th g))).mulVec (q y k)
```

```text
'NamelessShapes.KeptExact.normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hG`)
  - `3 ≤ n` (named `hn`)
  - `NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (a : ZMod n × Fin 2) ↦ p y a.1 a.2` (named `hp`)
  - `∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (p y)` (named `hF`)
  - `∀ (g : G) (y : ↑S), NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) ((NamelessShapes.KeptPolygon.dact n) (th g))` (named `eqv`)

**Definitions of the project:** [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.KeptPolygon.IsPolygon`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-ispolygon), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.KeptPolygon.dact`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-dact), [`NamelessShapes.KeptExact.regPoint`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptexact-regpoint).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `normal_form` STRONGER: `S` is any subset of `ℝ^ν` on which the group acts by basic maps; it need not be a basic set, and it can be empty. The rest agrees.
- `regPoint n k` is the point `u_k = (cos 2πk/n, sin 2πk/n)`, and `t` is the map `σ ↦ t(σ) ∈ O(2)` with `t(σ) u_k = u_(σk)`; both are defined in the text before the lemma.
- "As in Theorem 8.16" are the hypotheses `hG`, `hn`, `hp`, `hF`, `eqv`. That `S` is a basic set and not empty is not needed.
- `IsProjIso (p y) (q y) (Equiv.refl _)` says "projectively equivalent, vertex by vertex". All coordinates of `q` together are one basic map.

### 8.18, lemma

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> There is a $G$-carrier $X_y$ over $S$ with vertices $e_k$, $k\in\mathbb Z/n$, outside $V_0$ such that $ge_k=e_{\theta(g)k}$ and $(X_y)_{e_k}=(q_k(y),0,0)$, and with two facets $A$ and $B$ such that $A\cap B=\{e_k:k\in\mathbb Z/n\}$.

**Status:** proved.

**Lean theorem** `NamelessShapes.KeptExact.carrier_of_polygons` (file `NamelessShapes/KeptLemmas.lean`):

```lean
theorem NamelessShapes.KeptExact.carrier_of_polygons {G ν : Type} [Group G] [Finite G] {S : Set (ν → ℝ)} [MulAction G ↑S]
  {n : ℕ} [NeZero n] (hn : 3 ≤ n) (th : G →* DihedralGroup n) (ch : G →* ℤˣ)
  (hi : Function.Injective fun (g : G) ↦ (th g, ch g)) (q : ↑S → ZMod n → Fin 2 → ℝ)
  (hq : ∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (q y))
  (rq : ∀ (k : ZMod n) (i : Fin 2), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ q y k i)
  (eq :
    ∀ (g : G) (k : ZMod n) (y : ↑S),
      q (g • y) (((NamelessShapes.KeptPolygon.dact n) (th g)) k) =
        (NamelessShapes.KeptExact.turnM (th g)).mulVec (q y k)) :
  ∃ (V : Type) (x : Fintype V) (pm : G →* Equiv.Perm V) (X : ↑S → V → Fin 4 → ℝ) (V0 : Set V) (e : ZMod n → V) (A :
    Set V) (B : Set V),
    PL.N1.GCarrier (PL.N2.isoM (NamelessShapes.KeptExact.rho.comp (th.prod ch))) S pm X V0 ∧
      Function.Injective e ∧
        (∀ (k : ZMod n), e k ∉ V0) ∧
          (∀ (g : G) (k : ZMod n), (pm g) (e k) = e (((NamelessShapes.KeptPolygon.dact n) (th g)) k)) ∧
            (∀ (y : ↑S) (k : ZMod n), X y (e k) = ![q y k 0, q y k 1, 0, 0]) ∧
              (∀ (y : ↑S), NamelessShapes.Challenge.IsFacet (X y) A ∧ NamelessShapes.Challenge.IsFacet (X y) B) ∧
                A ∩ B = Set.range e
```

```text
'NamelessShapes.KeptExact.carrier_of_polygons' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `NeZero n` (instance)
  - `3 ≤ n` (named `hn`)
  - `Function.Injective fun (g : G) ↦ (th g, ch g)` (named `hi`)
  - `∀ (y : ↑S), NamelessShapes.KeptPolygon.IsPolygon n (q y)` (named `hq`)
  - `∀ (k : ZMod n) (i : Fin 2), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ q y k i` (named `rq`)
  - `∀ (g : G) (k : ZMod n) (y : ↑S), q (g • y) (((NamelessShapes.KeptPolygon.dact n) (th g)) k) = (NamelessShapes.KeptExact.turnM (th g)).mulVec (q y k)` (named `eq`)

**Lean theorem** `NamelessShapes.KeptExact.alpha_apply` (file `NamelessShapes/KeptLemmas.lean`):

```lean
theorem NamelessShapes.KeptExact.alpha_apply {n : ℕ} [NeZero n] (σ : DihedralGroup n) (e : ℤˣ) (x : Fin 2 → ℝ) (a b : ℝ) :
  (↑(NamelessShapes.KeptExact.rho (σ, e))).mulVec ![x 0, x 1, a, b] =
    ![(NamelessShapes.KeptExact.turnM σ).mulVec x 0, (NamelessShapes.KeptExact.turnM σ).mulVec x 1,
      if e = 1 then a else b, if e = 1 then b else a]
```

```text
'NamelessShapes.KeptExact.alpha_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NeZero n` (instance)

**Definitions of the project:** [`NamelessShapes.KeptPolygon.IsPolygon`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-ispolygon), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.KeptPolygon.dact`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptpolygon-dact), [`NamelessShapes.KeptExact.turnM`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptexact-turnm), [`PL.N1.GCarrier`](VERIFY-DEFINITIONS.md#def-pl-n1-gcarrier), [`PL.N2.isoM`](VERIFY-DEFINITIONS.md#def-pl-n2-isom), [`NamelessShapes.KeptExact.rho`](VERIFY-DEFINITIONS.md#def-namelessshapes-keptexact-rho), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `carrier_of_polygons` STRONGER: `S` is any subset of `ℝ^ν` with any action of the group, and of condition (b) only the clause that `(θ, χ)` is injective is used. `alpha_apply` SAME as the display before the lemma that defines `α(g)`.
- The polygons `q(y)` are those of the text at this place: convex, with regular coordinates and with the equation of Lemma 8.17. `GCarrier` is the word "G-carrier", with the clauses (P1) to (P3) and (G1) to (G4), as in Lemma 3.4.
- The group acts on `ℝ⁴` by `α(g)`: `alpha_apply` writes out `rho (θ(g), χ(g))`, which is `t(θ(g))` on the first two coordinates and keeps or exchanges the last two. `turnM σ` is the matrix of `t(σ)` (`turnM_u`, `turnM_orth`).
- Of condition (b) only the clause that `(θ, χ)` is injective is needed here. That no reflection of the group fixes a point of `S` is `kept_nofix` in `KeptCarrier.lean`.
- `S` is any set of points on which the coordinates of `q` are regular; the text has a closed set there.

### 8.19, theorem

**Informal statement** (printed text):

Printed text (from a longer edition that is not public; the paper does not have this statement):

> Let $P$ be a $d$-polytope, $d\ge1$, and let $s\in\operatorname{Aut}(P)$ be the automorphism by which an affine reflection permutes the vertices of some realization of $P$. Suppose that neither (i) nor (ii) of Theorem 8.1 holds for $s$. Let $\mathcal M(P)^s$ be the set of the classes that $s$ fixes. There is a homeomorphism $F$ from $\mathcal M(P)^s\times\mathbb R$ onto a closed subset of $\mathcal M(P)$ with
> $$
> F(c,0)=c,\qquad s\,F(c,t)=F(c,-t)\qquad(c\in\mathcal M(P)^s,\ t\in\mathbb R).
> $$

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.reversed_lines_fixed` (file `NamelessShapes/ReversedLinesFixedShapes.lean`):

```lean
theorem NamelessShapes.Reflections.reversed_lines_fixed (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v)
  (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T) (s : Equiv.Perm V)
  (hs : ∀ (a : V), T (↑w a) = ↑w (s a)) (hE : ¬NamelessShapes.Reflections.IsExchange v s) :
  s ∈ NamelessShapes.Challenge.Aut v ∧
    ∃ (F : ↑(NamelessShapes.Reflections.FixedShapes v s) × ℝ → NamelessShapes.Challenge.ShapeSpace v),
      Topology.IsClosedEmbedding F ∧
        (∀ (c : ↑(NamelessShapes.Reflections.FixedShapes v s)), F (c, 0) = ↑c) ∧
          ∀ (c : ↑(NamelessShapes.Reflections.FixedShapes v s)) (t : ℝ)
            (x x' : NamelessShapes.Challenge.Realization v),
            NamelessShapes.Challenge.cls x = F (c, t) →
              NamelessShapes.Challenge.IsRenamed s x x' → NamelessShapes.Challenge.cls x' = F (c, -t)
```

```text
'NamelessShapes.Reflections.reversed_lines_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `∀ (a : V), T (↑w a) = ↑w (s a)` (named `hs`)
  - `¬NamelessShapes.Reflections.IsExchange v s` (named `hE`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Reflections.IsExchange`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-isexchange), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Reflections.FixedShapes`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-fixedshapes), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `reversed_lines_fixed` SAME.
- The remark after the theorem has no Lean statement. It says that, for the map $F$ of the printed proof, the line $t\mapsto F([w],t)$ through the class of the given realization is the line $[w^{e^t}]$ of the proof of Theorem 8.13, up to the sign of $t$. The Lean theorem says that there is a map $F$ with the printed properties; it does not describe the map. The remark is not a part of the numbered statement.
- `w` is the realization and `T` the affine reflection of the first sentence. That `s` is an automorphism is a part of the conclusion. `IsExchange v s` is "(i) or (ii) of Theorem 8.1", as in Theorem 8.13.
- `FixedShapes v s` is the set of the classes that `s` fixes, with the topology of a subspace. A homeomorphism onto a closed subset is `Topology.IsClosedEmbedding`.
- `d ≥ 1` is no hypothesis: it follows, because there is an affine reflection.
- The last clause is "s F(c,t) = F(c,-t)": if `x` is a realization with the class `F (c, t)` and `x'` is `x` with the names changed by `s`, then the class of `x'` is `F (c, -t)`.

### text after Theorem E: the two alternatives are polar

**Informal statement** (printed text):

> The two alternatives are polar to each other: a facet of $P$ is a vertex of the polar polytope.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.alternatives_polar` (file `NamelessShapes/PolarAlternatives.lean`):

```lean
theorem NamelessShapes.Remarks.alternatives_polar {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) {p : Fin d → ℝ}
  {u : { A : Set V // NamelessShapes.Challenge.IsFacet v A } → Fin d → ℝ} (hu : NamelessShapes.Remarks.IsPolar v p u)
  (s : ↥(NamelessShapes.Challenge.Aut v)) :
  ∃! t : Equiv.Perm { A : Set V // NamelessShapes.Challenge.IsFacet v A },
    (∀ (A : { A : Set V // NamelessShapes.Challenge.IsFacet v A }), ↑(t A) = ⇑↑s '' ↑A) ∧
      t ∈ NamelessShapes.Challenge.Aut u ∧
        (NamelessShapes.Remarks.FacetCase v ↑s ↔ NamelessShapes.Remarks.VertexCase u t) ∧
          (NamelessShapes.Remarks.VertexCase v ↑s ↔ NamelessShapes.Remarks.FacetCase u t)
```

```text
'NamelessShapes.Remarks.alternatives_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Remarks.IsPolar v p u` (named `hu`)

**Lean theorem** `NamelessShapes.Remarks.polar_exists` (file `NamelessShapes/PolarAlternatives.lean`):

```lean
theorem NamelessShapes.Remarks.polar_exists {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) {p : Fin d → ℝ} (hp : p ∈ interior ((convexHull ℝ) (Set.range v))) :
  ∃! u : { A : Set V // NamelessShapes.Challenge.IsFacet v A } → Fin d → ℝ, NamelessShapes.Remarks.IsPolar v p u
```

```text
'NamelessShapes.Remarks.polar_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `p ∈ interior ((convexHull ℝ) (Set.range v))` (named `hp`)

**Lean theorem** `NamelessShapes.Remarks.polar_polytope` (file `NamelessShapes/PolarAlternatives.lean`):

```lean
theorem NamelessShapes.Remarks.polar_polytope {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) {p : Fin d → ℝ}
  {u : { A : Set V // NamelessShapes.Challenge.IsFacet v A } → Fin d → ℝ}
  (hu : NamelessShapes.Remarks.IsPolar v p u) :
  NamelessShapes.Challenge.IsPolytope u ∧
    (convexHull ℝ) (Set.range u) =
        {y : Fin d → ℝ | ∀ x ∈ (convexHull ℝ) (Set.range v), ∑ k : Fin d, y k * (x k - p k) ≤ 1} ∧
      ∀ (F : Set { A : Set V // NamelessShapes.Challenge.IsFacet v A }),
        NamelessShapes.Challenge.IsFacet u F ↔
          ∃ (a : V), F = {A : { A : Set V // NamelessShapes.Challenge.IsFacet v A } | a ∈ ↑A}
```

```text
'NamelessShapes.Remarks.polar_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Remarks.IsPolar v p u` (named `hu`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet), [`NamelessShapes.Remarks.IsPolar`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-ispolar), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Remarks.FacetCase`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-facetcase), [`NamelessShapes.Remarks.VertexCase`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-vertexcase).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `alternatives_polar` STRONGER: it is for each automorphism `s`, not only for one that comes from a reflection. `polar_exists` and `polar_polytope` SAME.
- `FacetCase` is (i) and `VertexCase` is (ii). The polar polytope is taken with respect to an interior point `p`; the text names no point. The facets of `P` are the names of its vertices.

### text after Theorem E: the cross-polytope and the cube

**Informal statement** (printed text):

> The cross-polytope has the property (ii) for the reflections in the coordinate hyperplanes, and the cube has the property (i).

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.cross_polytope` (file `NamelessShapes/CubeAndCrossPolytope.lean`):

```lean
theorem NamelessShapes.Remarks.cross_polytope {V : Type} [Finite V] {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c)
  {w : V → Fin d → ℝ} (inj : Function.Injective w)
  (hR : Set.range w = {x : Fin d → ℝ | ∃ (i : Fin d), x = Pi.single i c ∨ x = Pi.single i (-c)}) :
  NamelessShapes.Challenge.IsPolytope w ∧
    ∀ (i : Fin d),
      NamelessShapes.Challenge.IsAffineReflection (NamelessShapes.Remarks.mirrorMap i).toAffineMap ∧
        ∃ (s : Equiv.Perm V),
          (∀ (a : V), (NamelessShapes.Remarks.mirrorMap i) (w a) = w (s a)) ∧
            s ∈ NamelessShapes.Challenge.Aut w ∧ NamelessShapes.Remarks.VertexCase w s
```

```text
'NamelessShapes.Remarks.cross_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `1 ≤ d` (named `hd`)
  - `0 < c` (named `c0`)
  - `Function.Injective w` (named `inj`)
  - `Set.range w = {x : Fin d → ℝ | ∃ (i : Fin d), x = Pi.single i c ∨ x = Pi.single i (-c)}` (named `hR`)

**Lean theorem** `NamelessShapes.Remarks.cube` (file `NamelessShapes/CubeAndCrossPolytope.lean`):

```lean
theorem NamelessShapes.Remarks.cube {V : Type} [Finite V] {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c) {w : V → Fin d → ℝ}
  (inj : Function.Injective w) (hR : Set.range w = {x : Fin d → ℝ | ∀ (i : Fin d), x i = c ∨ x i = -c}) :
  NamelessShapes.Challenge.IsPolytope w ∧
    ∀ (i : Fin d),
      NamelessShapes.Challenge.IsAffineReflection (NamelessShapes.Remarks.mirrorMap i).toAffineMap ∧
        ∃ (s : Equiv.Perm V),
          (∀ (a : V), (NamelessShapes.Remarks.mirrorMap i) (w a) = w (s a)) ∧
            s ∈ NamelessShapes.Challenge.Aut w ∧ NamelessShapes.Remarks.FacetCase w s
```

```text
'NamelessShapes.Remarks.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `1 ≤ d` (named `hd`)
  - `0 < c` (named `c0`)
  - `Function.Injective w` (named `inj`)
  - `Set.range w = {x : Fin d → ℝ | ∀ (i : Fin d), x i = c ∨ x i = -c}` (named `hR`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Remarks.mirrorMap`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-mirrormap), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Remarks.VertexCase`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-vertexcase), [`NamelessShapes.Remarks.FacetCase`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-facetcase).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME, both theorems, for each `d ≥ 1`. The vertices are `±c e_i` and `(±c, …, ±c)` with `c > 0`, and `mirrorMap i` is the reflection in the hyperplane `x_i = 0`.

### text after Corollary 1.3

**Informal statement** (printed text):

> For $k=1$ this gives projectively unique polytopes. For example, let $G$ be the group of the $12$ rotations of a regular tetrahedron, acting on $\mathbb R^3\times\mathbb R$. There are infinitely many projectively unique $4$-polytopes whose automorphisms are exactly these $12$ maps.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.tetrahedral_infinitely_many` (file `NamelessShapes/RemarkTetrahedral.lean`):

```lean
theorem NamelessShapes.Remarks.tetrahedral_infinitely_many :
  Nat.card ↥NamelessShapes.Remarks.tetRot = 12 ∧
    ∃ (V : ℕ → Type) (x : (n : ℕ) → Fintype (V n)) (v : (n : ℕ) → V n → Fin 4 → ℝ),
      (∀ (n : ℕ), NamelessShapes.Remarks.IsTetrahedral (v n)) ∧
        ∀ (m n : ℕ), m ≠ n → ∀ (σ : V m ≃ V n), ¬NamelessShapes.Challenge.IsCombIso (v m) (v n) σ
```

```text
'NamelessShapes.Remarks.tetrahedral_infinitely_many' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.tetRot_card` (file `NamelessShapes/RemarkTetrahedral.lean`):

```lean
theorem NamelessShapes.Remarks.tetRot_card : Nat.card ↥NamelessShapes.Remarks.tetRot = 12
```

```text
'NamelessShapes.Remarks.tetRot_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.unique_of_card_one` (file `NamelessShapes/RemarkTetrahedral.lean`):

```lean
theorem NamelessShapes.Remarks.unique_of_card_one {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (h : Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1) :
  NamelessShapes.Remarks.ProjectivelyUnique v
```

```text
'NamelessShapes.Remarks.unique_of_card_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1` (named `h`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Remarks.tetRot`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-tetrot), [`NamelessShapes.Remarks.IsTetrahedral`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-istetrahedral), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Remarks.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `unique_of_card_one`: a polytope with one projective class with names is projectively unique. That such polytopes exist is Corollary 1.3 with `k = 1`.
- `tetRot` is the group `G` as a subgroup of `O(4)`, and `tetRot_card` says that it has `12` elements.
- "Infinitely many" is a sequence of polytopes, no two of them with isomorphic face lattices. "Exactly these `12` maps" is meant for one realization: each map of `G` permutes its vertices, and each automorphism comes from exactly one map of `G`.

### text after Corollary 1.3: infinitely many for each group

**Informal statement** (printed text):

> So for groups without reflections Corollary 1.3 adds to [CLS21, Corollary 1.2] that the polytopes can be chosen projectively unique, with as many vertices as we want.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.infinitely_many` (file `NamelessShapes/InfinitelyManyForEachGroup.lean`):

```lean
theorem NamelessShapes.Remarks.infinitely_many {d : ℕ} (hd : 4 ≤ d) (G : Subgroup (NamelessShapes.Challenge.O d)) [Finite ↥G]
  (hG : ∀ g ∈ G, ¬NamelessShapes.Challenge.IsReflection g) :
  ∃ (V : ℕ → Type) (x : (n : ℕ) → Fintype (V n)) (v : (n : ℕ) → V n → Fin d → ℝ),
    (∀ (n : ℕ), NamelessShapes.Remarks.IsUniqueWithGroup G (v n)) ∧
      ∀ (m n : ℕ), m ≠ n → ∀ (σ : V m ≃ V n), ¬NamelessShapes.Challenge.IsCombIso (v m) (v n) σ
```

```text
'NamelessShapes.Remarks.infinitely_many' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite ↥G` (instance)
  - `∀ g ∈ G, ¬NamelessShapes.Challenge.IsReflection g` (named `hG`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Remarks.IsUniqueWithGroup`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-isuniquewithgroup), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: STRONGER: the isometries in `G` induce the automorphisms, and `G` is the group of all affine symmetries. "Infinitely many" is a sequence of polytopes, no two of them with isomorphic face lattices.
- "With as many vertices as we want" is the theorem `many` in the same file: for each `N` there is such a polytope with more than `N` vertices. The comparison with the cited corollary is not a mathematical claim. `ProjectivelyUnique` is defined in the entry before.

### text after Corollary 6.3 (sets of zeros, the circle)

**Informal statement** (printed text):

> So the loci of symmetric shapes can be prescribed. Let $Z\subseteq X$ be the set of zeros of a polynomial $f$ with rational coefficients, where $X$ is a non-empty basic set. We add the inequality $f^2\ge0$. It holds everywhere, so it does not change $X$, but by Corollary 6.3 the symmetric classes are those over its zeros. This gives a $4$-polytope with two automorphisms and $\mathcal M_0(P)\cong X$, whose classes over $Z$ are the symmetric ones. With the inequalities $f_i^2\ge0$ for $k$ polynomials $f_1,\dots,f_k$ we prescribe $k$ loci at the same time, for each dimension $d\ge\max(4,k+1)$. For example, let $X$ be the circle $x_1^2+x_2^2=1$. Take $f=1$, or the product of the polynomials $(x_1-p_1)^2+(x_2-p_2)^2$ for three rational points $p$ of $X$, or $f=0$. Then there are $4$-polytopes with two automorphisms and $\mathcal M_0(P)\cong X$ for which, in this order, no class, exactly three classes, or all classes are symmetric.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.prescribed_zero_sets` (file `NamelessShapes/SymmetryLociAll.lean`):

```lean
theorem NamelessShapes.Reflections.prescribed_zero_sets (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (X : Set (Fin n → ℝ))
  (hX : NamelessShapes.Challenge.IsBasic X) (hn : X.Nonempty) (f : Fin k → MvPolynomial (Fin n) ℚ) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v)) (Φ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑X),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        ∀ (w : NamelessShapes.Challenge.Realization v) (u : Fin k → ℤˣ),
          NamelessShapes.Challenge.IsProjIso ↑w ↑w ↑(s u) ↔
            ∀ (j : Fin k), u j = -1 → (MvPolynomial.aeval ↑(Φ (NamelessShapes.Challenge.cls₀ w))) (f j) = 0
```

```text
'NamelessShapes.Reflections.prescribed_zero_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `max 4 (k + 1) ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsBasic X` (named `hX`)
  - `X.Nonempty` (named `hn`)

**Lean theorem** `NamelessShapes.Reflections.prescribed_zero_set` (file `NamelessShapes/SymmetryLociAll.lean`):

```lean
theorem NamelessShapes.Reflections.prescribed_zero_set (d n : ℕ) (hd : 4 ≤ d) (X : Set (Fin n → ℝ))
  (hX : NamelessShapes.Challenge.IsBasic X) (hn : X.Nonempty) (f : MvPolynomial (Fin n) ℚ) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (Φ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑X),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nat.card ↥(NamelessShapes.Challenge.Aut v) = 2 ∧
          ∀ (c : NamelessShapes.Challenge.ShapeSpace₀ v),
            c ∈ NamelessShapes.Reflections.symmetricClasses v ↔ (MvPolynomial.aeval ↑(Φ c)) f = 0
```

```text
'NamelessShapes.Reflections.prescribed_zero_set' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsBasic X` (named `hX`)
  - `X.Nonempty` (named `hn`)

**Lean theorem** `NamelessShapes.Reflections.circle_examples` (file `NamelessShapes/SymmetryLociAll.lean`):

```lean
theorem NamelessShapes.Reflections.circle_examples (d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
  (∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
      N < Fintype.card V ∧
        NamelessShapes.Challenge.IsPolytope v ∧
          Nat.card ↥(NamelessShapes.Challenge.Aut v) = 2 ∧
            Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑NamelessShapes.Reflections.planeCircle) ∧
              NamelessShapes.Reflections.symmetricClasses v = ∅) ∧
    (∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            Nat.card ↥(NamelessShapes.Challenge.Aut v) = 2 ∧
              Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑NamelessShapes.Reflections.planeCircle) ∧
                (NamelessShapes.Reflections.symmetricClasses v).ncard = 3) ∧
      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            Nat.card ↥(NamelessShapes.Challenge.Aut v) = 2 ∧
              Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑NamelessShapes.Reflections.planeCircle) ∧
                NamelessShapes.Reflections.symmetricClasses v = Set.univ
```

```text
'NamelessShapes.Reflections.circle_examples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Reflections.symmetricClasses`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-symmetricclasses), [`NamelessShapes.Reflections.planeCircle`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-planecircle).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `prescribed_zero_sets` SAME as the words "for each dimension `d ≥ max(4, k+1)`".
- Reader: `prescribed_zero_sets` SAME: `k` sets of zeros at the same time. `prescribed_zero_set` STRONGER: one polynomial, for each `d ≥ 4` and more than `N` vertices. `circle_examples` STRONGER in the same way: no class, exactly three classes, or all classes. It does not name the polynomials of the text; `prescribed_zero_set` gives them.

### sentence of the abstract: actions of finite groups

**Informal statement** (printed text):

> Every action of a finite group by polynomial maps with rational coefficients on one of the above solution sets is, up to homeomorphism, the action of the automorphism group of some polytope on its realization space.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.polynomial_action` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.polynomial_action {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] (S : Set (ν → ℝ))
  [MulAction G ↑S] (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty)
  (hG : NamelessShapes.Remarks.ActsByPolynomials G S) (d : ℕ) (hd : 4 ≤ d) (hGd : Nat.card G < d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
          NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
            Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)
```

```text
'NamelessShapes.Remarks.polynomial_action' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `S.Nonempty` (named `hn`)
  - `NamelessShapes.Remarks.ActsByPolynomials G S` (named `hG`)
  - `4 ≤ d` (named `hd`)
  - `Nat.card G < d` (named `hGd`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Remarks.ActsByPolynomials`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-actsbypolynomials), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `polynomial_action` STRONGER: one polytope for each `d ≥ 4` with `d > |G|` and each `N`.
- The Lean theorem says more: it holds for each `d ≥ 4` with `|G| < d` and for each `N`. The printed sentence says that one polytope exists.
- The "realization space" of the abstract is the shape space with names. "Is, up to homeomorphism, the action" is: there is a homeomorphism from the shape space with names to `S` that takes the action of the group of automorphisms to the action of `G`.

### text after Theorem A

**Informal statement** (printed text):

> If $\dim\mathcal K\le3$, the polytope in (ii) can be taken of dimension $4$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.dimension_four` (file `NamelessShapes/DimensionFour.lean`):

```lean
theorem NamelessShapes.Remarks.dimension_four {ι : Type} [Fintype ι] (K L : Set (Finset ι))
  (hK : NamelessShapes.Challenge.IsComplex K) (hL : NamelessShapes.Challenge.IsComplex L) (hLK : L ⊆ K)
  (hne : NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L) (h3 : ∀ F ∈ K, F ∉ L → F.card ≤ 4)
  (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty
          (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ
            ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))
```

```text
'NamelessShapes.Remarks.dimension_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsComplex K` (named `hK`)
  - `NamelessShapes.Challenge.IsComplex L` (named `hL`)
  - `L ⊆ K` (named `hLK`)
  - `NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L` (named `hne`)
  - `∀ F ∈ K, F ∉ L → F.card ≤ 4` (named `h3`)

**Lean theorem** `NamelessShapes.Remarks.dimension_four_complex` (file `NamelessShapes/DimensionFour.lean`):

```lean
theorem NamelessShapes.Remarks.dimension_four_complex {ι : Type} [Fintype ι] (K L : Set (Finset ι))
  (hK : NamelessShapes.Challenge.IsComplex K) (hL : NamelessShapes.Challenge.IsComplex L) (hLK : L ⊆ K)
  (hne : NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L) (h3 : ∀ F ∈ K, F.card ≤ 3 + 1) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty
          (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ
            ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))
```

```text
'NamelessShapes.Remarks.dimension_four_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsComplex K` (named `hK`)
  - `NamelessShapes.Challenge.IsComplex L` (named `hL`)
  - `L ⊆ K` (named `hLK`)
  - `NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L` (named `hne`)
  - `∀ F ∈ K, F.card ≤ 3 + 1` (named `h3`)

**Lean theorem** `NamelessShapes.Remarks.dimension_four_space` (file `NamelessShapes/DimensionFour.lean`):

```lean
theorem NamelessShapes.Remarks.dimension_four_space (X : Type) [TopologicalSpace X] [Nonempty X]
  (hX :
    ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)) (L : Set (Finset ι)),
      NamelessShapes.Challenge.IsComplex K ∧
        NamelessShapes.Challenge.IsComplex L ∧
          L ⊆ K ∧ Nonempty (X ≃ₜ ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L)))
  (h3 : ∀ (f : (Fin 4 → ℝ) → X), ¬Topology.IsEmbedding f) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ X)
```

```text
'NamelessShapes.Remarks.dimension_four_space' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Nonempty X` (instance)
  - `∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)) (L : Set (Finset ι)), NamelessShapes.Challenge.IsComplex K ∧ NamelessShapes.Challenge.IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))` (named `hX`)
  - `∀ (f : (Fin 4 → ℝ) → X), ¬Topology.IsEmbedding f` (named `h3`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `dimension_four_complex` SAME as the sentence "If dim K ≤ 3, the polytope in (ii) can be taken of dimension 4". `dimension_four` STRONGER: only the simplices outside `L` need dimension at most `3`. `dimension_four_space` DIFFERENT: its hypothesis is on the space (no embedding of `ℝ⁴`), and the paper does not print this form.
- `dimension_four` reads the dimension on the space: each simplex of `K` that is not in `L` has at most `4` vertices. `K` itself can have a larger dimension. `dimension_four_complex` is the case of a complex `K` of dimension at most `3`.
- `dimension_four_space` is the form for a topological space `X`. Its hypothesis is that `ℝ⁴` has no embedding in `X`. For the spaces `|K| - |L|` this is the same as "dimension at most `3`"; the Lean statement does not contain this fact.
- The file has one more theorem, `dimension_four_shape`. The paper does not print it, so it is not listed.

### text after Theorem A: every closed surface

**Informal statement** (printed text):

> In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a $4$-polytope. The same holds for every closed surface, because closed surfaces can be triangulated by a theorem of Radó [Rad25, §3].

**Status:** proved relative to a cited hypothesis.

**Assumption of this entry** (from `CLAIMS.tsv`): closed surfaces can be triangulated: T. Radó, Über den Begriff der Riemannschen Fläche, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3; see also A. Hatcher, The Kirby torus trick for surfaces, arXiv:1312.3518v3; as the named hypothesis rado (SurfacesAreTriangulable)

**Lean theorem** `NamelessShapes.Remarks.closed_surface` (file `NamelessShapes/ClosedSurfaces.lean`):

```lean
theorem NamelessShapes.Remarks.closed_surface (rado : NamelessShapes.Remarks.SurfacesAreTriangulable) (X : Type)
  [TopologicalSpace X] (hX : NamelessShapes.Remarks.IsClosedSurface X) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ X)
```

```text
'NamelessShapes.Remarks.closed_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `rado : NamelessShapes.Remarks.SurfacesAreTriangulable`. Source: T. Radó, Über den Begriff der Riemannschen Fläche, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3.
- Conditions of the statement itself:
  - `NamelessShapes.Remarks.IsClosedSurface X` (named `hX`)

**Definitions of the project:** [`NamelessShapes.Remarks.SurfacesAreTriangulable`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-surfacesaretriangulable), [`NamelessShapes.Remarks.IsClosedSurface`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-isclosedsurface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `SurfacesAreTriangulable` SAME as the cited theorem that closed surfaces can be triangulated. It is a definition, used as a hypothesis, and not a theorem.
- Closed surfaces: `closed_surface` has the published theorem that closed surfaces can be triangulated as the named hypothesis `rado`: a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`. Source: T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3, which the paper cites here; see also A. Hatcher, *The Kirby torus trick for surfaces*, arXiv:1312.3518v3. It has no Lean proof here.
- Reader: `closed_surface` WEAKER than the sentence, only because of this hypothesis. The conclusion is at least the printed one: more than `N` vertices, and the surface can have more than one component.
- Finite graphs: `finite_graph` is the printed sentence for each finite graph with vertices `V`, edges `E` and end points `s e`, `t e` of the edge `e`. Loops, multiple edges, vertices without an edge and more than one component are allowed; "non-empty" means that `V` is not empty. The space of the graph is the quotient of the disjoint union of the vertices and one interval `[0,1]` for each edge, with the quotient topology. The number `N` is not in the print.
- `finite_graph_is_complex`: two new vertices on each edge make the graph a complex of dimension at most `1`. The rest is the case `n = 1`, `L` empty, `d = 4` of part (ii) of `theorem_A_full` (see Theorem A), in the form `dimension_four_complex` of the entry before.
- Reader: `finite_graph` STRONGER: loops and multiple edges are allowed, and the polytope has more than `N` vertices for each `N`. `finite_graph_is_complex` STRONGER: it is for all finite multigraphs; it has no printed statement of its own.

### text after Theorem A: every non-empty finite graph (loops and multiple edges allowed)

**Informal statement** (printed text):

> In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a $4$-polytope. The same holds for every closed surface, because closed surfaces can be triangulated by a theorem of Radó [Rad25, §3].

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.finite_graph` (file `NamelessShapes/FiniteGraphs.lean`):

```lean
theorem NamelessShapes.Remarks.finite_graph {V E : Type} [Fintype V] [Fintype E] [Nonempty V] (s t : E → V) (N : ℕ) :
  ∃ (V' : Type) (x : Fintype V') (v : V' → Fin 4 → ℝ),
    N < Fintype.card V' ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Remarks.GraphSpace s t)
```

```text
'NamelessShapes.Remarks.finite_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Nonempty V` (instance)

**Lean theorem** `NamelessShapes.Remarks.finite_graph_is_complex` (file `NamelessShapes/FiniteGraphs.lean`):

```lean
theorem NamelessShapes.Remarks.finite_graph_is_complex {V E : Type} [Fintype V] [Fintype E] (s t : E → V) :
  ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)),
    NamelessShapes.Challenge.IsComplex K ∧
      (∀ F ∈ K, F.card ≤ 1 + 1) ∧
        Nonempty (NamelessShapes.Remarks.GraphSpace s t ≃ₜ ↑(NamelessShapes.Challenge.space K))
```

```text
'NamelessShapes.Remarks.finite_graph_is_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Triangulation.theorem_A_full` (file `NamelessShapes/TheoremAWithoutHypothesis.lean`):

```lean
theorem NamelessShapes.Triangulation.theorem_A_full : NamelessShapes.Triangulation.Theorem_A_full
```

```text
'NamelessShapes.Triangulation.theorem_A_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.dimension_four_complex` (file `NamelessShapes/DimensionFour.lean`):

```lean
theorem NamelessShapes.Remarks.dimension_four_complex {ι : Type} [Fintype ι] (K L : Set (Finset ι))
  (hK : NamelessShapes.Challenge.IsComplex K) (hL : NamelessShapes.Challenge.IsComplex L) (hLK : L ⊆ K)
  (hne : NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L) (h3 : ∀ F ∈ K, F.card ≤ 3 + 1) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty
          (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ
            ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))
```

```text
'NamelessShapes.Remarks.dimension_four_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsComplex K` (named `hK`)
  - `NamelessShapes.Challenge.IsComplex L` (named `hL`)
  - `L ⊆ K` (named `hLK`)
  - `NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L` (named `hne`)
  - `∀ F ∈ K, F.card ≤ 3 + 1` (named `h3`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Remarks.GraphSpace`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-graphspace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Remarks.instTopologicalSpaceGraphSpace`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-insttopologicalspacegraphspace), [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Triangulation.Theorem_A_full`](VERIFY-DEFINITIONS.md#def-namelessshapes-triangulation-theorem-a-full).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `SurfacesAreTriangulable` SAME as the cited theorem that closed surfaces can be triangulated. It is a definition, used as a hypothesis, and not a theorem.
- Closed surfaces: `closed_surface` has the published theorem that closed surfaces can be triangulated as the named hypothesis `rado`: a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`. Source: T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3, which the paper cites here; see also A. Hatcher, *The Kirby torus trick for surfaces*, arXiv:1312.3518v3. It has no Lean proof here.
- Reader: `closed_surface` WEAKER than the sentence, only because of this hypothesis. The conclusion is at least the printed one: more than `N` vertices, and the surface can have more than one component.
- Finite graphs: `finite_graph` is the printed sentence for each finite graph with vertices `V`, edges `E` and end points `s e`, `t e` of the edge `e`. Loops, multiple edges, vertices without an edge and more than one component are allowed; "non-empty" means that `V` is not empty. The space of the graph is the quotient of the disjoint union of the vertices and one interval `[0,1]` for each edge, with the quotient topology. The number `N` is not in the print.
- `finite_graph_is_complex`: two new vertices on each edge make the graph a complex of dimension at most `1`. The rest is the case `n = 1`, `L` empty, `d = 4` of part (ii) of `theorem_A_full` (see Theorem A), in the form `dimension_four_complex` of the entry before.
- Reader: `finite_graph` STRONGER: loops and multiple edges are allowed, and the polytope has more than `N` vertices for each `N`. `finite_graph_is_complex` STRONGER: it is for all finite multigraphs; it has no printed statement of its own.

### caption of Figure 1

**Informal statement** (printed text):

> For the $4$-polytope that the proof of Theorem A gives for the star with three legs, the shape space with names is a star with six legs (left). The polytope has one automorphism other than the identity, written $-1$. It exchanges opposite legs, which are drawn in one line style, and fixes only the centre. Hence the shape space without names is a star with three legs (right). The open circles are not in the spaces. By Theorem B the space on the right is the shape space of no polytope with names.

**Status:** proved.

**Lean theorem** `NamelessShapes.Figure.figure_one` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.figure_one :
  (∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
        NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover),
        N < Fintype.card V ∧ NamelessShapes.Figure.IsProofPolytope v s Θ) ∧
    (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v))
        (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover),
        NamelessShapes.Figure.IsProofPolytope v s Θ →
          ∃ (Θ₆ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star 6) (Θ₃ :
            NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3),
            NamelessShapes.Figure.IsFigureOne v (↑(s (-1))) Θ₆ Θ₃) ∧
      ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
        NamelessShapes.Challenge.IsPolytope v →
          IsEmpty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star 3)
```

```text
'NamelessShapes.Figure.figure_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.figure_one_of_proof` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.figure_one_of_proof {V : Type} [Finite V] {v : V → Fin 4 → ℝ}
  {s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)}
  {Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover}
  (h : NamelessShapes.Figure.IsProofPolytope v s Θ) :
  ∃ (Θ₆ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star 6) (Θ₃ :
    NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3),
    NamelessShapes.Figure.IsFigureOne v (↑(s (-1))) Θ₆ Θ₃
```

```text
'NamelessShapes.Figure.figure_one_of_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Figure.IsProofPolytope v s Θ` (named `h`)

**Lean theorem** `NamelessShapes.Figure.proof_polytope` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.proof_polytope (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover),
    N < Fintype.card V ∧ NamelessShapes.Figure.IsProofPolytope v s Θ
```

```text
'NamelessShapes.Figure.proof_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.open_circles` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.open_circles {m : ℕ} (k : Fin m) (p : NamelessShapes.Challenge.Star m) :
  ¬Filter.Tendsto (fun (t : ↑(Set.Ico 0 1)) ↦ NamelessShapes.Figure.pt k t)
      (Filter.comap (fun (t : ↑(Set.Ico 0 1)) ↦ ↑t) (nhds 1)) (nhds p)
```

```text
'NamelessShapes.Figure.open_circles' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.drawing_opposite` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.drawing_opposite (p : NamelessShapes.Challenge.Star 6) :
  NamelessShapes.Figure.drawing (NamelessShapes.Figure.opposite p) = -NamelessShapes.Figure.drawing p
```

```text
'NamelessShapes.Figure.drawing_opposite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.graph_star` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.graph_star :
  Nonempty
    (↑(NamelessShapes.Challenge.space NamelessShapes.Figure.graph \
          NamelessShapes.Challenge.space NamelessShapes.Figure.ends) ≃ₜ
      NamelessShapes.Challenge.Star 3)
```

```text
'NamelessShapes.Figure.graph_star' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.cover_star` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.cover_star :
  ∃ (H : NamelessShapes.Challenge.Star 6 ≃ₜ ↑NamelessShapes.Figure.cover),
    ∀ (k : Fin 6) (t : ↑(Set.Ico 0 1)), H (NamelessShapes.Figure.pt k t) = NamelessShapes.Figure.leg k t
```

```text
'NamelessShapes.Figure.cover_star' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.cover_basic` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.cover_basic : NamelessShapes.Challenge.IsBasic NamelessShapes.Figure.cover
```

```text
'NamelessShapes.Figure.cover_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Figure.cover_orbits` (file `NamelessShapes/FigureOne.lean`):

```lean
theorem NamelessShapes.Figure.cover_orbits :
  ∃ (H : NamelessShapes.Challenge.OrbitSpace ℤˣ ↑NamelessShapes.Figure.cover ≃ₜ NamelessShapes.Figure.Tripod),
    ∀ (y : ↑NamelessShapes.Figure.cover),
      H (Quot.mk (fun (y y' : ↑NamelessShapes.Figure.cover) ↦ ∃ (g : ℤˣ), g • y = y') y) =
        NamelessShapes.Figure.proj y
```

```text
'NamelessShapes.Figure.cover_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Figure.cover`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-cover), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Figure.IsProofPolytope`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-isproofpolytope), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Figure.IsFigureOne`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-isfigureone), [`NamelessShapes.Figure.pt`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-pt), [`NamelessShapes.Figure.drawing`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-drawing), [`NamelessShapes.Figure.opposite`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-opposite), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Figure.graph`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-graph), [`NamelessShapes.Figure.ends`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-ends), [`NamelessShapes.Figure.leg`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-leg), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.OrbitSpace`](VERIFY.md#def-namelessshapes-challenge-orbitspace), [`NamelessShapes.Figure.signs`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-signs), [`NamelessShapes.Figure.Tripod`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-tripod), [`NamelessShapes.Figure.proj`](VERIFY-DEFINITIONS.md#def-namelessshapes-figure-proj).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `figure_one` has all mathematical sentences of the caption except the one on the open circles. "The polytope that the proof gives" is each polytope with the data of the proof (`IsProofPolytope`), because the proof makes choices; `proof_polytope` says that there are such polytopes with more than `N` vertices, for each `N`.
- `open_circles` says more than the caption: in a star with any number of legs no leg has a limit at its open end.
- `drawing_opposite` says that "opposite" agrees with the picture. It does not say that the drawing is an embedding.
- `graph_star`, `cover_star`, `cover_basic` and `cover_orbits` are the steps of the printed proofs for this star: the star is `|K| - |L|`, the set of the proof is a basic set and a star with six legs, and to forget the names is to divide by the sign of `z`.
- Sizes and line styles of the drawing have no Lean statement.

### caption of Figure 16

**Informal statement** (printed text):

> One-sided stretching of a pentagon that is symmetric with respect to the dotted line. The part below the line is stretched by the factor $\lambda$. The faces do not change. The edge $C$ is a crossing facet, and $A$, $s(A)$ are a plus and a minus facet. For $\lambda\to\infty$ the classes of the pentagons $w^\lambda$ leave each compact subset of the shape space with names.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.pentagon` (file `NamelessShapes/PentagonStretching.lean`):

```lean
theorem NamelessShapes.Remarks.pentagon :
  NamelessShapes.Challenge.IsPolytope (NamelessShapes.Remarks.pent 1) ∧
    (NamelessShapes.Challenge.IsAffineReflection NamelessShapes.Remarks.flip2.toAffineMap ∧
        (∀ (x : Fin 2 → ℝ), NamelessShapes.Remarks.flip2 x = x ↔ x 1 = 0) ∧
          (∀ (i : Fin 5),
              NamelessShapes.Remarks.flip2 (NamelessShapes.Remarks.pent 1 i) =
                NamelessShapes.Remarks.pent 1 (NamelessShapes.Remarks.swap5 i)) ∧
            NamelessShapes.Remarks.swap5 ∈ NamelessShapes.Challenge.Aut (NamelessShapes.Remarks.pent 1)) ∧
      (NamelessShapes.Challenge.IsFacet (NamelessShapes.Remarks.pent 1) {1, 2} ∧
          ∀ i ∈ {1, 2}, 0 < NamelessShapes.Remarks.pent 1 i 1) ∧
        (⇑NamelessShapes.Remarks.swap5 '' {1, 2} = {3, 4} ∧
            NamelessShapes.Challenge.IsFacet (NamelessShapes.Remarks.pent 1) {3, 4} ∧
              ∀ i ∈ {3, 4}, NamelessShapes.Remarks.pent 1 i 1 < 0) ∧
          (NamelessShapes.Challenge.IsFacet (NamelessShapes.Remarks.pent 1) {2, 3} ∧
              0 < NamelessShapes.Remarks.pent 1 2 1 ∧ NamelessShapes.Remarks.pent 1 3 1 < 0) ∧
            (∀ (l : ℝ) (i : Fin 5),
                NamelessShapes.Remarks.pent l i =
                  if 0 ≤ NamelessShapes.Remarks.pent 1 i 1 then NamelessShapes.Remarks.pent 1 i
                  else ![NamelessShapes.Remarks.pent 1 i 0, l * NamelessShapes.Remarks.pent 1 i 1]) ∧
              ∃ (W : ↑(Set.Ici 1) → NamelessShapes.Challenge.Realization (NamelessShapes.Remarks.pent 1)),
                (∀ (l : ↑(Set.Ici 1)), ↑(W l) = NamelessShapes.Remarks.pent ↑l) ∧
                  Continuous W ∧
                    ∀ (K : Set (NamelessShapes.Challenge.ShapeSpace (NamelessShapes.Remarks.pent 1))),
                      IsCompact K → ∃ (L : ℝ), ∀ (l : ↑(Set.Ici 1)), L ≤ ↑l → NamelessShapes.Challenge.cls (W l) ∉ K
```

```text
'NamelessShapes.Remarks.pentagon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Remarks.pent`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-pent), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Remarks.flip2`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-flip2), [`NamelessShapes.Remarks.swap5`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-swap5), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME. The points `pent 1` are the vertices in the drawing, `pent l` is `w^λ` with `λ = l`, and `swap5` is `s`. `A` is `{1, 2}`, `s(A)` is `{3, 4}` and `C` is `{2, 3}`.
- "The faces do not change" is the clause that each `pent l` with `l ≥ 1` is a realization of the pentagon with the same names.

### Section 1.3, first paragraph

**Informal statement** (printed text):

> Basic maps are defined in Section 2.2; polynomial maps with rational coefficients are examples.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.polynomial_isBasicMap` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.polynomial_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)}
  (hS : NamelessShapes.Challenge.IsBasic S) (p : μ → MvPolynomial ν ℚ) :
  NamelessShapes.Challenge.IsBasicMap fun (y : ↑S) (j : μ) ↦ (MvPolynomial.aeval ↑y) (p j)
```

```text
'NamelessShapes.Remarks.polynomial_isBasicMap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite ν` (instance)
  - `Finite μ` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- A map with polynomial components with rational coefficients on a basic set is a basic map.

### text after Theorem C

**Informal statement** (printed text):

> The action need not be faithful: with the trivial action on a point we get a polytope whose realizations are all projectively equivalent and whose group is $G$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.trivial_action_on_a_point` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.trivial_action_on_a_point (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G]
  (hG : ∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        Nonempty (G ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧
          (∀ (w w' : NamelessShapes.Challenge.Realization v),
              NamelessShapes.Challenge.IsProjIso (↑w) (↑w') (Equiv.refl V)) ∧
            NamelessShapes.Remarks.ProjectivelyUnique v
```

```text
'NamelessShapes.Remarks.trivial_action_on_a_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `4 ≤ d` (named `hd`)
  - `Finite G` (instance)
  - `∃ (ρ : G →* NamelessShapes.Challenge.O (d - 1)), Function.Injective ⇑ρ` (named `hG`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Remarks.ProjectivelyUnique`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-projectivelyunique).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The Lean theorem says more: it holds for each `N`, and the polytope is unique also for isomorphisms that change the names. `G` is as in Theorem C.

### Section 1.4, the stretching path

**Informal statement** (printed text):

> The conclusion of Theorem D can fail if a reflection in $G$ fixes a point $y$ of $S$. By part (ii) of that theorem the realization $W(y)$ would be symmetric with respect to a hyperplane. Such a polytope can be stretched on one side of the hyperplane. The resulting path in $\mathcal M(P)$ leaves every compact set, unless the face lattice satisfies one of the two conditions below.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.stretching_path` (file `NamelessShapes/StretchingPath.lean`):

```lean
theorem NamelessShapes.Remarks.stretching_path {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (w : NamelessShapes.Challenge.Realization v)
  (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) (hT : NamelessShapes.Challenge.IsAffineReflection T)
  (hs : ⇑T '' Set.range ↑w = Set.range ↑w) :
  ∃ (s : Equiv.Perm V),
    (∀ (a : V), T (↑w a) = ↑w (s a)) ∧
      s ∈ NamelessShapes.Challenge.Aut v ∧
        ∃ (b : ℝ) (a : Fin d → ℝ) (W : ↑(Set.Ici 1) → NamelessShapes.Challenge.Realization v),
          a ≠ 0 ∧
            (∀ (x : Fin d → ℝ), b + ∑ k : Fin d, a k * x k = 0 → T x = x) ∧
              (∀ (l : ↑(Set.Ici 1)) (i : V),
                  ↑(W l) i =
                    if 0 ≤ b + ∑ k : Fin d, a k * ↑w i k then ↑w i else ↑w i + ((↑l - 1) / 2) • (↑w i - T (↑w i))) ∧
                W ⟨1, le_refl 1⟩ = w ∧
                  Continuous W ∧
                    (Continuous fun (l : ↑(Set.Ici 1)) ↦ NamelessShapes.Challenge.cls (W l)) ∧
                      ((∃ (A : Set V),
                          NamelessShapes.Challenge.IsFacet v A ∧
                            NamelessShapes.Challenge.IsFacet v (⇑s '' A) ∧ ⇑s '' A ≠ A ∧ A ∪ ⇑s '' A = Set.univ) ∨
                        (∃ (a : V), s a ≠ a ∧ ∀ (Z : Set V), NamelessShapes.Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨
                          ∀ (K : Set (NamelessShapes.Challenge.ShapeSpace v)),
                            IsCompact K →
                              ∃ (L : ℝ), ∀ (l : ↑(Set.Ici 1)), L ≤ ↑l → NamelessShapes.Challenge.cls (W l) ∉ K)
```

```text
'NamelessShapes.Remarks.stretching_path' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsAffineReflection T` (named `hT`)
  - `⇑T '' Set.range ↑w = Set.range ↑w` (named `hs`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsAffineReflection`](VERIFY.md#def-namelessshapes-challenge-isaffinereflection), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `stretching_path` SAME as this sentence: the path leaves every compact set, or the face lattice satisfies one of the conditions (i) and (ii) of Theorem E.
- The path exists for each polytope. The exception "unless the face lattice satisfies one of the two conditions" is an exception to "leaves every compact set" only.
- The two conditions are (i) and (ii) of Theorem E. "Leaves every compact set" is: for each compact set the path is outside it from some factor on.
- The Lean theorem says more: affine reflections that are not orthogonal are allowed too. The second printed sentence is property (ii) of Theorem D and is not stated again. The first one is `condition_is_needed`.
- `NamelessShapes.Remarks.one_sided_stretching` in `OneSidedStretching.lean` is a step. It says less: it gives no path in the cases (i) and (ii).

### Section 1.5, automorphisms that come from symmetries

**Informal statement** (printed text):

> The difference is visible for a single automorphism. It comes from a projective symmetry exactly for the classes that it fixes. These can be all classes, some of them, or none, and Theorem C prescribes which.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.comes_from_symmetry_iff` (file `NamelessShapes/AutomorphismsFromSymmetries.lean`):

```lean
theorem NamelessShapes.Remarks.comes_from_symmetry_iff {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
  (σ : ↥(NamelessShapes.Challenge.Aut v)) (w : NamelessShapes.Challenge.Realization v) :
  NamelessShapes.Challenge.IsProjIso ↑w ↑w ↑σ ↔
    ∀ (w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑σ) w w' → NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w
```

```text
'NamelessShapes.Remarks.comes_from_symmetry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.all_some_none` (file `NamelessShapes/AutomorphismsFromSymmetries.lean`):

```lean
theorem NamelessShapes.Remarks.all_some_none (N : ℕ) :
  (∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V),
      NamelessShapes.Remarks.HasOneSwap N v σ ∧
        ∀ (w : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ) ∧
    (∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V),
        NamelessShapes.Remarks.HasOneSwap N v σ ∧
          (∃ (w : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ) ∧
            ∃ (w : NamelessShapes.Challenge.Realization v), ¬NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ) ∧
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V),
        NamelessShapes.Remarks.HasOneSwap N v σ ∧
          ∀ (w : NamelessShapes.Challenge.Realization v), ¬NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ
```

```text
'NamelessShapes.Remarks.all_some_none' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.prescribed` (file `NamelessShapes/AutomorphismsFromSymmetries.lean`):

```lean
theorem NamelessShapes.Remarks.prescribed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] {S : Type}
  [TopologicalSpace S] [MulAction G S] (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (E :
    ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
        Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w))
  (g : G) (w : NamelessShapes.Challenge.Realization v) :
  NamelessShapes.Challenge.IsProjIso ↑w ↑w ↑(s g) ↔
    g • Θ (NamelessShapes.Challenge.cls w) = Θ (NamelessShapes.Challenge.cls w)
```

```text
'NamelessShapes.Remarks.prescribed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v), NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' → Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)` (named `E`)

**Definitions of the project:** [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Remarks.HasOneSwap`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-hasoneswap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: SAME, all three theorems. `comes_from_symmetry_iff` is the second sentence of the quote. `all_some_none` has three `4`-polytopes, one for each case of the third sentence. In all three the shape space with names is a circle, which the text does not say.
- `prescribed` is the last clause. Its hypotheses on `s` and `Θ` are the conclusion of Theorem C.

### Section 1.7, last paragraph

**Informal statement** (printed text):

> The group $\{1,-1\}^k$ embeds in $O(k+1)$ without reflections, and this is the reason for the bound $d\ge k+1$. For (ii) it is therefore important to describe $|\mathcal K|-|\mathcal L|$ by few weak inequalities. [...] So the elementary symmetric functions of higher degree vanish there. Besides the sum, only those of the degrees $2,\dots,\dim\mathcal K+1$ remain. We require that these $\dim\mathcal K$ functions are non-negative. Together with the equations of $|\mathcal K|$, these inequalities can take the place of the conditions $x_i\ge0$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.signs_embed` (file `NamelessShapes/SignsWithoutReflections.lean`):

```lean
theorem NamelessShapes.Remarks.signs_embed (k : ℕ) :
  ∃ (f : (Fin k → ℤˣ) →* NamelessShapes.Challenge.O (k + 1)),
    Function.Injective ⇑f ∧ ∀ (u : Fin k → ℤˣ), ¬NamelessShapes.Challenge.IsReflection (f u)
```

```text
'NamelessShapes.Remarks.signs_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.signs_embed_explicit` (file `NamelessShapes/SignsWithoutReflections.lean`):

```lean
theorem NamelessShapes.Remarks.signs_embed_explicit {k n : ℕ} (h : k + 1 ≤ n) :
  ∃ (f : (Fin k → ℤˣ) →* NamelessShapes.Challenge.O n),
    Function.Injective ⇑f ∧
      (∀ (u : Fin k → ℤˣ), ¬NamelessShapes.Challenge.IsReflection (f u)) ∧
        ∀ (u : Fin k → ℤˣ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
          ((f u) x).ofLp i =
            (if h : ↑i < k then ↑↑(u ⟨↑i, h⟩) else if ↑i = k then ↑↑(∏ j : Fin k, u j) else 1) * x.ofLp i
```

```text
'NamelessShapes.Remarks.signs_embed_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `k + 1 ≤ n` (named `h`)

**Lean theorem** `Short4.A.dg_inj` (file `NamelessShapes/ShortProofs/WeakSystems.lean`):

```lean
theorem Short4.A.dg_inj {k n : ℕ} (h : k ≤ n) : Function.Injective ⇑(Short4.A.dg k n)
```

```text
'Short4.A.dg_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `k ≤ n` (named `h`)

**Lean theorem** `Short4.A.dg_prod` (file `NamelessShapes/ShortProofs/WeakSystems.lean`):

```lean
theorem Short4.A.dg_prod {k n : ℕ} (h : k + 1 ≤ n) (u : Fin k → ℤˣ) : ∏ i : Fin n, (Short4.A.dg k n) u i = 1
```

```text
'Short4.A.dg_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `k + 1 ≤ n` (named `h`)

**Lean theorem** `Short4.A.sg_noref` (file `NamelessShapes/ShortProofs/WeakSystems.lean`):

```lean
theorem Short4.A.sg_noref {n : ℕ} {u : Fin n → ℤˣ} (h : ∏ i : Fin n, u i = 1) : ¬PT4.Syd.IsMirror ((PT4.Cor.sg n) u)
```

```text
'Short4.A.sg_noref' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∏ i : Fin n, u i = 1` (named `h`)

**Lean theorem** `Short4.A.complex_system` (file `NamelessShapes/ShortProofs/WeakSystems.lean`):

```lean
theorem Short4.A.complex_system {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ) (hK : PT4.Cor.Cx K) (hL : PT4.Cor.Cx L)
  (hdim : ∀ F ∈ K, F.card ≤ n + 1) :
  PT4.Cor.Sol (PT4.Cor.cE K) (PT4.Cor.cg n) (PT4.Cor.cP K L) = PT4.Cor.Sp K \ PT4.Cor.Sp L
```

```text
'Short4.A.complex_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PT4.Cor.Cx K` (named `hK`)
  - `PT4.Cor.Cx L` (named `hL`)
  - `∀ F ∈ K, F.card ≤ n + 1` (named `hdim`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`Short4.A.dg`](VERIFY-DEFINITIONS.md#def-short4-a-dg), [`PT4.Syd.IsMirror`](VERIFY-DEFINITIONS.md#def-pt4-syd-ismirror), [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PT4.Cor.sg`](VERIFY-DEFINITIONS.md#def-pt4-cor-sg), [`PT4.Cor.Cx`](VERIFY-DEFINITIONS.md#def-pt4-cor-cx), [`PT4.Cor.Sol`](VERIFY-DEFINITIONS.md#def-pt4-cor-sol), [`PT4.Cor.cE`](VERIFY-DEFINITIONS.md#def-pt4-cor-ce), [`PT4.Cor.cg`](VERIFY-DEFINITIONS.md#def-pt4-cor-cg), [`PT4.Cor.cP`](VERIFY-DEFINITIONS.md#def-pt4-cor-cp), [`PT4.Cor.Sp`](VERIFY-DEFINITIONS.md#def-pt4-cor-sp).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `complex_system` SAME as the sentence that version 1 had in the place of the last four: "The elementary symmetric functions need only $\dim\mathcal K$ of them." `dg_inj`, `dg_prod` and `sg_noref` each WEAKER than the sentence on the embedding: each is one step (the map is injective, the product of its signs is `1`, such a sign change is not a reflection). `signs_embed_explicit` has the whole sentence.
- `signs_embed` is the first clause. `signs_embed_explicit` gives the diagonal map of the proof and each `O(n)` with `n ≥ k + 1`. That this is the reason for the bound is a comment, not a claim.
- `dg_inj` alone says less: it is injective into the lists of signs, not into the isometries. `dg_prod` and `sg_noref` are the clauses that the product of all signs is `1` and that no such map is a reflection.
- `complex_system` is what the last four sentences say together: `|K| - |L|` is given by equations, one strict inequality and `n` weak ones, where `n` bounds the dimension of `K`.

### Section 2.1, second paragraph

**Informal statement** (printed text):

> It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\mathcal M(P)$ by homeomorphisms.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.aut_acts_by_homeomorphisms` (file `NamelessShapes/SmallClaims.lean`):

```lean
theorem NamelessShapes.Remarks.aut_acts_by_homeomorphisms {V : Type} {d : ℕ} (v : V → Fin d → ℝ) :
  ∃ (x : MulAction (↥(NamelessShapes.Challenge.Aut v)) (NamelessShapes.Challenge.Realization v)) (x_1 :
    MulAction (↥(NamelessShapes.Challenge.Aut v)) (NamelessShapes.Challenge.ShapeSpace v)),
    (∀ (σ : ↥(NamelessShapes.Challenge.Aut v)) (w : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed (↑σ) w (σ • w)) ∧
      (∀ (σ : ↥(NamelessShapes.Challenge.Aut v)) (w : NamelessShapes.Challenge.Realization v),
          σ • NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (σ • w)) ∧
        (∀ (σ : ↥(NamelessShapes.Challenge.Aut v)),
            IsHomeomorph fun (w : NamelessShapes.Challenge.Realization v) ↦ σ • w) ∧
          ∀ (σ : ↥(NamelessShapes.Challenge.Aut v)),
            IsHomeomorph fun (c : NamelessShapes.Challenge.ShapeSpace v) ↦ σ • c
```

```text
'NamelessShapes.Remarks.aut_acts_by_homeomorphisms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Solution.names_equivalence` (file `NamelessShapes/Solution.lean`):

```lean
theorem NamelessShapes.Solution.names_equivalence {V : Type} {d : ℕ} (v : V → Fin d → ℝ) :
  Equivalence fun (w w' : NamelessShapes.Challenge.Realization v) ↦
    NamelessShapes.Challenge.IsProjIso (↑w) (↑w') (Equiv.refl V)
```

```text
'NamelessShapes.Solution.names_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Solution.no_names_equivalence` (file `NamelessShapes/Solution.lean`):

```lean
theorem NamelessShapes.Solution.no_names_equivalence {V : Type} {d : ℕ} (v : V → Fin d → ℝ) :
  Equivalence fun (w w' : NamelessShapes.Challenge.Realization v) ↦
    ∃ (σ : V ≃ V), NamelessShapes.Challenge.IsProjIso (↑w) (↑w') σ
```

```text
'NamelessShapes.Solution.no_names_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Solution.exists_renamed` (file `NamelessShapes/Solution.lean`):

```lean
theorem NamelessShapes.Solution.exists_renamed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : ↥(NamelessShapes.Challenge.Aut v))
  (w : NamelessShapes.Challenge.Realization v) :
  ∃! w' : NamelessShapes.Challenge.Realization v, NamelessShapes.Challenge.IsRenamed (↑σ) w w'
```

```text
'NamelessShapes.Solution.exists_renamed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Solution.equivariant_iff` (file `NamelessShapes/Solution.lean`):

```lean
theorem NamelessShapes.Solution.equivariant_iff {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G S : Type} [Group G] [MulAction G S]
  (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ : PT4.G.Cls v → S) :
  (∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ↔
    ∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' → Θ (PT4.G.cl w') = g • Θ (PT4.G.cl w)
```

```text
'NamelessShapes.Solution.equivariant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY-DEFINITIONS.md#def-pl-n1-clsact), [`PT4.G.cl`](VERIFY-DEFINITIONS.md#def-pt4-g-cl).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: four theorems of `Solution.lean` belong to the definitions of Section 2.1. `names_equivalence`, `no_names_equivalence` and `exists_renamed` SAME as the facts that the definitions use: the two relations between realizations are equivalence relations, and an automorphism renames a realization in exactly one way. `equivariant_iff` SAME as property (i) of Theorem D, written in two ways.
- The Lean theorem says more: each automorphism acts on the space of realizations by a homeomorphism too, and `v` is not assumed to be a polytope.

### Section 2.1, last paragraph

**Informal statement** (printed text):

> A *form of a facet* of a polytope is a form that is non-negative on the polytope and $0$ exactly on this facet; it is unique up to a positive factor.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.facet_form_unique` (file `NamelessShapes/SmallClaims.lean`):

```lean
theorem NamelessShapes.Remarks.facet_form_unique {V : Type} {d : ℕ} {v : V → Fin d → ℝ} [Finite V]
  (hv : NamelessShapes.Challenge.IsPolytope v) {Z : Set V} (hZ : NamelessShapes.Challenge.IsFacet v Z) {b b' : ℝ}
  {a a' : Fin d → ℝ} (h : ∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k)
  (hz : Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}) (h' : ∀ (i : V), 0 ≤ b' + ∑ k : Fin d, a' k * v i k)
  (hz' : Z = {i : V | b' + ∑ k : Fin d, a' k * v i k = 0}) :
  ∃ (c : ℝ), 0 < c ∧ b' = c * b ∧ ∀ (k : Fin d), a' k = c * a k
```

```text
'NamelessShapes.Remarks.facet_form_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsFacet v Z` (named `hZ`)
  - `∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k` (named `h`)
  - `Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}` (named `hz`)
  - `∀ (i : V), 0 ≤ b' + ∑ k : Fin d, a' k * v i k` (named `h'`)
  - `Z = {i : V | b' + ∑ k : Fin d, a' k * v i k = 0}` (named `hz'`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- A form is an affine function `b + ∑ a_k x_k`. "Non-negative" and "`0` exactly on this facet" are said of the vertices. This is the same, because the polytope is their convex hull.

### Section 2.1: the classes without names and the action, in the definitions of Challenge.lean

**Informal statement** (printed text):

> They are *equivalent without names* if this holds after some bijection of the names, $A\hat w_a=c_a\hat w'_{\beta(a)}$. The sets of classes are $\mathcal M(P)$ and $\mathcal M_0(P)$, both with the quotient topology of $\mathrm{Real}(P)$. [...] It acts on $\mathrm{Real}(P)$ by $(\alpha w)_{\alpha(a)}=w_a$, and this induces an action on $\mathcal M(P)$ by homeomorphisms.

**Status:** proved.

**Lean theorem** `NamelessShapes.DefinitionTies.topology_unlabeled` (file `NamelessShapes/DefinitionTies.lean`):

```lean
theorem NamelessShapes.DefinitionTies.topology_unlabeled {V : Type} {d : ℕ} (v : V → Fin d → ℝ) :
  inferInstance =
    TopologicalSpace.coinduced NamelessShapes.Challenge.cls₀
      (TopologicalSpace.induced Subtype.val Pi.topologicalSpace)
```

```text
'NamelessShapes.DefinitionTies.topology_unlabeled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.DefinitionTies.same_class_unlabeled` (file `NamelessShapes/DefinitionTies.lean`):

```lean
theorem NamelessShapes.DefinitionTies.same_class_unlabeled {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
  (w w' : NamelessShapes.Challenge.Realization v) :
  NamelessShapes.Challenge.cls₀ w = NamelessShapes.Challenge.cls₀ w' ↔
    ∃ (σ : V ≃ V), NamelessShapes.Challenge.IsProjIso (↑w) (↑w') σ
```

```text
'NamelessShapes.DefinitionTies.same_class_unlabeled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.DefinitionTies.clause_is_printed` (file `NamelessShapes/DefinitionTies.lean`):

```lean
theorem NamelessShapes.DefinitionTies.clause_is_printed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G S : Type} [Group G]
  [MulAction G S] (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ : NamelessShapes.Challenge.ShapeSpace v → S) :
  (∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
        Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ↔
    ∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c
```

```text
'NamelessShapes.DefinitionTies.clause_is_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`PT4.Grp.combAut`](VERIFY-DEFINITIONS.md#def-pt4-grp-combaut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY-DEFINITIONS.md#def-pl-n1-clsact).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- These theorems test the definitions of `Challenge.lean`; they are not claims of the paper.
- Reader: `topology_unlabeled` and `same_class_unlabeled` FAITHFUL (AI reader, did not see the proof; `Readings/definition-ties/READING.md`, verdicts 1 and 2). `clause_is_printed` FAITHFUL ON A SMALLER SCOPE (verdict 3): it fixes the action on the classes as the printed one; it does not say that the action is by homeomorphisms. That is `aut_acts_by_homeomorphisms` in the entry on Section 2.1, second paragraph.
- `topology_unlabeled`: the topology of `ShapeSpace₀ v` is the quotient topology of the subspace topology of the product topology on the lists of points. It is true by the definitions.
- `same_class_unlabeled`: two realizations have the same class without names if and only if they are equivalent without names. So the quotient identifies no further points.
- `clause_is_printed`: the clause of Theorems C and D that is written for realizations is the printed formula $\Theta(s(g)c)=g\,\Theta(c)$ for all classes $c$. It is `equivariant_iff` of `Solution.lean` in the words of `Challenge.lean`. `PT4.Grp.combAut v` and `PT4.G.Cls v` are the library names of `Aut v` and `ShapeSpace v`.

### Section 2.2, first paragraph

**Informal statement** (printed text):

> Regular maps are basic. So is $y\mapsto\sqrt y$ on $\{y>0\}$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.regular_isBasicMap` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.regular_isBasicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)}
  (hS : NamelessShapes.Challenge.IsBasic S) {f : ↑S → μ → ℝ}
  (hf : ∀ (j : μ), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ f y j) : NamelessShapes.Challenge.IsBasicMap f
```

```text
'NamelessShapes.Remarks.regular_isBasicMap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite ν` (instance)
  - `Finite μ` (instance)
  - `NamelessShapes.Challenge.IsBasic S` (named `hS`)
  - `∀ (j : μ), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ f y j` (named `hf`)

**Lean theorem** `NamelessShapes.Remarks.sqrt_isBasicMap` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.sqrt_isBasicMap :
  NamelessShapes.Challenge.IsBasicMap fun (y : ↑NamelessShapes.Remarks.positive) (x : Fin 1) ↦ √(↑y 0)
```

```text
'NamelessShapes.Remarks.sqrt_isBasicMap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.Remarks.positive`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-positive).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- One theorem for each sentence.

### Section 2.2: the map e in the definition of a basic map

**Informal statement** (printed text):

> The map $e$ must record these choices continuously. We need this because we later replace $S$ by such a basic set (Section 3.2). The projection from this basic set to $S$ is then a homeomorphism. Its inverse adds to each point the values of $e$ and $f$; if a choice could jump, this inverse would not be continuous.

**Status:** proved.

**Lean theorem** `NamelessShapes.DefinitionTies.graph_homeo` (file `NamelessShapes/DefinitionTies.lean`):

```lean
theorem NamelessShapes.DefinitionTies.graph_homeo {ν μ : Type} {S : Set (ν → ℝ)} {f : ↑S → μ → ℝ}
  (h : NamelessShapes.Challenge.IsBasicMap f) :
  ∃ (κ : Type) (_ : Finite κ) (e : ↑S → κ → ℝ) (B : Set (ν ⊕ κ ⊕ μ → ℝ)) (H : ↑S ≃ₜ ↑B),
    Continuous e ∧
      NamelessShapes.Challenge.IsBasic B ∧
        (∀ (y : ↑S), ↑(H y) = Sum.elim (↑y) (Sum.elim (e y) (f y))) ∧
          ∀ (b : ↑B), ↑(H.symm b) = fun (i : ν) ↦ ↑b (Sum.inl i)
```

```text
'NamelessShapes.DefinitionTies.graph_homeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsBasicMap f` (named `h`)

**Lean theorem** `NamelessShapes.DefinitionTies.abs_not_basic` (file `NamelessShapes/DefinitionTies.lean`):

```lean
theorem NamelessShapes.DefinitionTies.abs_not_basic :
  ¬NamelessShapes.Challenge.IsBasicMap NamelessShapes.DefinitionTies.absMap
```

```text
'NamelessShapes.DefinitionTies.abs_not_basic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.IsBasicMap`](VERIFY.md#def-namelessshapes-challenge-isbasicmap), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.DefinitionTies.line`](VERIFY-DEFINITIONS.md#def-namelessshapes-definitionties-line), [`NamelessShapes.DefinitionTies.absMap`](VERIFY-DEFINITIONS.md#def-namelessshapes-definitionties-absmap).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- These theorems test the definition `IsBasicMap` of `Challenge.lean`.
- Reader: `graph_homeo` FAITHFUL ON A SMALLER SCOPE (AI reader, did not see the proof; `Readings/definition-ties/READING.md`, verdict 4): it is for some auxiliary map $e$ that the definition allows, not for each one. The example with the square roots and the remark on choices that jump are not in it. `abs_not_basic` was not compared with a text.
- `graph_homeo`: for a basic map $f$ the map $y\mapsto(y,e(y),f(y))$ is a homeomorphism from $S$ onto a basic set, and its inverse is the projection.
- `abs_not_basic`: the function $y\mapsto|y|$ on the line is continuous, but it is not a basic map. This is not a claim of the paper.

### text after Lemma 2.2

**Informal statement** (printed text):

> A regular function $f$ on $S$ becomes the regular function $f\circ\iota^{-1}$ on $\hat S$. Since $\kappa_1$ is a coordinate, each polynomial with coefficients in the field $\mathbb Q(\kappa_1)$ is on $\hat S$ equal to a polynomial with rational coefficients.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.model_with_functions` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.model_with_functions {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)}
  [MulAction G ↑S] (hG : NamelessShapes.Challenge.ActsByBasicMaps G S) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
  ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : ↑S ≃ₜ ↑T),
    NamelessShapes.Challenge.IsBasic T ∧
      IsClosed T ∧
        (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun (i : Fin n) ↦ x ((Equiv.symm (π g)) i)) ∈ T) ∧
          (∀ (g : G) (y : ↑S) (i : Fin n), ↑(ι (g • y)) i = ↑(ι y) ((Equiv.symm (π g)) i)) ∧
            ((∀ (k : ν), NamelessShapes.Challenge.IsRegular fun (x : ↑T) ↦ ↑(ι.symm x) k) ∧
                ∃ (j : Fin n), ∀ x ∈ T, x j = κ₁) ∧
              (∀ (f : ↑S → ℝ),
                  NamelessShapes.Challenge.IsRegular f →
                    NamelessShapes.Challenge.IsRegular fun (x : ↑T) ↦ f (ι.symm x)) ∧
                (∀ (p : MvPolynomial (Fin n) ℝ),
                    (∀ (m : Fin n →₀ ℕ), p.coeff m ∈ ℚ⟮κ₁⟯) →
                      ∃ (q : MvPolynomial (Fin n) ℚ), ∀ x ∈ T, (MvPolynomial.eval x) p = (MvPolynomial.aeval x) q) ∧
                  ∀ (g : G) (x : Fin n → ℝ), ∑ i : Fin n, x ((Equiv.symm (π g)) i) ^ 2 = ∑ i : Fin n, x i ^ 2
```

```text
'NamelessShapes.Remarks.model_with_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hG`)
  - `IsAlgebraic ℚ κ₁` (named `hκ`)

**Definitions of the project:** [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The theorem states Lemma 2.2 again with the two sentences for the same model. It has one more clause: a permutation of the coordinates does not change the sum of their squares.

### Section 2.4, last paragraph: stars near a good star

**Informal statement** (printed text):

> All stars near a good star are good, and so is the image of a good star under a rational linear bijection of $E$, also after its forms $p_i$ are multiplied by positive rational numbers [MF, Proposition A.2(ii)].

**Status:** proved.

**Assumption of this entry** (from `CLAIMS.tsv`): none (the theorem is in Library/LargeLayout/Hosts.lean; it is Proposition A.2 (ii) of [MF])

**Lean theorem** `NamelessShapes.StrongGoodStars.step_4_a_strong` (file `NamelessShapes/StrongGoodStars.lean`):

```lean
theorem NamelessShapes.StrongGoodStars.step_4_a_strong {r : ℕ} {I : Type} [Fintype I] {h : Fin (r + 3 + 2) → ℝ}
  {p : I → Fin (r + 3 + 2) → ℝ} :
  (∀ (ε : ℝ),
      0 < ε →
        NamelessShapes.StrongGoodStars.Serves r ε h p →
          ∀ (h' : Fin (r + 3 + 2) → ℝ) (p' : I → Fin (r + 3 + 2) → ℝ),
            (MarkedFacets.LargeLayouts.IsStar (r + 3) (MarkedFacets.LargeLayouts.form h') fun (i : I) ↦
                MarkedFacets.LargeLayouts.form (p' i)) →
              (∀ (j : Fin (r + 3 + 2)), |h' j - h j| < ε / 2) →
                (∀ (i : I) (j : Fin (r + 3 + 2)), |p' i j - p i j| < ε / 2) →
                  MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h' p' ∧
                    NamelessShapes.StrongGoodStars.Serves r (ε / 2) h' p') ∧
    (MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h p →
      ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] Fin (r + 3 + 2) → ℝ) (β : I → ℚ),
        (∀ (i j : Fin (r + 3 + 2)), ∃ (z : ℚ), L (Pi.single j 1) i = ↑z) →
          (∀ (i : I), 0 < β i) →
            ∀ (h' : Fin (r + 3 + 2) → ℝ) (p' : I → Fin (r + 3 + 2) → ℝ),
              (∀ (y : Fin (r + 3 + 2) → ℝ), h' ⬝ᵥ L y = h ⬝ᵥ y) →
                (∀ (i : I) (y : Fin (r + 3 + 2) → ℝ), p' i ⬝ᵥ L y = ↑(β i) * p i ⬝ᵥ y) →
                  MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h' p')
```

```text
'NamelessShapes.StrongGoodStars.step_4_a_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `MarkedFacets.LargeLayouts.proposition_A_2_ii` (file `Library/LargeLayout/Hosts.lean`):

```lean
theorem MarkedFacets.LargeLayouts.proposition_A_2_ii : MarkedFacets.LargeLayouts.Proposition_A_2_ii
```

```text
'MarkedFacets.LargeLayouts.proposition_A_2_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: no condition of this theorem carries the name of a published theorem. If the assumption of this entry concerns this theorem, it is one of the conditions below.
- Conditions of the statement itself:
  - `MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h p`

**Definitions of the project:** [`NamelessShapes.StrongGoodStars.Serves`](VERIFY-DEFINITIONS.md#def-namelessshapes-stronggoodstars-serves), [`MarkedFacets.LargeLayouts.IsStar`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.form`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-form), [`MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-hashostsofeverylargesize), [`MarkedFacets.LargeLayouts.Proposition_A_2_ii`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-proposition-a-2-ii).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `step_4_a_strong` SAME as the present sentence, both parts.
- Reader: `step_4_a_strong` is the same as this sentence, with the number `ε/2` of Step 4.a of [MF]. The factors are at the forms `p_i` only, as printed here.
- `Serves r ε h0 p0` is the property of the number `ε` in the definition of "hosts of every large size", with `d = r + 4`.
- The paper cites this sentence from [MF]. The Lean theorem is `MarkedFacets.LargeLayouts.proposition_A_2_ii` in `Library/LargeLayout/Hosts.lean`: it is Proposition A.2 (ii) of [MF]. "Good" has the printed meaning there: hosts of every large size, with a large layout (L1) to (L8). The form `h` can change too.
- `LargeLayoutHosts.lean` in this folder imports `Library/LargeLayout/Hosts.lean`, so `check.sh NamelessShapes` checks the theorem too.
- `Library/NamelessSpaces/StarExists.lean` (`own_open`, `own_tr`) has similar theorems with another meaning of the word good: hosts from one explicit list of vectors. They are not listed for this sentence.

### Section 2.4, last paragraph: the other results on good stars

**Informal statement** (printed text):

> Such a star is also good in the first sense, because its hosts have more than $N_*$ vertices for every large integer $N_*$. By [MF, Proposition A.2(i)] the host theorem above holds in this sense.
>
> [...] It remains to check that the arguments of [MF, Steps 4.a and 4.e] apply with this stronger notion of a good star. [...] The two statements above, on stars near a good star and on images, take its place. [...] Its proof uses only the host theorem, with functions $c_i$ that are not constant, Step 4.a and an intersection of finitely many open dense sets. We carry out this argument for our cuts, and with the stronger notion, in the proof of Lemma 3.4. We use no other result of [MF] on good stars.

**Status:** proved.

**Lean theorem** `NamelessShapes.StrongGoodStars.good_stars_strong` (file `NamelessShapes/StrongGoodStars.lean`):

```lean
theorem NamelessShapes.StrongGoodStars.good_stars_strong (r : ℕ) :
  (∀ (I : Type) (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ),
      MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h p → MarkedFacets.LargeLayouts.IsGood r h p) ∧
    (∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ)
        (c : (I → Fin (r + 3 + 2) → ℝ) → I → ℝ),
        (∀ᶠ (p : I → Fin (r + 3 + 2) → ℝ) in nhds p0, ContinuousAt c p) →
          (MarkedFacets.LargeLayouts.IsStar (r + 3) (MarkedFacets.LargeLayouts.form h) fun (i : I) ↦
              MarkedFacets.LargeLayouts.form (p0 i + c p0 i • h)) →
            ∀ O ∈ nhds p0,
              ∃ O' ⊆ O,
                IsOpen O' ∧
                  O'.Nonempty ∧
                    ∀ p ∈ O', MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h fun (i : I) ↦ p i + c p i • h) ∧
      ∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ),
        MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h p →
          (∃ (δ : ℝ),
              0 < δ ∧
                ∀ (h' : Fin (r + 3 + 2) → ℝ) (p' : I → Fin (r + 3 + 2) → ℝ),
                  (MarkedFacets.LargeLayouts.IsStar (r + 3) (MarkedFacets.LargeLayouts.form h') fun (i : I) ↦
                      MarkedFacets.LargeLayouts.form (p' i)) →
                    (∀ (j : Fin (r + 3 + 2)), |h' j - h j| < δ) →
                      (∀ (i : I) (j : Fin (r + 3 + 2)), |p' i j - p i j| < δ) →
                        MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h' p') ∧
            ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] Fin (r + 3 + 2) → ℝ) (β : I → ℚ),
              (∀ (i j : Fin (r + 3 + 2)), ∃ (z : ℚ), L (Pi.single j 1) i = ↑z) →
                (∀ (i : I), 0 < β i) →
                  ∀ (h' : Fin (r + 3 + 2) → ℝ) (p' : I → Fin (r + 3 + 2) → ℝ),
                    (∀ (y : Fin (r + 3 + 2) → ℝ), h' ⬝ᵥ L y = h ⬝ᵥ y) →
                      (∀ (i : I) (y : Fin (r + 3 + 2) → ℝ), p' i ⬝ᵥ L y = ↑(β i) * p i ⬝ᵥ y) →
                        MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize r h' p'
```

```text
'NamelessShapes.StrongGoodStars.good_stars_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.LargeLayoutHosts.good_vectors_large` (file `NamelessShapes/LargeLayoutHosts.lean`):

```lean
theorem NamelessShapes.LargeLayoutHosts.good_vectors_large {rr : ℕ} {μ : Type} [Fintype μ] {G N L B : Type}
  {C : PT4.Dm.Comb (rr + 3) G N L B} [Finite G] [Finite L] {a : Fin 3 ⊕ μ → Fin (rr + 3) → ℝ} (ha : PLM3.CornerOK a)
  {ω : ℕ} {l : ℝ} (l0 : 0 < l) (hl : ∀ (r : Fin 3 ⊕ μ) (s : Fin (rr + 3)), l < a r s)
  (hω : ↑(rr + 3) + 1 < l * (↑ω - 1)) {ρ : ℝ} (ρ0 : 0 < ρ) :
  ∃ (T : L → Fin 3 ⊕ μ → Fin (rr + 3) → ℚ),
    (∀ (e : L) (r : Fin 3 ⊕ μ) (s : Fin (rr + 3)), |↑(T e r s) - a r s| < ρ) ∧
      (∀ (e : L), PLM3.Tw l fun (r : Fin 3 ⊕ μ) (s : Fin (rr + 3)) ↦ ↑(T e r s)) ∧
        (∀ (e : L) (s : Fin (rr + 3)), ↑(T e (Sum.inl 0) s) - 2 * ↑(T e (Sum.inl 1) s) + ↑(T e (Sum.inl 2) s) ≠ 0) ∧
          ∀ (v : G),
            MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (PLM3.hw (rr + 3) ↑ω)
              (PT4.Fdm.LSR (C.q v) fun (i : Fin (rr + 3)) (r : Fin 3 ⊕ μ) (s : Fin (rr + 3)) ↦ ↑(T (C.ed v i) r s))
```

```text
'NamelessShapes.LargeLayoutHosts.good_vectors_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite L` (instance)
  - `PLM3.CornerOK a` (named `ha`)
  - `0 < l` (named `l0`)
  - `∀ (r : Fin 3 ⊕ μ) (s : Fin (rr + 3)), l < a r s` (named `hl`)
  - `↑(rr + 3) + 1 < l * (↑ω - 1)` (named `hω`)
  - `0 < ρ` (named `ρ0`)

**Lean theorem** `NamelessShapes.LargeLayoutHosts.good_lists_large` (file `NamelessShapes/LargeLayoutHosts.lean`):

```lean
theorem NamelessShapes.LargeLayoutHosts.good_lists_large {rr : ℕ} {G L : Type} [Finite G] [Finite L] (μ : L → Type)
  [(l : L) → Fintype (μ l)] (J : G → Type) [(v : G) → Fintype (J v)] (ax : (v : G) → J v → Fin (rr + 3 + 1))
  (q : (v : G) → J v → Fin (rr + 3) → Fin (rr + 3 + 1)) (ed : (v : G) → J v → L)
  (Q : ∀ (v : G), PT4.Jc.QPJ (ax v) (q v)) (ei : ∀ (v : G), Function.Injective (ed v)) (δ : ℝ)
  (α0 : (l : L) → Fin 3 ⊕ μ l → Fin (rr + 3) → ℝ)
  (hα : ∀ᶠ (T : (l : L) → Fin 3 ⊕ μ l → Fin (rr + 3) → ℝ) in nhds α0, ∀ (l : L), PT4.Fdm.TabR δ (T l))
  (W : Set ((l : L) → Fin 3 ⊕ μ l → Fin (rr + 3) → ℝ)) (hW : W ∈ nhds α0) :
  ∃ T ∈ W,
    (∀ (l : L) (r : Fin 3 ⊕ μ l) (i : Fin (rr + 3)), ∃ (x : ℚ), ↑x = T l r i) ∧
      ∀ (v : G),
        MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize rr (PT4.Dm.Ct.hz (rr + 3))
          (PL.N2.St.LSD (q v) fun (a : J v) ↦ T (ed v a))
```

```text
'NamelessShapes.LargeLayoutHosts.good_lists_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite L` (instance)
  - `∀ (v : G), PT4.Jc.QPJ (ax v) (q v)` (named `Q`)
  - `∀ (v : G), Function.Injective (ed v)` (named `ei`)
  - `∀ᶠ (T : (l : L) → Fin 3 ⊕ μ l → Fin (rr + 3) → ℝ) in nhds α0, ∀ (l : L), PT4.Fdm.TabR δ (T l)` (named `hα`)
  - `W ∈ nhds α0` (named `hW`)

**Definitions of the project:** [`MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-hashostsofeverylargesize), [`MarkedFacets.LargeLayouts.IsGood`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-isgood), [`MarkedFacets.LargeLayouts.IsStar`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.form`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-form), [`PT4.Dm.Comb`](VERIFY-DEFINITIONS.md#def-pt4-dm-comb), [`PLM3.CornerOK`](VERIFY-DEFINITIONS.md#def-plm3-cornerok), [`PLM3.Tw`](VERIFY-DEFINITIONS.md#def-plm3-tw), [`PLM3.hw`](VERIFY-DEFINITIONS.md#def-plm3-hw), [`PT4.Fdm.LSR`](VERIFY-DEFINITIONS.md#def-pt4-fdm-lsr), [`PT4.Jc.QPJ`](VERIFY-DEFINITIONS.md#def-pt4-jc-qpj), [`PT4.Fdm.TabR`](VERIFY-DEFINITIONS.md#def-pt4-fdm-tabr), [`PT4.Dm.Ct.hz`](VERIFY-DEFINITIONS.md#def-pt4-dm-ct-hz), [`PL.N2.St.LSD`](VERIFY-DEFINITIONS.md#def-pl-n2-st-lsd).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: the three theorems are WEAKER than the paragraph one by one, and together they have all of it: `good_stars_strong` lacks Step 4.e, which `good_vectors_large` and `good_lists_large` have, and these two lack the sentences that `good_stars_strong` has.
- Reader: `good_stars_strong` WEAKER than the whole paragraph: each of its three parts is the same as its printed sentence (such a star is good in the first sense; the host theorem; the stars near such a star and the images). It does not have Step 4.e. `good_vectors_large` WEAKER than the whole paragraph: it is Step 4.e of [MF], for hosts of every large size. `good_lists_large` WEAKER in the same way: the form of Step 4.e that Lemma 3.4 uses, with omega = 40.
- The paragraph is covered by `good_stars_strong` together with `good_vectors_large`. No theorem has both in one statement.
- `HasHostsOfEveryLargeSize` is the stronger sense of the word good, and `IsGood` is the first sense. `good_vectors_large` is in the notation of [MF], and `good_lists_large` is the form for the carriers of this paper.
- The last two sentences of the quote are newer than this reading. For the cuts of this paper the argument is `good_lists_large`; that no other result of [MF] on good stars is used is a remark on the printed proof and has no theorem.
- The sentence before them says which facts the proof of Step 4.e uses. The proofs of the two theorems follow it: the first comment of `LargeLayoutHosts.lean` has them in words.

### Section 3.2, first paragraph

**Informal statement** (printed text):

> $|gy|=|y|\qquad(g\in G,\ y\in S),$ and polynomials with coefficients in $K$ are regular on $S$.
>
> $b(y)=(b_1,\dots,b_{n+1})(y)=\frac{(y,1)}{1+|y|^2}\in[-1,1]^{n+1}$. The point $y$ is determined by $b(y)$, and $b_{n+1}(gy)=b_{n+1}(y)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.bounded_coordinates` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.bounded_coordinates {n : ℕ} :
  (∀ (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ),
      (PL.N2.nsq fun (i : Fin n) ↦ y (π i)) = PL.N2.nsq y ∧
        PL.N2.bb (fun (i : Fin n) ↦ y (π i)) none = PL.N2.bb y none) ∧
    (∀ (y : Fin n → ℝ) (i : Option (Fin n)), PL.N2.bb y i ∈ Set.Icc (-1) 1) ∧ Function.Injective PL.N2.bb
```

```text
'NamelessShapes.Remarks.bounded_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.model_with_functions` (file `NamelessShapes/BasicMaps.lean`):

```lean
theorem NamelessShapes.Remarks.model_with_functions {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)}
  [MulAction G ↑S] (hG : NamelessShapes.Challenge.ActsByBasicMaps G S) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
  ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : ↑S ≃ₜ ↑T),
    NamelessShapes.Challenge.IsBasic T ∧
      IsClosed T ∧
        (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun (i : Fin n) ↦ x ((Equiv.symm (π g)) i)) ∈ T) ∧
          (∀ (g : G) (y : ↑S) (i : Fin n), ↑(ι (g • y)) i = ↑(ι y) ((Equiv.symm (π g)) i)) ∧
            ((∀ (k : ν), NamelessShapes.Challenge.IsRegular fun (x : ↑T) ↦ ↑(ι.symm x) k) ∧
                ∃ (j : Fin n), ∀ x ∈ T, x j = κ₁) ∧
              (∀ (f : ↑S → ℝ),
                  NamelessShapes.Challenge.IsRegular f →
                    NamelessShapes.Challenge.IsRegular fun (x : ↑T) ↦ f (ι.symm x)) ∧
                (∀ (p : MvPolynomial (Fin n) ℝ),
                    (∀ (m : Fin n →₀ ℕ), p.coeff m ∈ ℚ⟮κ₁⟯) →
                      ∃ (q : MvPolynomial (Fin n) ℚ), ∀ x ∈ T, (MvPolynomial.eval x) p = (MvPolynomial.aeval x) q) ∧
                  ∀ (g : G) (x : Fin n → ℝ), ∑ i : Fin n, x ((Equiv.symm (π g)) i) ^ 2 = ∑ i : Fin n, x i ^ 2
```

```text
'NamelessShapes.Remarks.model_with_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `Finite ν` (instance)
  - `NamelessShapes.Challenge.ActsByBasicMaps G S` (named `hG`)
  - `IsAlgebraic ℚ κ₁` (named `hκ`)

**Definitions of the project:** [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.bb`](VERIFY-DEFINITIONS.md#def-pl-n2-bb), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `bounded_coordinates` has the clauses on `b(y)` and on `|y|`; `g` acts by a permutation of the coordinates. `model_with_functions` (statement above) has the clause on the polynomials.
- That one may conjugate `G` first is Lemma 2.3; it is not a clause here.

### Section 3.2, second paragraph

**Informal statement** (printed text):

> We may also assume that all $\Phi_j$ have dimension $d-1$. To see this, we take repeated pyramids over the polytopes $F_j(y)$, with the apexes at unit vectors in new coordinates. The apexes are constant, so the coordinates of the pyramids are again regular. Condition (1.2) holds for them too, because the same apexes are used along each orbit of places. A face of a facet is a face, so the original polytopes are still shapes of faces.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.pyramids_again` (file `NamelessShapes/PyramidsOverMarkedFaces.lean`):

```lean
theorem NamelessShapes.Remarks.pyramids_again {G : Type} [Group G] {ν : Type} {S : Set (ν → ℝ)} [MulAction G ↑S] {J : Type}
  [MulAction G J] {I : J → Type} [∀ (j : J), Finite (I j)] {r : J → ℕ} {φ : (j : J) → I j → Fin (r j) → ℝ} {D : ℕ}
  (hr : ∀ (j : J), r j ≤ D) (hφ : ∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j))
  (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j))
  (hF : ∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a)
  (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
  (eφ :
    ∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
      φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
  (eF :
    ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
      ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) :
  (∀ (j : J), NamelessShapes.Challenge.IsPolytope (NamelessShapes.Remarks.pyrs D (φ j))) ∧
    ∃ (F' : (j : J) → ↑S → NamelessShapes.Challenge.Realization (NamelessShapes.Remarks.pyrs D (φ j))),
      (∀ (j : J) (y : ↑S), ↑(F' j y) = NamelessShapes.Remarks.pyrs D ↑(F j y)) ∧
        (∀ (j : J) (i : I j ⊕ Fin (D - r j)) (a : Fin D),
            NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F' j y) i a) ∧
          ∃ (eI' : ∀ (h : G) (j : J), (I (h • j) ⊕ Fin (D - r (h • j))) = (I j ⊕ Fin (D - r j))),
            (∀ (h : G) (j : J) (i : I (h • j)), cast (eI' h j) (Sum.inl i) = Sum.inl (cast (eI h j) i)) ∧
              (∀ (h : G) (j : J) (i : I (h • j) ⊕ Fin (D - r (h • j))),
                  NamelessShapes.Remarks.pyrs D (φ (h • j)) i =
                    NamelessShapes.Remarks.pyrs D (φ j) (cast (eI' h j) i)) ∧
                ∀ (h : G) (j : J) (y : ↑S) (i : I (h • j) ⊕ Fin (D - r (h • j))),
                  ↑(F' (h • j) (h • y)) i = ↑(F' j y) (cast (eI' h j) i)
```

```text
'NamelessShapes.Remarks.pyramids_again' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (j : J), Finite (I j)` (instance)
  - `∀ (j : J), r j ≤ D` (named `hr`)
  - `∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)` (named `hφ`)
  - `∀ (j : J) (i : I j) (a : Fin (r j)), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a` (named `hF`)
  - `∀ (h : G) (j : J), I (h • j) = I j` (named `eI`)
  - `∀ (h : G) (j : J), r (h • j) = r j` (named `er`)
  - `∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))), φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eφ`)
  - `∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))), ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)` (named `eF`)

**Lean theorem** `NamelessShapes.Remarks.facets_suffice` (file `NamelessShapes/PyramidsOverMarkedFaces.lean`):

```lean
theorem NamelessShapes.Remarks.facets_suffice (d : ℕ) (condition : Prop)
  (H : NamelessShapes.Remarks.FacetStatementD d condition) : NamelessShapes.Challenge.StatementD d condition
```

```text
'NamelessShapes.Remarks.facets_suffice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Remarks.FacetStatementD d condition` (named `H`)

**Lean theorem** `NamelessShapes.Remarks.face_of_marked_face` (file `NamelessShapes/PyramidsOverMarkedFaces.lean`):

```lean
theorem NamelessShapes.Remarks.face_of_marked_face {I V : Type} [Finite V] {r d : ℕ} {Q : I → Fin r → ℝ} {w : V → Fin d → ℝ}
  {e : I → V} (h : NamelessShapes.Challenge.IsMarkedFace Q w e) (Z : Set I) :
  NamelessShapes.Challenge.IsFace Q Z ↔ NamelessShapes.Challenge.IsFace w (e '' Z)
```

```text
'NamelessShapes.Remarks.face_of_marked_face' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsMarkedFace Q w e` (named `h`)

**Lean theorem** `NamelessShapes.Remarks.marked_face_of_pyramid` (file `NamelessShapes/PyramidsOverMarkedFaces.lean`):

```lean
theorem NamelessShapes.Remarks.marked_face_of_pyramid {I V : Type} [Finite V] {r D d : ℕ} (h : r ≤ D) {F : I → Fin r → ℝ}
  {w : V → Fin d → ℝ} {e : I ⊕ Fin (D - r) → V}
  (k : NamelessShapes.Challenge.IsMarkedFace (NamelessShapes.Remarks.pyrs D F) w e) :
  NamelessShapes.Challenge.IsMarkedFace F w fun (i : I) ↦ e (Sum.inl i)
```

```text
'NamelessShapes.Remarks.marked_face_of_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `r ≤ D` (named `h`)
  - `NamelessShapes.Challenge.IsMarkedFace (NamelessShapes.Remarks.pyrs D F) w e` (named `k`)

**Lean theorem** `NamelessShapes.Remarks.pyrs_step` (file `NamelessShapes/PyramidsOverMarkedFaces.lean`):

```lean
theorem NamelessShapes.Remarks.pyrs_step {I : Type} {r D : ℕ} (h : r ≤ D) (F : I → Fin r → ℝ) :
  (∃ (σ : Option (I ⊕ Fin (D - r)) ≃ I ⊕ Fin (D + 1 - r)),
      ∀ (x : Option (I ⊕ Fin (D - r))),
        NamelessShapes.Remarks.pyrs (D + 1) F (σ x) = PT4.G.pyr (NamelessShapes.Remarks.pyrs D F) x) ∧
    ∃ (σ : I ≃ I ⊕ Fin (r - r)), ∀ (i : I), NamelessShapes.Remarks.pyrs r F (σ i) = F i
```

```text
'NamelessShapes.Remarks.pyrs_step' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `r ≤ D` (named `h`)

**Lean theorem** `PT4.Dma.pyr_up` (file `Library/FacesAnyDim/Exact.lean`):

```lean
theorem PT4.Dma.pyr_up {ν : Type} {S : Set (ν → ℝ)} (r : ℕ) {I : Type} [Finite I] {g : I → Fin r → ℝ} (hg : PU6.IsPolytope g)
  (F : ↑S → PT4.G.Real g)
  (hF : ∀ (i : I) (a : Fin r), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F y) i a) (k : ℕ) :
  ∃ (I' : Type) (_ : Finite I') (g' : I' → Fin (r + k) → ℝ) (F' : ↑S → PT4.G.Real g') (b : I → I'),
    PU6.IsPolytope g' ∧
      (∀ (i : I') (a : Fin (r + k)), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F' y) i a) ∧
        ∀ (y : ↑S), PT4.G.FaceAs (↑(F y)) (↑(F' y)) b
```

```text
'PT4.Dma.pyr_up' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `PU6.IsPolytope g` (named `hg`)
  - `∀ (i : I) (a : Fin r), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F y) i a` (named `hF`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Remarks.pyrs`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-pyrs), [`NamelessShapes.Remarks.FacetStatementD`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-facetstatementd), [`NamelessShapes.Challenge.StatementD`](VERIFY.md#def-namelessshapes-challenge-statementd), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsFace`](VERIFY.md#def-namelessshapes-challenge-isface), [`PT4.G.pyr`](VERIFY-DEFINITIONS.md#def-pt4-g-pyr), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PT4.G.Reg`](VERIFY-DEFINITIONS.md#def-pt4-g-reg), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.G.FaceAs`](VERIFY-DEFINITIONS.md#def-pt4-g-faceas).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `pyr_up` WEAKER: missing are the group (the pyramids satisfy (1.2) again) and the position of the apexes. `pyramids_again` has both, and `facets_suffice` is the reduction.
- The five theorems of `PyramidsOverMarkedFaces.lean` give the sentence together: the construction (`pyrs_step`), "the coordinates of the pyramids are again regular" and "Condition (1.2) holds for them too" (`pyramids_again`), "A face of a facet is a face" (`face_of_marked_face`, `marked_face_of_pyramid`) and "We may also assume" (`facets_suffice`).
- `facets_suffice` is an implication, as the printed reduction is: if the statement of Theorem D holds for all data with marked faces of dimension `d - 1`, then it holds for all data. It does not prove Theorem D.
- `FacetStatementD` is `StatementD` of `Challenge.lean` with one change: `r j + 1 = d` in the place of `r j < d`.
- `pyr_up` is the library step for one family without a group. Alone it says less than the sentence.

### Section 3.3, second paragraph

**Informal statement** (printed text):

> By (G1) an element $g\ne1$ that preserves an edge exchanges its ends, so there is at most one such element for each edge.

**Status:** proved.

**Lean theorem** `PL.N2.mirror` (file `Library/NamelessSpaces/CutEdges.lean`):

```lean
theorem PL.N2.mirror {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
  {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) {v w : V} (e : PL.N2.Eg X V0 v w) {s : G} (s1 : s ≠ 1) (h : s(s • v, s • w) = s(v, w)) :
  s • v = w ∧ s • w = v ∧ s * s = 1
```

```text
'PL.N2.mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.Eg X V0 v w` (named `e`)
  - `s ≠ 1` (named `s1`)
  - `s(s • v, s • w) = s(v, w)` (named `h`)

**Lean theorem** `PL.N2.turn_eq` (file `Library/NamelessSpaces/CutEdges.lean`):

```lean
theorem PL.N2.turn_eq {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
  {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) {p : V × V} (e : PL.N2.Eg X V0 p.1 p.2) {h : G} (h1 : h ≠ 1)
  (hk : s(h • p.1, h • p.2) = s(p.1, p.2)) : PL.N2.turn G p = some h
```

```text
'PL.N2.turn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.Eg X V0 p.1 p.2` (named `e`)
  - `h ≠ 1` (named `h1`)
  - `s(h • p.1, h • p.2) = s(p.1, p.2)` (named `hk`)

**Definitions of the project:** [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PL.N2.turn`](VERIFY-DEFINITIONS.md#def-pl-n2-turn).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `mirror` STRONGER than the first clause: the element also has the square `1`. `turn_eq` SAME as the second clause, that there is at most one such element.
- `mirror`: an element other than `1` that keeps an edge exchanges its ends. `turn_eq`: there is at most one, since each one is the chosen element `turn`.

### Section 3.4, first paragraph

**Informal statement** (printed text):

> [...] This is a form of the facet [MF, Step 2.d], and it is regular in $y$. An isometry $g$ changes $\delta_c$ by the factor $\det g$, so $H_{gF}[gy](gx)=H_F[y](x)$. In the following we drop the index and call these the facet forms $H$.

**Status:** proved.

**Lean theorem** `PL.N2.HF_form` (file `Library/NamelessSpaces/CutForms.lean`):

```lean
theorem PL.N2.HF_form {m : ℕ} {V : Type} [Fintype V] {x : V → Fin (m + 1) → ℝ} (hx : PU6.IsPolytope x) {Z : Set V}
  (hZ : PT4Fin.IsFacet x Z) :
  (∀ i ∈ Z, (PL.N2.HF x Z) (PT4Fin.hom x i) = 0) ∧ ∀ i ∉ Z, 0 < (PL.N2.HF x Z) (PT4Fin.hom x i)
```

```text
'PL.N2.HF_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PU6.IsPolytope x` (named `hx`)
  - `PT4Fin.IsFacet x Z` (named `hZ`)

**Lean theorem** `PL.N2.HF_smul` (file `Library/NamelessSpaces/CutEdges.lean`):

```lean
theorem PL.N2.HF_smul {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
  {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (g : G) (y : ↑S) (Z : Set V) (z : PT4Fin.Eh (m + 1)) :
  (PL.N2.HF (X (g • y)) ((fun (x : V) ↦ g • x) '' Z)) ((PL.N2.ac ↑(ρ g)) z) = (PL.N2.HF (X y) Z) z
```

```text
'PL.N2.HF_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)

**Lean theorem** `PL.N2.Gl.HF_reg` (file `Library/NamelessSpaces/GlueData.lean`):

```lean
theorem PL.N2.Gl.HF_reg {n : ℕ} {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} {m : ℕ} {V : Type} [Fintype V]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ}
  (hX : ∀ (a : V) (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ X y a k) (Z : Set V)
  {z : ↑(PT4.Ari.Basic E0 H0) → PT4Fin.Eh (m + 1)} (z1 : PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (z y).1)
  (z2 : ∀ (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (z y).2 k) :
  PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (PL.N2.HF (X y) Z) (z y)
```

```text
'PL.N2.Gl.HF_reg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (a : V) (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ X y a k` (named `hX`)
  - `PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (z y).1` (named `z1`)
  - `∀ (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (z y).2 k` (named `z2`)

**Definitions of the project:** [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PL.N2.HF`](VERIFY-DEFINITIONS.md#def-pl-n2-hf), [`PT4Fin.hom`](VERIFY-DEFINITIONS.md#def-pt4fin-hom), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.ac`](VERIFY-DEFINITIONS.md#def-pl-n2-ac), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `HF_form` SAME: a form of the facet. `HF_smul` STRONGER and `HF_reg` STRONGER: they hold for each set of names, and `HF_reg` also at a point that moves regularly with `y`.
- `HF_form`: `H_F` is `0` on the facet and positive at the other vertices. `HF_reg`: it is regular in `y`. `HF_smul`: `H_{gF}[gy](gx) = H_F[y](x)`. The last two say more than the print: they hold for each set of names.

### Section 3.4, slopes

**Informal statement** (printed text):

> The list $\eta_l=(\eta_1,\dots,\eta_R)$ of regular functions $S\to[-1,1]$ is as follows. [...] So on a mirror edge all slopes satisfy (3.1). Since $s$ has no fixed point on $S$, for each $y$ some $o_i(y)$ is not $0$.

**Status:** proved.

**Lean theorem** `PL.N2.slo_odd` (file `Library/NamelessSpaces/CutEdges.lean`):

```lean
theorem PL.N2.slo_odd {n : ℕ} {G : Type} [Group G] {S : Set (Fin n → ℝ)} [MulAction G ↑S] {t : Option G} {s : G}
  (ht : t = some s) (ss : s * s = 1) (r : PL.N2.Idx n t) (y : ↑S) : PL.N2.slo t r (s • y) = -PL.N2.slo t r y
```

```text
'PL.N2.slo_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `t = some s` (named `ht`)
  - `s * s = 1` (named `ss`)

**Lean theorem** `PL.N2.oo_ne` (file `Library/NamelessSpaces/CutEdges.lean`):

```lean
theorem PL.N2.oo_ne {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
  {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ S) (hn : ∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  {p : V × V} (e : PL.N2.Eg X V0 p.1 p.2) (y : ↑S) (g : G) (h : PL.N2.turn G p = some g) :
  ∃ (i : Fin n), PL.N2.oo g (some i) y ≠ 0
```

```text
'PL.N2.oo_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ S` (named `nf`)
  - `∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `PL.N2.Eg X V0 p.1 p.2` (named `e`)
  - `PL.N2.turn G p = some g` (named `h`)

**Lean theorem** `PL.N2.Gl.slo_abs` (file `Library/NamelessSpaces/GlueDatC.lean`):

```lean
theorem PL.N2.Gl.slo_abs {n : ℕ} {G : Type} [Group G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
  [MulAction G ↑(PT4.Ari.Basic E0 H0)] (t : Option G) (r : PL.N2.Idx n t) (y : ↑(PT4.Ari.Basic E0 H0)) :
  |PL.N2.slo t r y| ≤ 1
```

```text
'PL.N2.Gl.slo_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.SlopesAndTable.slopes_regular` (file `NamelessShapes/SlopesAndTable.lean`):

```lean
theorem NamelessShapes.SlopesAndTable.slopes_regular {n : ℕ} {G : Type} [Group G] [Fintype G]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  (hG : ∀ (g : G), ∃ (π : Equiv.Perm (Fin n)), ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (i : Fin n), ↑(g • y) i = ↑y (π i))
  (t : Option G) (r : PL.N2.Idx n t) :
  (PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ PL.N2.slo t r y) ∧
    ∀ (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.slo t r y ∈ Set.Icc (-1) 1
```

```text
'NamelessShapes.SlopesAndTable.slopes_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (g : G), ∃ (π : Equiv.Perm (Fin n)), ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (i : Fin n), ↑(g • y) i = ↑y (π i)` (named `hG`)

**Definitions of the project:** [`PL.N2.Idx`](VERIFY-DEFINITIONS.md#def-pl-n2-idx), [`PL.N2.slo`](VERIFY-DEFINITIONS.md#def-pl-n2-slo), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PL.N2.turn`](VERIFY-DEFINITIONS.md#def-pl-n2-turn), [`PL.N2.oo`](VERIFY-DEFINITIONS.md#def-pl-n2-oo), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `slo_odd` SAME as (3.1) for the slopes of a mirror edge, `oo_ne` SAME as "some `o_i(y)` is not `0`", `slo_abs` SAME as the bound `|η_r| ≤ 1`.
- `slo_odd`: the slopes of a mirror edge are odd. It has the hypothesis `s s = 1`, which `PL.N2.mirror` gives. `oo_ne`: some `o_i(y)` is not `0`. `slo_abs`: all slopes lie in `[-1,1]`.
- Reader: `slopes_regular` SAME. It says that each slope is a regular function with values in `[-1,1]`. The hypothesis `hG` says that each `g` permutes the coordinates of `ℝ^n`, as after the reductions of Section 3.2.

### Section 3.4, the functions tau_l and epsilon

**Informal statement** (printed text):

> For an edge $l$ of $\Gamma_0$ with the ends $v,w$, in this order, at the point $y$ let
>
> $$\tau_l[y](x)=\frac{2\langle x-\frac12(v+w),\,w-v\rangle}{|w-v|^2},\qquad\text{so }\tau_l(v)=-1,\ \tau_l(w)=1 .$$
>
> [...] $\varepsilon(y)=(C(1+|y|^2)^m)^{-1}$ with integers $C,m$. [...] By (3.2) $\varepsilon(gy)=\varepsilon(y)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.SlopesAndTable.ends_and_epsilon` (file `NamelessShapes/SlopesAndTable.lean`):

```lean
theorem NamelessShapes.SlopesAndTable.ends_and_epsilon {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V]
  [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (D : PL.N2.CutData G X V0) :
  (∀ (v w : V),
      PL.N2.Eg X V0 v w →
        ∀ (y : ↑(PT4.Ari.Basic E0 H0)),
          (PL.N2.ta (X y v) (X y w)) (1, X y v) = -1 ∧ (PL.N2.ta (X y v) (X y w)) (1, X y w) = 1) ∧
    ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), D.ep (g • y) = D.ep y
```

```text
'NamelessShapes.SlopesAndTable.ends_and_epsilon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PL.N2.ta`](VERIFY-DEFINITIONS.md#def-pl-n2-ta), [`PL.N2.CutData.ep`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-ep).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `ends_and_epsilon` SAME.
- `ta v w` is `τ_l` for the edge with the ends `v, w`, and `D.ep` is `ε`. The hypothesis `hn` is `|gy| = |y|`, from the reductions of Section 3.2.

### Section 3.4, the corner vectors

**Informal statement** (printed text):

> there are for each $R\ge4$ vectors $a^1,\dots,a^R\in\mathbb Q^{d-1}$ with positive entries such that the polyhedron $\{z\ge0,\ \langle a^r,z\rangle\ge1\}$ is simple and each of its $d-1+R$ inequalities gives a facet. [...] The properties of the vectors persist under sufficiently small changes. For each number $R$ of cuts that occurs we fix such vectors and call them the *start values*. For the chosen edges $l$ we choose vectors $a^r_l$, $1\le r\le R$, near the start values, with the entries $a^r_{l,H}$ indexed by the $d-1$ facets $H$ that contain $l$. After a small change we also have
>
> $$\tag{3.5} a^{r_1}_{l,H}-2a^{r_2}_{l,H}+a^{r_3}_{l,H}\ne0\qquad\text{for all }H\supset l,$$
>
> for the first three slopes $0,\frac14,\frac12$ of a free edge and for the slopes $0,\frac12o_i,o_i$ of a mirror edge, $1\le i\le n$.

**Status:** proved.

**Lean theorem** `NamelessShapes.CutVectors.cut_vectors` (file `NamelessShapes/CutVectors.lean`):

```lean
theorem NamelessShapes.CutVectors.cut_vectors (D : ℕ) (hD : 2 ≤ D) (ι : Type) [Fintype ι] (hι : 3 ≤ Fintype.card ι) :
  ∃ (a : ι → Fin D → ℚ) (δ : ℝ),
    0 < δ ∧
      ∀ (α : ι → Fin D → ℝ),
        (∀ (r : ι) (s : Fin D), |α r s - ↑(a r s)| < δ) →
          (∀ (r : ι) (s : Fin D), 0 < α r s) ∧
            NamelessShapes.CutVectors.IsSimpleList α ∧
              NamelessShapes.CutVectors.AllFacets α ∧
                ∀ (r₁ r₂ r₃ : ι), r₁ ≠ r₃ → ∀ (s : Fin D), α r₁ s - 2 * α r₂ s + α r₃ s ≠ 0
```

```text
'NamelessShapes.CutVectors.cut_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `2 ≤ D` (named `hD`)
  - `3 ≤ Fintype.card ι` (named `hι`)

**Lean theorem** `NamelessShapes.CutVectors.corner_vectors_persist` (file `NamelessShapes/CornerVectorsNear.lean`):

```lean
theorem NamelessShapes.CutVectors.corner_vectors_persist {D : ℕ} {ι : Type} [Fintype ι] (a : ι → Fin D → ℝ)
  (hp : ∀ (r : ι) (s : Fin D), 0 < a r s) (hs : NamelessShapes.CutVectors.IsSimpleList a)
  (hf : NamelessShapes.CutVectors.AllFacets a) :
  ∃ (δ : ℝ),
    0 < δ ∧
      ∀ (α : ι → Fin D → ℝ),
        (∀ (r : ι) (s : Fin D), |α r s - a r s| < δ) →
          (∀ (r : ι) (s : Fin D), 0 < α r s) ∧
            NamelessShapes.CutVectors.IsSimpleList α ∧ NamelessShapes.CutVectors.AllFacets α
```

```text
'NamelessShapes.CutVectors.corner_vectors_persist' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `∀ (r : ι) (s : Fin D), 0 < a r s` (named `hp`)
  - `NamelessShapes.CutVectors.IsSimpleList a` (named `hs`)
  - `NamelessShapes.CutVectors.AllFacets a` (named `hf`)

**Definitions of the project:** [`NamelessShapes.CutVectors.IsSimpleList`](VERIFY-DEFINITIONS.md#def-namelessshapes-cutvectors-issimplelist), [`NamelessShapes.CutVectors.AllFacets`](VERIFY-DEFINITIONS.md#def-namelessshapes-cutvectors-allfacets).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `corner_vectors_persist` is the sentence "The properties of the vectors persist under sufficiently small changes": for every list with positive entries, a simple polyhedron and a facet for each inequality there is `δ > 0` such that all lists within `δ` have the same three properties. The entries can be real, and there is no lower bound for `D` or for the number of cuts.
- Reader, for `corner_vectors_persist`: STRONGER: one `δ` serves for all lists near the given list, and the positive entries, "simple" and "each inequality gives a facet" all persist. The entries can be real, and the dimension and the number of vectors are any finite numbers; the paper has rational vectors with `d - 1` entries, `d ≥ 4` and `R ≥ 4`. This reading was for this sentence only: it does not cover that such vectors exist, nor (3.5); see `cut_vectors`.
- Reader, for `cut_vectors`: STRONGER: one rational start list for each number `R ≥ 3` of cuts, such that all lists near it have positive entries, a simple polyhedron, a facet for each inequality, and (3.5) for all triples of cuts with `r₁ ≠ r₃`, not only for the listed slopes.
- `cut_vectors` is about this one start list. That an arbitrary list with the first property has (3.5) after a small change is not stated. `D` is `d - 1`.

### Section 3.4, the cuts

**Informal statement** (printed text):

> On the edge $l$ the forms $H\supset l$ are $0$. So there $E^r_l[y]$ is $-\varepsilon(y)(1+\kappa\eta_r(y)\tau_l[y])<0$, and the condition $E^r_l[y]\ge0$ cuts the edge off.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.cut_on_a_chosen_edge` (file `NamelessShapes/CutsOnTheEdge.lean`):

```lean
theorem NamelessShapes.Remarks.cut_on_a_chosen_edge {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (D : PL.N2.CutData G X V0) {p : V × V} (e : PL.N2.Eg X V0 p.1 p.2)
  (r : PL.N2.Idx n (PL.N2.turn G p)) (y : ↑(PT4.Ari.Basic E0 H0)) {x : Fin (m + 1) → ℝ}
  (hx : x ∈ segment ℝ (X y p.1) (X y p.2)) :
  (D.Eo p r y) (1, x) =
      -(D.ep y * (1 + D.κ * PL.N2.slo (PL.N2.turn G p) r y * (PL.N2.ta (X y p.1) (X y p.2)) (1, x))) ∧
    (D.Eo p r y) (1, x) < 0
```

```text
'NamelessShapes.Remarks.cut_on_a_chosen_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.Eg X V0 p.1 p.2` (named `e`)
  - `x ∈ segment ℝ (X y p.1) (X y p.2)` (named `hx`)

**Lean theorem** `NamelessShapes.Remarks.cut_on_the_edge` (file `NamelessShapes/CutsOnTheEdge.lean`):

```lean
theorem NamelessShapes.Remarks.cut_on_the_edge {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (D : PL.N2.CutData G X V0) {v w : V} (e : PL.N2.Eg X V0 v w)
  (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))) (y : ↑(PT4.Ari.Basic E0 H0)) {x : Fin (m + 1) → ℝ}
  (hx : x ∈ segment ℝ (X y v) (X y w)) : (D.Ec ρ s(v, w) r y) (1, x) < 0
```

```text
'NamelessShapes.Remarks.cut_on_the_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.Eg X V0 v w` (named `e`)
  - `x ∈ segment ℝ (X y v) (X y w)` (named `hx`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Eg`](VERIFY-DEFINITIONS.md#def-pl-n2-eg), [`PL.N2.Idx`](VERIFY-DEFINITIONS.md#def-pl-n2-idx), [`PL.N2.turn`](VERIFY-DEFINITIONS.md#def-pl-n2-turn), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PL.N2.CutData.Eo`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-eo), [`PL.N2.CutData.ep`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-ep), [`PL.N2.slo`](VERIFY-DEFINITIONS.md#def-pl-n2-slo), [`PL.N2.ta`](VERIFY-DEFINITIONS.md#def-pl-n2-ta), [`PL.N2.CutData.Ec`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata-ec).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- `cut_on_a_chosen_edge` gives the printed value and its sign on the whole chosen edge. `cut_on_the_edge` says more: the sign on each edge of the graph.

### text after Lemma 3.3

**Informal statement** (printed text):

> $K_y=X_y\cap\{\text{all }E^r_l[y]\ge0\}\cap\{\text{all }h_v[y]\ge0\}$ and $U_v[y]=\{h_v[y]\le0,\ p\ge0\text{ for all }p\in I_v\}$. So $gK_y=K_{gy}$ and $gU_v[y]=U_{gv}[gy]$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.sets_carried_around` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.sets_carried_around {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (D : PL.N2.CutData G X V0) (ω : ℕ) (g : G) (y : ↑(PT4.Ari.Basic E0 H0)) :
  (fun (x : Fin (m + 1) → ℝ) ↦ (↑(ρ g)).mulVec x) '' NamelessShapes.Remarks.KK ρ D ω y =
      NamelessShapes.Remarks.KK ρ D ω (g • y) ∧
    ∀ v ∈ V0,
      (fun (x : Fin (m + 1) → ℝ) ↦ (↑(ρ g)).mulVec x) '' NamelessShapes.Remarks.UU ρ D ω v y =
        NamelessShapes.Remarks.UU ρ D ω (g • v) (g • y)
```

```text
'NamelessShapes.Remarks.sets_carried_around' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.Remarks.KK`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-kk), [`NamelessShapes.Remarks.UU`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-uu).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Both equations are for the sets, for each `v` in `V_0` and each natural number `ω`.

### Lemma 3.4 for a G-carrier

**Informal statement** (printed text):

> Let $\kappa\in(0,1)$ be rational and $\varepsilon(y)=(C(1+|y|^2)^m)^{-1}$ with integers $C,m$. Both are chosen below. [...]
>
> The integer $\omega$, the vectors $a^r_l$, the number $\kappa$ and the function $\varepsilon$ can be chosen such that the following holds.
>
> **(a)** $K_y$ is a $d$-polytope, and its face lattice does not depend on $y$. Its vertices are the vertices of $X_y$ outside $V_0$, near which $K_y=X_y$, and the vertices of the facets $Q_v=K_y\cap\{h_v=0\}$. The polytope $Q_v$ is simple, and its facets are given by exactly the forms in $I_v$. The $U_v[y]$ are pairwise disjoint $d$-polytopes with $U_v[y]\cap K_y=Q_v$, and all facet forms and cuts that are not in $I_v$ and all $h_{v'}$, $v'\ne v$, are positive on $U_v[y]$.
>
> **(b)** For each $v\in V_0$ the family $\sigma_v[y]=(h_v[y];I_v[y])$, $y\in S$, is a family of stars that has hosts for each $N$.

**Status:** proved.

**Lean theorem** `NamelessShapes.SameCuts.lemma_3_4_rational` (file `NamelessShapes/SameCuts.lean`):

```lean
theorem NamelessShapes.SameCuts.lemma_3_4_rational {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i) :
  ∃ (D : PL.N2.CutData G X V0) (ω : ℕ),
    NamelessShapes.SameCuts.RationalCuts D ∧
      (∀ v ∈ V0,
          NamelessShapes.SameCuts.RegularCoefficients (PL.N2.hv D ω v) ∧
            ∀ p ∈ PL.N2.IN D v, NamelessShapes.SameCuts.RegularCoefficients (PL.N2.fm ρ D p)) ∧
        NamelessShapes.CarrierStars.ClaimsAB ρ D ω
```

```text
'NamelessShapes.SameCuts.lemma_3_4_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)

**Lean theorem** `NamelessShapes.CarrierStars.lemma_3_4` (file `NamelessShapes/CarrierStars.lean`):

```lean
theorem NamelessShapes.CarrierStars.lemma_3_4 {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i) :
  ∃ (D : PL.N2.CutData G X V0) (ω : ℕ),
    (∃ (N : Type) (x : Fintype N) (pt : N → V) (x :
        ↑(PT4.Ari.Basic E0 H0) → { a : V // a ∉ V0 } ⊕ N → Fin (m + 1) → ℝ),
        (∀ (y : ↑(PT4.Ari.Basic E0 H0)),
            PU6.IsPolytope (x y) ∧ (convexHull ℝ) (Set.range (x y)) = NamelessShapes.Remarks.KK ρ D ω y) ∧
          (∀ (y y' : ↑(PT4.Ari.Basic E0 H0)), PU6.IsCombIso (x y) (x y') (Equiv.refl ({ a : V // a ∉ V0 } ⊕ N))) ∧
            (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (a : { a : V // a ∉ V0 }), x y (Sum.inl a) = X y ↑a) ∧
              (∀ (i : N), pt i ∈ V0) ∧
                (∀ (y : ↑(PT4.Ari.Basic E0 H0)),
                    ∀ v ∈ V0,
                      ∀ (j : { a : V // a ∉ V0 } ⊕ N),
                        (PL.N2.hv D ω v y) (1, x y j) = 0 ↔ ∃ (i : N), j = Sum.inr i ∧ pt i = v) ∧
                  ∀ (y : ↑(PT4.Ari.Basic E0 H0)),
                    ∀ v ∈ V0,
                      PT4Fin.IsFacet (x y) {j : { a : V // a ∉ V0 } ⊕ N | (PL.N2.hv D ω v y) (1, x y j) = 0}) ∧
      (∀ (y : ↑(PT4.Ari.Basic E0 H0)),
          ∀ a ∉ V0,
            ∀ᶠ (z : Fin (m + 1) → ℝ) in nhds (X y a),
              z ∈ NamelessShapes.Remarks.KK ρ D ω y ↔ z ∈ (convexHull ℝ) (Set.range (X y))) ∧
        (∀ (y : ↑(PT4.Ari.Basic E0 H0)),
            ∀ v ∈ V0,
              MarkedFacets.LargeLayouts.IsStar m (PL.N2.hv D ω v y) fun (p : ↑(PL.N2.IN D v)) ↦ PL.N2.fm ρ D (↑p) y) ∧
          (∀ (y : ↑(PT4.Ari.Basic E0 H0)),
              ∀ v ∈ V0,
                (∃ (F : Finset (Fin (m + 1) → ℝ)), NamelessShapes.Remarks.UU ρ D ω v y = (convexHull ℝ) ↑F) ∧
                  (interior (NamelessShapes.Remarks.UU ρ D ω v y)).Nonempty ∧
                    NamelessShapes.Remarks.UU ρ D ω v y ∩ NamelessShapes.Remarks.KK ρ D ω y =
                        {z : Fin (m + 1) → ℝ |
                          z ∈ NamelessShapes.Remarks.KK ρ D ω y ∧ (PL.N2.hv D ω v y) (1, z) = 0} ∧
                      {z : Fin (m + 1) → ℝ |
                            (PL.N2.hv D ω v y) (1, z) = 0 ∧ ∀ p ∈ PL.N2.IN D v, 0 ≤ (PL.N2.fm ρ D p y) (1, z)} =
                          {z : Fin (m + 1) → ℝ |
                            z ∈ NamelessShapes.Remarks.KK ρ D ω y ∧ (PL.N2.hv D ω v y) (1, z) = 0} ∧
                        ∀ z ∈ NamelessShapes.Remarks.UU ρ D ω v y,
                          (∀ p ∈ NamelessShapes.CarrierStars.AllForms D,
                              p ∉ PL.N2.IN D v → 0 < (PL.N2.fm ρ D p y) (1, z)) ∧
                            ∀ v' ∈ V0, v' ≠ v → 0 < (PL.N2.hv D ω v' y) (1, z)) ∧
            (∀ (y : ↑(PT4.Ari.Basic E0 H0)), V0.PairwiseDisjoint fun (v : V) ↦ NamelessShapes.Remarks.UU ρ D ω v y) ∧
              ∀ v ∈ V0,
                ∀ (N : ℕ),
                  Nonempty
                    (PL.N2.Hosts (PT4.Ari.Basic E0 H0) (PL.N2.hv D ω v)
                      (fun (p : ↑(PL.N2.IN D v)) (y : ↑(PT4.Ari.Basic E0 H0)) ↦ PL.N2.fm ρ D (↑p) y) N)
```

```text
'NamelessShapes.CarrierStars.lemma_3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)

**Lean theorem** `NamelessShapes.CarrierStars.datX_table` (file `NamelessShapes/CarrierStars.lean`):

```lean
theorem NamelessShapes.CarrierStars.datX_table {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i) :
  ∃ (T : PL.N2.Gl.DatX ρ X V0),
    (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × T.Q), PT4.Dm.Star (T.B y v) fun (i : T.I v) ↦ T.A y (T.r v i)) ∧
      ∃ (Z : T.P → (v : G × T.Q) × T.W v → Prop),
        ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (p : T.P) (q : (v : G × T.Q) × T.W v),
          T.A y p ⬝ᵥ T.xx y q.fst q.snd = 0 ↔ Z p q
```

```text
'NamelessShapes.CarrierStars.datX_table' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.SameCuts.RationalCuts`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-rationalcuts), [`NamelessShapes.SameCuts.RegularCoefficients`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-regularcoefficients), [`PL.N2.hv`](VERIFY-DEFINITIONS.md#def-pl-n2-hv), [`PL.N2.FN`](VERIFY-DEFINITIONS.md#def-pl-n2-fn), [`PL.N2.IN`](VERIFY-DEFINITIONS.md#def-pl-n2-in), [`PL.N2.fm`](VERIFY-DEFINITIONS.md#def-pl-n2-fm), [`NamelessShapes.CarrierStars.ClaimsAB`](VERIFY-DEFINITIONS.md#def-namelessshapes-carrierstars-claimsab), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`NamelessShapes.Remarks.KK`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-kk), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`MarkedFacets.LargeLayouts.IsStar`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-isstar), [`NamelessShapes.Remarks.UU`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-uu), [`NamelessShapes.CarrierStars.AllForms`](VERIFY-DEFINITIONS.md#def-namelessshapes-carrierstars-allforms), [`PL.N2.Hosts`](VERIFY-DEFINITIONS.md#def-pl-n2-hosts), [`PL.N2.Gl.DatX`](VERIFY-DEFINITIONS.md#def-pl-n2-gl-datx), [`PT4.Dm.Star`](VERIFY-DEFINITIONS.md#def-pt4-dm-star).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: what `lemma_3_4` and `datX_table` lack is in `lemma_3_4_rational`.
- Reader: `lemma_3_4_rational` SAME: all of (a) and (b) for any `G`-carrier, with `κ` rational in `(0,1)`, rational vectors `a^r_l` with positive entries, `ε` of the printed form, an integer `ω` and regular coefficients of `σ_v`. Its hypotheses are those in force after Section 3.2: `S` is closed and not empty, `|gy| = |y|`, the action is regular, and no reflection of `G` has a fixed point on `S`.
- Reader: `lemma_3_4` WEAKER: it does not say that `κ` and the vectors are rational and that the coefficients of `σ_v` are regular. `datX_table` WEAKER: one table for the new vertices, and each (h_v; I_v) is a star; it does not have the other clauses of (a).
- `ClaimsAB ρ D ω` is the conjunction of the claims (a) and (b) for the cuts `D` and the integer `ω`. The condition `RegularCoefficients` is the one of Section 2.4 on a family of stars. The separate printed property of the vectors `a^r_l` in Section 3.4 (the polyhedron with `d-1+R` facets) is not a clause of the theorem.
- `KK ρ D ω y` is `K_y`, `UU ρ D ω v y` is `U_v[y]`, `hv D ω v y` is `h_v`, `IN D v` is `I_v`, and `CutData` is the record of the choices of `a`, `κ` and `ε`; the printed `m` is `D.k`. `IsStar` contains that the polytope `P_v` is simple and that its facets are given by exactly the forms in `I_v`.
- The theorem says that representatives of the edges exist together with the cuts. The paper fixes any representatives first.
- `NamelessShapes.SameCuts.one_choice`, in the entry on the large hosts of Section 4.2, has the same claims, and the claims of Section 4.2 for the same cuts.

### Section 3.6, equation (3.7)

**Informal statement** (printed text):

> Choose one vertex $v$ in each orbit of $V_0$, and hosts $R_v[y]$, $y\in S$, for the family $\sigma_v$ and a number $N$. For $g\in G$ let
>
> $$R_{gv}[y]=g\,R_v[g^{-1}y].$$
>
> By (G1) the element $g$ is determined by $gv$, so this is a definition, and the $R_{gv}[y]$ are hosts for $\sigma_{gv}$. We name the vertices of $R_{gv}$ that come from the vertex $a$ of $R_v$ by $(gv,a)$. By [MF, Step 4.h], which uses only Lemma 3.4(a), (H1) and (H2), the set
>
> $$\tag{3.7} P_y=K_y\cup\bigcup_{v\in V_0}R_v[y]$$
>
> is a $d$-polytope.

**Status:** proved.

**Lean theorem** `NamelessShapes.PolytopeIsUnion.polytopes_exist` (file `NamelessShapes/PolytopeIsUnion.lean`):

```lean
theorem NamelessShapes.PolytopeIsUnion.polytopes_exist {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V]
  [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (hm3 : 3 ≤ m) (cl : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j) :
  ∃ (D : PL.N2.CutData G X V0) (ω : ℕ),
    NamelessShapes.SameCuts.RationalCuts D ∧
      NamelessShapes.CarrierStars.ClaimsAB ρ D ω ∧
        ∀ (N : ℕ),
          Nonempty (PL.N2.HostSys ρ D ω N) ∧
            ∀ (H : PL.N2.HostSys ρ D ω N),
              Nonempty (PL.N2.Glued H) ∧
                ∀ (P : PL.N2.Glued H) (y : ↑(PT4.Ari.Basic E0 H0)),
                  PU6.IsPolytope (P.P y) ∧
                    (convexHull ℝ) (Set.range (P.P y)) =
                      NamelessShapes.Remarks.KK ρ D ω y ∪
                        ⋃ (g : G), ⋃ (o : H.O), NamelessShapes.PolytopeIsUnion.hostR H y g o
```

```text
'NamelessShapes.PolytopeIsUnion.polytopes_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `3 ≤ m` (named `hm3`)
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Lean theorem** `NamelessShapes.PolytopeIsUnion.polytope_is_union` (file `NamelessShapes/PolytopeIsUnion.lean`):

```lean
theorem NamelessShapes.PolytopeIsUnion.polytope_is_union {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V]
  [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  {D : PL.N2.CutData G X V0} {ω N : ℕ} {H : PL.N2.HostSys ρ D ω N} (P : PL.N2.Glued H) (C : PL.N2.Carrier ρ X V0)
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (cl : NamelessShapes.CarrierStars.ClaimsAB ρ D ω) (y : ↑(PT4.Ari.Basic E0 H0)) :
  (convexHull ℝ) (Set.range (P.P y)) =
      NamelessShapes.Remarks.KK ρ D ω y ∪ ⋃ (g : G), ⋃ (o : H.O), NamelessShapes.PolytopeIsUnion.hostR H y g o ∧
    ∀ (g : G) (o : H.O),
      NamelessShapes.PolytopeIsUnion.hostR H y g o =
          (convexHull ℝ) (Set.range fun (a : (H.host o).U) ↦ P.P y (Sum.inr (g, ⟨o, a⟩))) ∧
        NamelessShapes.PolytopeIsUnion.hostR H y g o ⊆ NamelessShapes.Remarks.UU ρ D ω (g • H.base o) y ∧
          NamelessShapes.PolytopeIsUnion.hostR H y g o ∩ NamelessShapes.Remarks.KK ρ D ω y =
              {z : Fin (m + 1) → ℝ |
                z ∈ NamelessShapes.Remarks.KK ρ D ω y ∧ (PL.N2.hv D ω (g • H.base o) y) (1, z) = 0} ∧
            ∀ (h : G),
              (fun (x : Fin (m + 1) → ℝ) ↦ (↑(ρ h)).mulVec x) '' NamelessShapes.PolytopeIsUnion.hostR H y g o =
                NamelessShapes.PolytopeIsUnion.hostR H (h • y) (h * g) o
```

```text
'NamelessShapes.PolytopeIsUnion.polytope_is_union' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `NamelessShapes.CarrierStars.ClaimsAB ρ D ω` (named `cl`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.SameCuts.RationalCuts`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-rationalcuts), [`NamelessShapes.CarrierStars.ClaimsAB`](VERIFY-DEFINITIONS.md#def-namelessshapes-carrierstars-claimsab), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`NamelessShapes.Remarks.KK`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-kk), [`NamelessShapes.PolytopeIsUnion.hostR`](VERIFY-DEFINITIONS.md#def-namelessshapes-polytopeisunion-hostr), [`PL.N2.Hosts`](VERIFY-DEFINITIONS.md#def-pl-n2-hosts), [`PL.N2.FN`](VERIFY-DEFINITIONS.md#def-pl-n2-fn), [`PL.N2.IN`](VERIFY-DEFINITIONS.md#def-pl-n2-in), [`PL.N2.hv`](VERIFY-DEFINITIONS.md#def-pl-n2-hv), [`PL.N2.fm`](VERIFY-DEFINITIONS.md#def-pl-n2-fm), [`NamelessShapes.Remarks.UU`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-uu), [`PT4Fin.Eh`](VERIFY-DEFINITIONS.md#def-pt4fin-eh).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `polytopes_exist` SAME. `polytope_is_union` alone is WEAKER: that `P_y` is a polytope, and that the cuts and the hosts exist, are hypotheses there. `polytopes_exist` gives them, so the two together cover the text.
- `KK ρ D ω y` is `K_y`, `UU ρ D ω v y` is `U_v[y]`, and `hostR H y g o` is `R_{gv}[y]`, where `v` is the chosen vertex `base o` of the orbit `o`. By (G1) the union over the pairs `(g, o)` is the union over `V_0`. `d` is `m + 1`.
- The table of vertices and facets that the text gives after (3.7) is the next entry.

### Section 3.6, first and second paragraph: one table of vertices and facets

**Informal statement** (printed text):

> The table of vertices and facets does not depend on $y$, so all $P_y$ are realizations of one polytope $P$. Their vertices are regular in $y$, and $gP_y=P_{gy}$.
>
> Since $g(P_y)_a=(P_{gy})_{s(g)a}$ and $P_y,P_{gy}$ have the same faces, $s(g)\in\operatorname{Aut}(P)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.SlopesAndTable.one_table` (file `NamelessShapes/SlopesAndTable.lean`):

```lean
theorem NamelessShapes.SlopesAndTable.one_table {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  (C : PL.N2.Carrier ρ X V0) (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  {D : PL.N2.CutData G X V0} {ω N : ℕ} {H : PL.N2.HostSys ρ D ω N} (P : PL.N2.Glued H) :
  (∀ (y y' : ↑(PT4.Ari.Basic E0 H0)) (F : Set (PL.N2.Nm H)), PT4Fin.IsFacet (P.P y) F ↔ PT4Fin.IsFacet (P.P y') F) ∧
    (∀ (y y' : ↑(PT4.Ari.Basic E0 H0)), PU6.IsCombIso (P.P y) (P.P y') (Equiv.refl (PL.N2.Nm H))) ∧
      (∀ (i : PL.N2.Nm H) (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ P.P y i k) ∧
        (∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)) (i : PL.N2.Nm H),
            (↑(ρ g)).mulVec (P.P y i) = P.P (g • y) ((PL.N2.sg C H g) i)) ∧
          (∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)),
              (fun (x : Fin (m + 1) → ℝ) ↦ (↑(ρ g)).mulVec x) '' (convexHull ℝ) (Set.range (P.P y)) =
                (convexHull ℝ) (Set.range (P.P (g • y)))) ∧
            (∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PU6.IsCombIso (P.P y) (P.P y) (PL.N2.sg C H g)) ∧
              (∀ (g g' : G), PL.N2.sg C H (g * g') = PL.N2.sg C H g * PL.N2.sg C H g') ∧ PL.N2.sg C H 1 = 1
```

```text
'NamelessShapes.SlopesAndTable.one_table' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `one_table` SAME, for a given glued family; that the coordinates of the hosts are regular is a hypothesis there, and that s is injective is not a clause.
- `Glued H` is the record of the polytopes `P_y` for the hosts `H`. That the coordinates of the hosts are regular in `y` is a part of the record of the hosts. That `s` is injective is in the next entry.

### Section 3.6, second paragraph

**Informal statement** (printed text):

> Since $g(P_y)_a=(P_{gy})_{s(g)a}$ and $P_y,P_{gy}$ have the same faces, $s(g)\in\operatorname{Aut}(P)$. The map $s$ is injective, by (G1).

**Status:** proved.

**Lean theorem** `PL.N2.sg_comb` (file `Library/NamelessSpaces/ClassHomeo.lean`):

```lean
theorem PL.N2.sg_comb {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
  {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  {D : PL.N2.CutData G X V0} {ω N : ℕ} [Fintype G] (C : PL.N2.Carrier ρ X V0) {H : PL.N2.HostSys ρ D ω N}
  (P : PL.N2.Glued H) (hn : ∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y) (g : G) (y : ↑S) :
  PU6.IsCombIso (P.P y) (P.P y) (PL.N2.sg C H g)
```

```text
'PL.N2.sg_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `∀ (g : G) (y : ↑S), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)

**Lean theorem** `PL.N2.Ex.sg_inj` (file `Library/NamelessSpaces/SetupExists.lean`):

```lean
theorem PL.N2.Ex.sg_inj {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0) (y0 : ↑(PT4.Ari.Basic E0 H0))
  {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) : Function.Injective (PL.N2.sg C H)
```

```text
'PL.N2.Ex.sg_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `PL.N2.Carrier ρ X V0` (named `C`)

**Definitions of the project:** [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `sg_comb` SAME and `sg_inj` SAME.
- One theorem for each claim. `sg_comb` has the reduction `|gy| = |y|` of Section 3.2 as a hypothesis.

### Section 4.2, first paragraph: the large hosts

**Informal statement** (printed text):

> Fix a vertex $v_0\in V_0$. For the other orbits of $V_0$ we choose the hosts first, in any way.
>
> Hence there are numbers $f$, $b$ and $N_0$ such that the family $\sigma_{v_0}$ has for each $N_*\ge N_0$ hosts with a large layout with the numbers $(N_*,b,f)$. We choose such hosts at $v_0$ and carry them to the orbit $Gv_0$.

**Status:** proved.

**Lean theorem** `NamelessShapes.SameCuts.one_choice` (file `NamelessShapes/SameCuts.lean`):

```lean
theorem NamelessShapes.SameCuts.one_choice {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl : IsClosed (PT4.Ari.Basic E0 H0))
  (hne : (PT4.Ari.Basic E0 H0).Nonempty) (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j) :
  ∃ (D : PL.N2.CutData G X V0) (ω : ℕ),
    NamelessShapes.SameCuts.RationalCuts D ∧
      (∀ v ∈ V0,
          NamelessShapes.SameCuts.RegularCoefficients (PL.N2.hv D ω v) ∧
            ∀ p ∈ PL.N2.IN D v, NamelessShapes.SameCuts.RegularCoefficients (PL.N2.fm ρ D p)) ∧
        NamelessShapes.CarrierStars.ClaimsAB ρ D ω ∧ NamelessShapes.LargeLayoutHosts.LargeHosts C D ω
```

```text
'NamelessShapes.SameCuts.one_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Lean theorem** `NamelessShapes.LargeLayoutHosts.large_hosts_with_layout` (file `NamelessShapes/LargeLayoutHosts.lean`):

```lean
theorem NamelessShapes.LargeLayoutHosts.large_hosts_with_layout {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V]
  [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0),
    Nonempty (PL.N2.HostSys ρ D 40 0) ∧
      ∀ (H₁ : PL.N2.HostSys ρ D 40 0) (o₀ : H₁.O),
        ∃ (f : ℕ) (k : ℕ) (N₀ : ℕ),
          1 ≤ f ∧
            ∀ (N : ℕ),
              N₀ ≤ N →
                ∃ (R :
                  PL.N2.Hosts (PT4.Ari.Basic E0 H0) (PL.N2.hv D 40 (H₁.base o₀))
                    (fun (p : ↑(PL.N2.IN D (H₁.base o₀))) (y : ↑(PT4.Ari.Basic E0 H0)) ↦ PL.N2.fm ρ D (↑p) y) 0),
                  N < Nat.card ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).U ∧
                    ∃ (h : PL.N2.Ex.Host r) (a :
                      Fin (h.N + 101 + h.f) → ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).U) (b :
                      Fin (h.N + 101) → ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).U) (s :
                      Fin r → ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).U) (s' :
                      Fin r → ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).U),
                      h.N = N ∧
                        h.f = f ∧
                          MarkedFacets.LargeLayouts.IsLargeLayout
                              (fun
                                  (φ :
                                    Option ↑(PL.N2.IN D ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).base o₀)) ⊕
                                      ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).K) ↦
                                ∃ (o :
                                  Option ↑(PL.N2.IN D ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).base o₀))),
                                  φ = Sum.inl o)
                              ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
                            Nonempty (PL.N2.Glued (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)) ∧
                              Function.Injective (PL.N2.sg C (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)) ∧
                                ∀ (P : PL.N2.Glued (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)),
                                  (∀
                                      (φ :
                                        Option
                                            ↑(PL.N2.IN D
                                                ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).base o₀)) ⊕
                                          ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).K)
                                      (t : Fin (h.N + 101 + h.f)) (c : Fin (h.N + 101)) (J : Finset (Fin r)),
                                      MarkedFacets.LargeLayouts.ContainsCorner
                                          ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).inc a b s s' φ t
                                          c J →
                                        ∃ (q : ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).K),
                                          φ = Sum.inr q ∧
                                            ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)),
                                              PT4Fin.IsFacet (P.P y)
                                                (PL.N2.FQ (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R) g o₀ q)) ∧
                                    ∃ (L :
                                      PL.N2.Ex.Large h G (PL.N2.Nm (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R))
                                        (P.P y₀) k),
                                      (∀ (g : G),
                                          L.act g = PL.N2.sg C (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R) g) ∧
                                        (∀ (g : G) (t : Fin h.nA),
                                            L.lg (g, PL.N2.Ex.Host.U.a t) = Sum.inr (g, ⟨o₀, a t⟩)) ∧
                                          (∀ (g : G) (c : Fin h.nB),
                                              L.lg (g, PL.N2.Ex.Host.U.b c) = Sum.inr (g, ⟨o₀, b c⟩)) ∧
                                            (∀ (g : G) (i : Fin r),
                                                L.lg (g, PL.N2.Ex.Host.U.c i true) = Sum.inr (g, ⟨o₀, s i⟩)) ∧
                                              (∀ (g : G) (i : Fin r),
                                                  L.lg (g, PL.N2.Ex.Host.U.c i false) = Sum.inr (g, ⟨o₀, s' i⟩)) ∧
                                                NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.LargeLayoutHosts.large_hosts_with_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`NamelessShapes.SameCuts.RationalCuts`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-rationalcuts), [`NamelessShapes.SameCuts.RegularCoefficients`](VERIFY-DEFINITIONS.md#def-namelessshapes-samecuts-regularcoefficients), [`PL.N2.hv`](VERIFY-DEFINITIONS.md#def-pl-n2-hv), [`PL.N2.FN`](VERIFY-DEFINITIONS.md#def-pl-n2-fn), [`PL.N2.IN`](VERIFY-DEFINITIONS.md#def-pl-n2-in), [`PL.N2.fm`](VERIFY-DEFINITIONS.md#def-pl-n2-fm), [`NamelessShapes.CarrierStars.ClaimsAB`](VERIFY-DEFINITIONS.md#def-namelessshapes-carrierstars-claimsab), [`NamelessShapes.LargeLayoutHosts.LargeHosts`](VERIFY-DEFINITIONS.md#def-namelessshapes-largelayouthosts-largehosts), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Hosts`](VERIFY-DEFINITIONS.md#def-pl-n2-hosts), [`NamelessShapes.LargeLayoutHosts.putHost`](VERIFY-DEFINITIONS.md#def-namelessshapes-largelayouthosts-puthost), [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`MarkedFacets.LargeLayouts.IsLargeLayout`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-islargelayout), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`MarkedFacets.LargeLayouts.ContainsCorner`](VERIFY-DEFINITIONS.md#def-markedfacets-largelayouts-containscorner), [`PT4Fin.IsFacet`](VERIFY-DEFINITIONS.md#def-pt4fin-isfacet), [`PL.N2.FQ`](VERIFY-DEFINITIONS.md#def-pl-n2-fq), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`PL.N2.Ex.Host.nA`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.U`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-u), [`PL.N2.Ex.Host.nB`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-nb), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `one_choice` STRONGER: one choice of the cuts and one `ω` give all of Lemma 3.4 and the large hosts at `v_0`; also the glued polytope and Aut(P) = s(G) at each point `y_0`.
- Reader: `large_hosts_with_layout` STRONGER: it gives also the glued polytope and, at the given point, Aut(P) = s(G).
- `H₁` is the choice of hosts at the other orbits, `o₀` is the orbit of `v_0`, and `putHost H₁ o₀ R` puts the hosts `R` at this orbit. `IsLargeLayout` has the conditions (L1) to (L8). The number `b` of the text is `k` in the theorem.
- In `one_choice` the numbers `f`, `k`, `N₀` and the hosts are chosen before the point `y₀`, as in the paper. `LargeHosts C D ω` is the claim for the cuts `D` and the integer `ω`; `RationalCuts`, `RegularCoefficients` and `ClaimsAB` are in the entry on Lemma 3.4 for a `G`-carrier. One number `k` serves for the printed `b` and as the bound for the number of the other facets.
- The matrices of `G` have entries that are regular on `S`, as after the reductions of Section 3.2, and `ω = 40`.

### Section 4.2, (4.1) and its converse

**Informal statement** (printed text):

> $\alpha$ maps the set of all cube vertices to itself and the set of all sides to itself.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `three_kinds` SAME, for each polytope with the hypotheses `Large` and `Facts`. `steps_ex` alone WEAKER: it says only that these two hypotheses hold for the glued polytope with large hosts, and none of the five steps. `steps_for_the_polytope` has the steps for this polytope.
- The theorem has two hypotheses: `Large`, the glued polytope with its large hosts, and `Facts`, the list of facts on the hosts. The library proves that both hold together, with one number `b`, for the glued polytope of a carrier: `PL.N2.Ex.steps_ex` in `Library/NamelessSpaces/ExactSetup.lean`.
- `NamelessShapes.Remarks.steps_for_the_polytope` in `StepsForTheHosts.lean` has this step for the printed polytope, with no hypothesis on hosts. Its statement is in the entry for Section 4.2, equation (4.1).

### Section 4.2, last line

**Informal statement** (printed text):

> So $\alpha=s(g)$, and the proof of Theorem D is complete.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.steps_for_the_polytope` (file `NamelessShapes/StepsForTheHosts.lean`):

```lean
theorem NamelessShapes.Remarks.steps_for_the_polytope {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j)
  (y₀ : ↑(PT4.Ari.Basic E0 H0)) :
  ∃ (D : PL.N2.CutData G X V0) (b : ℕ) (N₀ : ℕ),
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ (h : PL.N2.Ex.Host r) (H : PL.N2.HostSys ρ D 40 0),
          h.N = N ∧
            h.Facts b ∧
              N < Nat.card (PL.N2.Nm H) ∧
                Nonempty (PL.N2.Glued H) ∧
                  Function.Injective (PL.N2.sg C H) ∧
                    ∀ (P : PL.N2.Glued H),
                      ∃ (L : PL.N2.Ex.Large h G (PL.N2.Nm H) (P.P y₀) b),
                        (∀ (g : G), L.act g = PL.N2.sg C H g) ∧ NamelessShapes.Remarks.SectionFourTwo L
```

```text
'NamelessShapes.Remarks.steps_for_the_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Lean theorem** `PL.N2.Ex.exact_ex` (file `Library/NamelessSpaces/SetupExists.lean`):

```lean
theorem PL.N2.Ex.exact_ex {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (cl' : IsClosed (PT4.Ari.Basic E0 H0))
  (hne : (PT4.Ari.Basic E0 H0).Nonempty) (C : PL.N2.Carrier ρ X V0) (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i)
  (ρr : ∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j) :
  ∃ (D : PL.N2.CutData G X V0) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ D 40 0),
          N < Nat.card (PL.N2.Nm H) ∧
            Nonempty (PL.N2.Glued H) ∧
              ∀ (P : PL.N2.Glued H),
                (∀ (y0 : ↑(PT4.Ari.Basic E0 H0)) (w : PT4.G.Real (P.P y0)),
                    ∃! y : ↑(PT4.Ari.Basic E0 H0), PU6.IsProjIso (P.P y) (↑w) (Equiv.refl (PL.N2.Nm H))) ∧
                  ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (α : Equiv.Perm (PL.N2.Nm H)),
                    PU6.IsCombIso (P.P y) (P.P y) α ↔ ∃ (g : G), α = PL.N2.sg C H g
```

```text
'PL.N2.Ex.exact_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `PL.N2.Carrier ρ X V0` (named `C`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ (g : G) (i j : Fin (r + 3 + 1)), PT4.Fp.Reg E0 H0 fun (x : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(ρ g) i j` (named `ρr`)

**Lean theorem** `PL.N2.Ex.exact_setup` (file `Library/NamelessSpaces/SetupExists.lean`):

```lean
theorem PL.N2.Ex.exact_setup {r n : ℕ} {G : Type} [Group G] [Fintype G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
  [MulAction G ↑(PT4.Ari.Basic E0 H0)] (cl' : IsClosed (PT4.Ari.Basic E0 H0)) (hne : (PT4.Ari.Basic E0 H0).Nonempty)
  (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)) (ρi : Function.Injective ⇑ρ)
  (nf : PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0))
  (hn : ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y)
  (ga : ∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i) (κ : ℝ) (j : Fin n)
  (hj : ∀ y ∈ PT4.Ari.Basic E0 H0, y j = κ) (hK : ∀ (g : G) (i k : Fin (r + 3 + 1)), ↑(ρ g) i k ∈ ℚ⟮κ⟯) :
  ∃ (V : Type) (x : Fintype V) (x_1 : MulAction G V) (X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ) (V0 :
    Set V) (C : PL.N2.Carrier ρ X V0) (D : PL.N2.CutData G X V0) (N0 : ℕ),
    ∀ (N : ℕ),
      N0 ≤ N →
        ∃ (H : PL.N2.HostSys ρ D 40 0) (P : PL.N2.Glued H),
          N < Nat.card (PL.N2.Nm H) ∧
            (∀ (y0 : ↑(PT4.Ari.Basic E0 H0)), Nonempty (PT4.G.Cls (P.P y0) ≃ₜ ↑(PT4.Ari.Basic E0 H0))) ∧
              Function.Injective (PL.N2.sg C H) ∧
                ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (α : Equiv.Perm (PL.N2.Nm H)),
                  PU6.IsCombIso (P.P y) (P.P y) α ↔ ∃ (g : G), α = PL.N2.sg C H g
```

```text
'PL.N2.Ex.exact_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `IsClosed (PT4.Ari.Basic E0 H0)` (named `cl'`)
  - `(PT4.Ari.Basic E0 H0).Nonempty` (named `hne`)
  - `Function.Injective ⇑ρ` (named `ρi`)
  - `PL.N2.NoFix ρ (PT4.Ari.Basic E0 H0)` (named `nf`)
  - `∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)), PL.N2.nsq ↑(g • y) = PL.N2.nsq ↑y` (named `hn`)
  - `∀ (g : G) (i : Fin n), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ ↑(g • y) i` (named `ga`)
  - `∀ y ∈ PT4.Ari.Basic E0 H0, y j = κ` (named `hj`)
  - `∀ (g : G) (i k : Fin (r + 3 + 1)), ↑(ρ g) i k ∈ ℚ⟮κ⟯` (named `hK`)

**Definitions of the project:** [`PT4.Ari.Basic`](VERIFY-DEFINITIONS.md#def-pt4-ari-basic), [`PL.N2.Carrier`](VERIFY-DEFINITIONS.md#def-pl-n2-carrier), [`PL.N2.NoFix`](VERIFY-DEFINITIONS.md#def-pl-n2-nofix), [`PL.N2.nsq`](VERIFY-DEFINITIONS.md#def-pl-n2-nsq), [`PT4.Fp.Reg`](VERIFY-DEFINITIONS.md#def-pt4-fp-reg), [`PL.N2.CutData`](VERIFY-DEFINITIONS.md#def-pl-n2-cutdata), [`PL.N2.Ex.Host`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host), [`PL.N2.HostSys`](VERIFY-DEFINITIONS.md#def-pl-n2-hostsys), [`PL.N2.Ex.Host.Facts`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-host-facts), [`PL.N2.Nm`](VERIFY-DEFINITIONS.md#def-pl-n2-nm), [`PL.N2.Glued`](VERIFY-DEFINITIONS.md#def-pl-n2-glued), [`PL.N2.sg`](VERIFY-DEFINITIONS.md#def-pl-n2-sg), [`PL.N2.Ex.Large`](VERIFY-DEFINITIONS.md#def-pl-n2-ex-large), [`NamelessShapes.Remarks.SectionFourTwo`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-sectionfourtwo), [`PT4.G.Real`](VERIFY-DEFINITIONS.md#def-pt4-g-real), [`PU6.IsProjIso`](VERIFY-DEFINITIONS.md#def-pu6-isprojiso), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PU6.IsCombIso`](VERIFY-DEFINITIONS.md#def-pu6-iscombiso), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `exact_ex` SAME: the automorphisms are exactly the `s(g)`, for all polytopes `P_y` of the chosen hosts. `exact_setup` WEAKER than "the proof of Theorem D is complete": missing are the marked faces, the equivariance (i), the isometries (ii) and property (iv). `theorem_D_basic_marks` has them.
- `steps_for_the_polytope` (statement above) has it at one point `y_0`. `exact_ex` has it for all polytopes `P_y` of the chosen hosts and all `y`. `exact_setup` says it for each group and each set as after the reductions of Section 3.2, with `s` injective and the shape space with names homeomorphic to `S`.
- Theorem D itself is `theorem_D_basic_marks` in `BasicMarks.lean`.

### Section 7, first paragraph

**Informal statement** (printed text):

> So $T_1=[0,1)$, $T_2$ is an open interval, and $T_3$ is an open letter $\mathsf Y$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.stars` (file `NamelessShapes/SmallClaims.lean`):

```lean
theorem NamelessShapes.Remarks.stars :
  Nonempty (NamelessShapes.Challenge.Star 1 ≃ₜ ↑(Set.Ico 0 1)) ∧
    Nonempty (NamelessShapes.Challenge.Star 2 ≃ₜ ↑(Set.Ioo 0 1)) ∧
      ∃ (H : NamelessShapes.Challenge.Star 3 ≃ₜ ↑NamelessShapes.Remarks.letterY),
        ∀ (k : Fin 3) (t : ↑(Set.Ico 0 1)),
          ↑(H (NamelessShapes.Remarks.onLeg k t)) = ↑t • NamelessShapes.Remarks.tip k
```

```text
'NamelessShapes.Remarks.stars' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Lean theorem** `NamelessShapes.Remarks.star_two` (file `NamelessShapes/SmallClaims.lean`):

```lean
theorem NamelessShapes.Remarks.star_two :
  ∃ (H : NamelessShapes.Challenge.Star 2 ≃ₜ ↑(Set.Ioo (-1) 1)),
    (∀ (t : ↑(Set.Ico 0 1)), ↑(H (NamelessShapes.Remarks.onLeg 0 t)) = ↑t) ∧
      ∀ (t : ↑(Set.Ico 0 1)), ↑(H (NamelessShapes.Remarks.onLeg 1 t)) = -↑t
```

```text
'NamelessShapes.Remarks.star_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions in front of the statement: none. Lean lists none.

**Definitions of the project:** [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star), [`NamelessShapes.Remarks.letterY`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-lettery), [`NamelessShapes.Remarks.onLeg`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-onleg), [`NamelessShapes.Remarks.tip`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-tip).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- The open interval is `(0,1)` in `stars` and `(-1,1)` in `star_two`. The letter is the union of three half-open segments in the plane with one common end.

### not printed in this form (Section 8): at most 2^d vertices

**Informal statement** (printed text):

What the paper has there:

> Let $d\ge4$, let $G\subset O(d)$ be the group of all signed permutations of the coordinates, and let $S$ be a point. [...] By Corollary 8.4 there is no such polytope, whatever the number of its vertices. So Theorem D is false without (1.1), for every $d\ge4$.

**Status:** proved.

**Lean theorem** `PL.N2.NoRef.point_bound` (file `Library/NamelessSpaces/NeedNoref.lean`):

```lean
theorem PL.N2.NoRef.point_bound {V : Type} {d : ℕ} (hd : 1 ≤ d) {G : Type} [Group G]
  (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) (hρ : ∀ (i : Fin d), ∃ (g : G), ρ g = PL.N2.NoRef.flipI i) {S : Type}
  [TopologicalSpace S] [CompactSpace S] [Subsingleton S] [Nonempty S] [MulAction G S] [Fintype V] {v : V → Fin d → ℝ}
  (hv : PU6.IsPolytope v) (s : G → Equiv.Perm V) (Θ : PT4.G.Cls v ≃ₜ S) (hW : PT4.Syd.Geo ρ S v s Θ) :
  Fintype.card V ≤ 2 ^ d
```

```text
'PL.N2.NoRef.point_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `1 ≤ d` (named `hd`)
  - `∀ (i : Fin d), ∃ (g : G), ρ g = PL.N2.NoRef.flipI i` (named `hρ`)
  - `CompactSpace S` (instance)
  - `Subsingleton S` (instance)
  - `Nonempty S` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `PT4.Syd.Geo ρ S v s Θ` (named `hW`)

**Definitions of the project:** [`PT4.Abs.Ed`](VERIFY-DEFINITIONS.md#def-pt4-abs-ed), [`PL.N2.NoRef.flipI`](VERIFY-DEFINITIONS.md#def-pl-n2-noref-flipi), [`PU6.IsPolytope`](VERIFY-DEFINITIONS.md#def-pu6-ispolytope), [`PT4.G.Cls`](VERIFY-DEFINITIONS.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY-DEFINITIONS.md#def-pt4-g-insttopologicalspacecls), [`PT4.Syd.Geo`](VERIFY-DEFINITIONS.md#def-pt4-syd-geo).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `point_bound` SAME as the bound in this passage. The paper does not print the bound.
- The paper uses Corollary 8.4. This theorem is another way to the same conclusion: a polytope $P$ with the properties in Theorem D for these data has at most $2^d$ vertices.
- `point_bound` is this bound: it holds for each `d ≥ 1`, each group whose image contains the changes of the signs of single coordinates, and a space `S` of one point. The permutations of the coordinates are not needed.
- The step under it is `sign_bound` in the same file, for a compact shape space with names and one realization whose vertices are permuted by the changes of signs. It had no reading of its own, so it is not listed.
- The last printed sentence is `NamelessShapes.condition_needed` above.

### not printed in this form (proof of Corollary 8.4): a cross-polytope or a cube

**Informal statement** (printed text):

What the paper has there:

> Hence the vertices are the points $\pm ce_i$ for some $c>0$. [...] By symmetry the vertices are the points $(\pm c,\dots,\pm c)$.

**Status:** proved.

**Lean theorem** `NamelessShapes.Remarks.cross_polytope_or_cube` (file `NamelessShapes/CrossPolytopeOrCube.lean`):

```lean
theorem NamelessShapes.Remarks.cross_polytope_or_cube {V : Type} [Finite V] {d : ℕ} (hd : 1 ≤ d) {v : V → Fin d → ℝ}
  (hv : NamelessShapes.Challenge.IsPolytope v) (hK : CompactSpace (NamelessShapes.Challenge.ShapeSpace v))
  (w : NamelessShapes.Challenge.Realization v) (hG : NamelessShapes.Remarks.SignedPermutationsKeep ↑w) :
  (Nat.card V = 2 * d ∧
      ∃ (c : ℝ), 0 < c ∧ Set.range ↑w = {x : Fin d → ℝ | ∃ (i : Fin d), x = Pi.single i c ∨ x = Pi.single i (-c)}) ∨
    Nat.card V = 2 ^ d ∧ ∃ (c : ℝ), 0 < c ∧ Set.range ↑w = {x : Fin d → ℝ | ∀ (i : Fin d), x i = c ∨ x i = -c}
```

```text
'NamelessShapes.Remarks.cross_polytope_or_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `1 ≤ d` (named `hd`)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `CompactSpace (NamelessShapes.Challenge.ShapeSpace v)` (named `hK`)
  - `NamelessShapes.Remarks.SignedPermutationsKeep ↑w` (named `hG`)

**Definitions of the project:** [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Remarks.SignedPermutationsKeep`](VERIFY-DEFINITIONS.md#def-namelessshapes-remarks-signedpermutationskeep).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `cross_polytope_or_cube` STRONGER than the second paragraph of the proof of Corollary 8.4: it holds for each `d ≥ 1` and also counts the vertices.
- In the paper these are two steps of the proof of Corollary 8.4, for a compact shape space. The Lean theorem states both cases as one result, and it holds for each `d ≥ 1`. It gives the set of the vertices and their number, `2d` or `2^d`.

### text after Question 9.6 (a marked face that is kept)

**Informal statement** (printed text):

> Let $H$ be the group of the elements that fix $y$ and preserve a given marked face. Then $H$ fixes a vector other than $0$, namely the vector from the centre of mass of the vertices of $W(y)$ to that of the vertices of the face. Indeed, $H$ permutes the vertices of $W(y)$ and those of the face, so it fixes both centres. They are different, because some affine function is $0$ on the face and positive at all other vertices. For example, $-1$ is not in $H$. If the face is a facet, only $1\in H$ fixes each vertex of it, because such an element fixes also the centre of mass of all vertices, which is not in the hyperplane of the facet.

**Status:** proved.

**Lean theorem** `NamelessShapes.Reflections.kept_face_centres` (file `NamelessShapes/KeptFaceCentres.lean`):

```lean
theorem NamelessShapes.Reflections.kept_face_centres {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d)
  {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin d → ℝ)
  (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (W : S → NamelessShapes.Challenge.Realization v) (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (y : S)
  (Z : Finset V) (hZ : NamelessShapes.Challenge.IsFace v ↑Z) (h0 : Z.Nonempty) (h1 : Z ≠ Finset.univ) :
  NamelessShapes.Reflections.centre (↑(W y)) Z - NamelessShapes.Reflections.centre (↑(W y)) Finset.univ ≠ 0 ∧
    ∀ (h : G),
      h • y = y →
        ⇑↑(s h) '' ↑Z = ↑Z →
          (ρ h)
                (NamelessShapes.Reflections.centre (↑(W y)) Z -
                  NamelessShapes.Reflections.centre (↑(W y)) Finset.univ) =
              NamelessShapes.Reflections.centre (↑(W y)) Z - NamelessShapes.Reflections.centre (↑(W y)) Finset.univ ∧
            ¬∀ (x : EuclideanSpace ℝ (Fin d)), (ρ h) x = -x
```

```text
'NamelessShapes.Reflections.kept_face_centres' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Challenge.IsFace v ↑Z` (named `hZ`)
  - `Z.Nonempty` (named `h0`)
  - `Z ≠ Finset.univ` (named `h1`)

**Lean theorem** `NamelessShapes.Reflections.kept_facet_faithful` (file `NamelessShapes/KeptFaceCentres.lean`):

```lean
theorem NamelessShapes.Reflections.kept_facet_faithful {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d)
  {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
  (hv : NamelessShapes.Challenge.IsPolytope v) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (W : S → NamelessShapes.Challenge.Realization v)
  (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (y : S) (Z : Set V)
  (hZ : NamelessShapes.Challenge.IsFacet v Z) (h : G) (hy : h • y = y)
  (hf : ∀ a ∈ Z, (ρ h) (NamelessShapes.Challenge.point (↑(W y) a)) = NamelessShapes.Challenge.point (↑(W y) a)) :
  h = 1
```

```text
'NamelessShapes.Reflections.kept_facet_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsPolytope v` (named `hv`)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Challenge.IsFacet v Z` (named `hZ`)
  - `h • y = y` (named `hy`)
  - `∀ a ∈ Z, (ρ h) (NamelessShapes.Challenge.point (↑(W y) a)) = NamelessShapes.Challenge.point (↑(W y) a)` (named `hf`)

**Lean theorem** `NamelessShapes.Reflections.kept_face` (file `NamelessShapes/KeptFace.lean`):

```lean
theorem NamelessShapes.Reflections.kept_face {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d) {S : Type}
  [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
  (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ S)
  (W : S → NamelessShapes.Challenge.Realization v) (H : NamelessShapes.Challenge.IsEquivariant ρ v s Θ W) (y : S)
  (Z : Set V) (hZ : NamelessShapes.Challenge.IsFace v Z) (h0 : Z.Nonempty) (h1 : Z ≠ Set.univ) :
  ∃ (z : EuclideanSpace ℝ (Fin d)), z ≠ 0 ∧ ∀ (h : G), h • y = y → ⇑↑(s h) '' Z = Z → (ρ h) z = z
```

```text
'NamelessShapes.Reflections.kept_face' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems taken as hypotheses: **none**. Lean lists no hypothesis of this kind.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `NamelessShapes.Challenge.IsEquivariant ρ v s Θ W` (named `H`)
  - `NamelessShapes.Challenge.IsFace v Z` (named `hZ`)
  - `Z.Nonempty` (named `h0`)
  - `Z ≠ Set.univ` (named `h1`)

**Definitions of the project:** [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsFace`](VERIFY.md#def-namelessshapes-challenge-isface), [`NamelessShapes.Reflections.centre`](VERIFY-DEFINITIONS.md#def-namelessshapes-reflections-centre), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: what `kept_face` lacks, the name of the fixed vector, is in `kept_face_centres`.
- Reader: `kept_face_centres` SAME as the sentences on the vector and on `-1`. `kept_facet_faithful` SAME as the sentence on a facet. `kept_face` is a weaker form that does not name the vector.
- The theorems hold for each proper non-empty face `Z`, not only for a marked one.

### published theorem assumed in the text after Theorem A

**Informal statement** (printed text):

> In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a $4$-polytope. The same holds for every closed surface, because closed surfaces can be triangulated by a theorem of Radó [Rad25, §3].

**Status:** hypothesis.

**Lean definition** `NamelessShapes.Remarks.SurfacesAreTriangulable` (file `NamelessShapes/ClosedSurfaces.lean`):

```lean
def NamelessShapes.Remarks.SurfacesAreTriangulable : Prop :=
∀ (X : Type) [inst : TopologicalSpace X],
  NamelessShapes.Remarks.IsClosedSurface X →
    ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)),
      NamelessShapes.Challenge.IsComplex K ∧
        (∀ F ∈ K, F.card ≤ 2 + 1) ∧ Nonempty (X ≃ₜ ↑(NamelessShapes.Challenge.space K))
```

```text
'NamelessShapes.Remarks.SurfacesAreTriangulable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Differences from the print, and notes** (from `CORRESPONDENCE.md`):

- Reader: `SurfacesAreTriangulable` SAME as the cited theorem that closed surfaces can be triangulated. It is a definition, used as a hypothesis, and not a theorem.
- Closed surfaces: `closed_surface` has the published theorem that closed surfaces can be triangulated as the named hypothesis `rado`: a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`. Source: T. Radó, *Über den Begriff der Riemannschen Fläche*, Acta Sci. Math. (Szeged) 2 (1925), 101-121, Section 3, which the paper cites here; see also A. Hatcher, *The Kirby torus trick for surfaces*, arXiv:1312.3518v3. It has no Lean proof here.
- Reader: `closed_surface` WEAKER than the sentence, only because of this hypothesis. The conclusion is at least the printed one: more than `N` vertices, and the surface can have more than one component.
- Finite graphs: `finite_graph` is the printed sentence for each finite graph with vertices `V`, edges `E` and end points `s e`, `t e` of the edge `e`. Loops, multiple edges, vertices without an edge and more than one component are allowed; "non-empty" means that `V` is not empty. The space of the graph is the quotient of the disjoint union of the vertices and one interval `[0,1]` for each edge, with the quotient topology. The number `N` is not in the print.
- `finite_graph_is_complex`: two new vertices on each edge make the graph a complex of dimension at most `1`. The rest is the case `n = 1`, `L` empty, `d = 4` of part (ii) of `theorem_A_full` (see Theorem A), in the form `dimension_four_complex` of the entry before.
- Reader: `finite_graph` STRONGER: loops and multiple edges are allowed, and the polytope has more than `N` vertices for each `N`. `finite_graph_is_complex` STRONGER: it is for all finite multigraphs; it has no printed statement of its own.
