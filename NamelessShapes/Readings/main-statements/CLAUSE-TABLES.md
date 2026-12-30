# Clause tables, items I001 to I027

## I001: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $k,\ell,N$ natural, $1\le\ell\le k$, $d\ge4$ | `∀ d, 4 ≤ d → ∀ N k l, 1 ≤ l → l ≤ k →` | yes |
| There is a $d$-polytope with more than $N$ vertices | `∃ V, Fintype V, v, N < card V ∧ D3 v`; D3 = `affineSpan (range v) = ⊤ ∧ ConvexIndependent v` | yes |
| exactly $k$ projective classes with names | `Nat.card (D6 v) = k ∧ Finite (D6 v)`; D6 = quotient of the realizations D5 by D4 with the identity bijection | yes |
| exactly $\ell$ classes without names | `Nat.card (D7 v) = l ∧ Finite (D7 v)`; D7 = quotient by D4 after some bijection of the names | yes |
| No other pairs of finite numbers occur, in any dimension | second conjunct: `∀ d V v, D3 v → ∀ k l, Finite (D6 v) → card (D6 v) = k → card (D7 v) = l → 1 ≤ l ∧ l ≤ k` | yes |

## I002: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $T_m$, $m\ge1$ | `∀ m, 1 ≤ m →`; D8 m = `Fin m × [0,1)` with the points 0 identified | yes |
| (i) $m$ odd: no polytope of any dimension has an open subset of $\mathcal M(P)$ homeomorphic to $T_m$ | `Odd m → ∀ d V v, D3 v → ∀ U, IsOpen U → IsEmpty (U ≃ₜ D8 m)` | yes |
| In particular $\mathcal M(P)$ is never homeomorphic to $[0,1]$ | `∀ d V v, D3 v → IsEmpty (D6 v ≃ₜ Set.Icc 0 1)` | yes |
| (ii) $m$ even, each $d\ge4$, each $N$: a $d$-polytope with more than $N$ vertices and $\mathcal M(P)\cong T_m$ | `Even m → ∀ d, 4 ≤ d → ∀ N, ∃ V v, N < card V ∧ D3 v ∧ Nonempty (D6 v ≃ₜ D8 m)` | yes |
| (iii) every $m$, each $d\ge4$, each $N$: there is $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong T_m$ | `∀ d, 4 ≤ d → ∀ N, (∃ V v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ D8 m))` | yes |
| (iii) and there is $P'$ with more than $N$ vertices and $\mathcal M_0(P')\cong[0,1]$ | `∃ V v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ Set.Icc 0 1)` | yes |

## I003: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$ | `4 ≤ d` | yes |
| $G$ a finite subgroup of $O(d)$ | `[Group G] [Finite G] (ρ : G →* D7 d)`, `Function.Injective ρ`; D7 d = linear isometries of Euclidean space | yes |
| $k\ge1$ | `1 ≤ k` | yes |
| $k$ is even or $G$ contains no reflection | `Even k ∨ ∀ g, ¬D6 (ρ g)`; D6 = reflection in the hyperplane orthogonal to some `a ≠ 0` | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices | `∀ N, ∃ V v, N < card V ∧ D4 v` | yes |
| exactly $k$ projective classes with names | `Nat.card (D9 v) = k` (finite, since `1 ≤ k`) | yes |
| an automorphism group isomorphic to $G$ | `Nonempty (G ≃* D1 v)`; D1 = permutations that keep faces in both directions | yes |

## I004: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $k,\ell,N$ natural, $1\le\ell\le k$, $d\ge4$ | `∀ d, 4 ≤ d → ∀ N k l, 1 ≤ l → l ≤ k →` | yes |
| There is a $d$-polytope with more than $N$ vertices | `∃ V, Fintype V, v, N < card V ∧ D3 v`; D3 = `affineSpan (range v) = ⊤ ∧ ConvexIndependent v` | yes |
| exactly $k$ projective classes with names | `Nat.card (D6 v) = k ∧ Finite (D6 v)`; D6 = quotient of the realizations D5 by D4 with the identity bijection | yes |
| exactly $\ell$ classes without names | `Nat.card (D7 v) = l ∧ Finite (D7 v)`; D7 = quotient by D4 after some bijection of the names | yes |
| No other pairs of finite numbers occur, in any dimension | second conjunct: `∀ d V v, D3 v → ∀ k l, Finite (D6 v) → card (D6 v) = k → card (D7 v) = l → 1 ≤ l ∧ l ≤ k` | yes |

Notation: extra brackets around a binder only; same meaning.

## I005: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $G$ a finite subgroup of $O(d)$ | `4 ≤ d`, `[Finite G] (ρ : G →* D14 d)`, `Function.Injective ρ` | yes |
| $G$ acts on a non-empty basic set $S$ by basic maps | `[MulAction G S]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| (1.1) no element of $G$ that is a reflection fixes a point of $S$ | `∀ g, D12 (ρ g) → ∀ y, g • y ≠ y` | yes |
| $G$ acts on a finite set $J$, can be empty; only $1$ fixes an element | `[Finite J] [MulAction G J]`, `∀ h j, h • j = j → h = 1` | yes |
| $\Phi_j$ a polytope of dimension less than $d$ | `r j < d`, `D10 (φ j)` | yes |
| $F_j(y)$ realizations of $\Phi_j$, coordinates basic maps on $S$ | `F : (j : J) → S → D15 (φ j)`; `D4 (fun y _ => F j y i a)` for all j, i, a | yes |
| $\Phi_{hj}=\Phi_j$ | `eI`, `er` and `φ (h • j) i a = φ j (cast i) (cast a)` | yes |
| (1.2) $F_{hj}(hy)=F_j(y)$ | `F (h • j) (h • y) i a = F j y (cast i) (cast a)` | yes |
| For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, $s$, $\Theta$, $W$, $e_j$ | `∀ N, ∃ V v (s : G ≃* D2 v) (Θ : D16 v ≃ₜ S) (W : S → D15 v) (e : (j : J) → I j → V), N < card V ∧ D10 v` | yes |
| $W(y)$ in the class $\Theta^{-1}(y)$, continuous in $y$ | D6 (premises of D7): `Continuous W`, `D18 (W y) = Θ.symm y` | yes |
| the lists $e_j$ are pairwise disjoint | `∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))` | yes |
| (i) $\Theta(s(g)c)=g\,\Theta(c)$ | D6 (third premise of D7): `D13 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| (ii) $g$ takes the vertex $a$ of $W(y)$ to the vertex $s(g)a$ of $W(gy)$ | D6 (fourth premise of D7): `ρ g (W y a) = W (g • y) (s g a)` | yes |
| (iii) $e_{hj}=s(h)e_j$, vertex by vertex | `e (h • j) i = s h (e j (cast i))` | yes |
| (iii) in every realization $w$ the list $e_j$ is a marked face with the shape $F_j(\Theta([w]))$ | `∀ w : D15 v, ∀ j, D9 (F j (Θ (D18 w))) w (e j)`; D9 = injective list, its range is a face, injective linear map with positive factors | yes |
| (iv) in every realization a projective map that fixes each vertex is the identity | `D17 v`: each `g` with `g (1, w a) = k a • (1, w a)` for all a is a scalar map | yes |

## I006: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $\rho\in O(d)$, $\rho^2=1\ne\rho$ | `4 ≤ d`, `r : D6 d`, `r * r = 1`, `r ≠ 1` | yes |
| a polytope of dimension less than $d$ | `∀ k ≤ d, ∀ g : I → Fin k → ℝ, D4 g` | NO: dimension of the polytope of A, B: formal has k ≤ d, printed has dimension less than d |
| $A,B$ two realizations with rational coordinates | `A B : D7 g`, `∀ i a, ∃ q : ℚ, A i a = q`, the same for B | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices | `∀ N, ∃ V v …, N < card V ∧ D4 v` | yes |
| exactly two automorphisms $1$ and $s$ | `s ≠ 1 ∧ ∀ σ, D1 v v σ ↔ σ = 1 ∨ σ = s` | yes |
| exactly two classes with names | `c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂` | yes |
| disjoint lists $e$ and $s(e)$ | `∀ i, e₂ i = s (e₁ i)`, `Disjoint (range e₁) (range e₂)` | yes |
| in one class $e$, $s(e)$ are marked faces with the shapes $A$, $B$ | `∀ w, D9 w = c₁ → D3 A w e₁ ∧ D3 B w e₂` | yes |
| in the other class with the shapes $B$, $A$ | `∀ w, D9 w = c₂ → D3 B w e₁ ∧ D3 A w e₂` | yes |
| realizations $w,w'$ in the two different classes with $\rho(w_a)=w'_{s(a)}$ | `D9 w₁ = c₁ ∧ D9 w₂ = c₂ ∧ ∀ a, r (w₁ a) = w₂ (s a)` | yes |

## I007: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $T_m$, $m\ge1$ | `∀ m, 1 ≤ m →`; D8 m = `Fin m × [0,1)` with the points 0 identified | yes |
| (i) $m$ odd: no polytope of any dimension has an open subset of $\mathcal M(P)$ homeomorphic to $T_m$ | `Odd m → ∀ d V v, D3 v → ∀ U, IsOpen U → IsEmpty (U ≃ₜ D8 m)` | yes |
| In particular $\mathcal M(P)$ is never homeomorphic to $[0,1]$ | `∀ d V v, D3 v → IsEmpty (D6 v ≃ₜ Set.Icc 0 1)` | yes |
| (ii) $m$ even, each $d\ge4$, each $N$: a $d$-polytope with more than $N$ vertices and $\mathcal M(P)\cong T_m$ | `Even m → ∀ d, 4 ≤ d → ∀ N, ∃ V v, N < card V ∧ D3 v ∧ Nonempty (D6 v ≃ₜ D8 m)` | yes |
| (iii) every $m$, each $d\ge4$, each $N$: there is $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong T_m$ | `∀ d, 4 ≤ d → ∀ N, (∀ V x v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ D8 m))` | NO: part (iii), first polytope P: formal quantifies universally over V, v (∀), printed asserts that there is such a P (∃) |
| (iii) and there is $P'$ with more than $N$ vertices and $\mathcal M_0(P')\cong[0,1]$ | `∃ V v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ Set.Icc 0 1)` | yes |

## I008: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| (i) $X\subset\mathbb R^n$ non-empty, finitely many $f_i=0$ and $h_j>0$, and $k$ inequalities $g_j\ge0$, rational coefficients | `E P : Finset (MvPolynomial (Fin n) ℚ)`, `g : Fin k → MvPolynomial (Fin n) ℚ`, `X = {x \| …}`, `X.Nonempty` | yes |
| (i) each $d\ge\max(4,k+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong X$ | `max 4 (k+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ X)` | yes |
| (ii) $\mathcal K$ a complex of dimension at most $n$, $\mathcal L$ a subcomplex, $\|\mathcal K\|\ne\|\mathcal L\|$ | `D3 K`, `D3 L`, `L ⊆ K`, `∀ F ∈ K, F.card ≤ n + 1`, `D10 K ≠ D10 L` | yes |
| (ii) each $d\ge\max(4,n+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong\|\mathcal K\|-\|\mathcal L\|$ | `max 4 (n+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ D10 K \ D10 L)` | yes |
| (iii) each polytope of any dimension: $\mathcal M_0(P)$ is locally compact | `∀ d V v, D5 v → LocallyCompactSpace (D9 v)` | yes |
| (iii) homeomorphic to a bounded semialgebraic set over $\mathbb Q$ that is open in its closure | `∃ κ T, D7 T ∧ IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧ Nonempty (D9 v ≃ₜ T)`; D7 = finite union of basic sets | yes |
| (iv) a non-empty space is homeomorphic to $\mathcal M_0(P)$ for some polytope $P$ of some dimension | `∀ X [Nonempty X], (∃ d V v, D5 v ∨ Nonempty (X ≃ₜ D9 v)) ↔ …` | NO: part (iv), left side: formal has 'D5 v ∨ X homeomorphic to M_0', printed needs both (a polytope P AND X homeomorphic to M_0(P)) |
| (iv) if and only if it is homeomorphic to $\|\mathcal K\|-\|\mathcal L\|$ for a complex and a subcomplex | `∃ ι K L, D3 K ∧ D3 L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ D10 K \ D10 L)` | yes |

## I009: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ and $W(y)$ as in the theorem | `D3 ρ v s Θ W` (continuity, class, (i), (ii)) and `D12 v` (iv); the other hypotheses of the theorem are not assumed, so the formal statement is at least as general | yes |
| a projective map that is defined on $\operatorname{conv}W(y)$ | `g` a linear bijection of `ℝ × ℝ^d`, `∀ x ∈ convexHull (range (W y)), (g (1, x)).1 ≠ 0` | yes |
| takes the set of vertices of $W(y)$ onto itself | `(fun x => (g (1,x)).1⁻¹ • (g (1,x)).2) '' range (W y) = range (W y)` | yes |
| if and only if | `↔` | yes |
| it is an element $g\in G$ with $gy=y$ | `∃ h, h • y = y ∧ ∃ c ≠ 0, ∀ t x, g (t, x) = c • (t, ρ h x)` | yes |

Notation: extra brackets around `ρ h` only; same meaning.

## I010: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $G$ a finite subgroup of $O(d)$ | `4 ≤ d`, `[Finite G] (ρ : G →* D14 d)`, `Function.Injective ρ` | yes |
| $G$ acts on a non-empty basic set $S$ by basic maps | `[MulAction G S]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| (1.1) no element of $G$ that is a reflection fixes a point of $S$ | `∀ g, D12 (ρ g) → ∀ y, g • y ≠ y` | yes |
| $G$ acts on a finite set $J$, can be empty; only $1$ fixes an element | `[Finite J] [MulAction G J]`, `∀ h j, h • j = j → h = 1` | yes |
| $\Phi_j$ a polytope of dimension less than $d$ | `r j < d`, `D10 (φ j)` | yes |
| $F_j(y)$ realizations of $\Phi_j$, coordinates basic maps on $S$ | `F : (j : J) → S → D15 (φ j)`; `D4 (fun y _ => F j y i a)` for all j, i, a | yes |
| $\Phi_{hj}=\Phi_j$ | `eI`, `er` and `φ (h • j) i a = φ j (cast i) (cast a)` | yes |
| (1.2) $F_{hj}(hy)=F_j(y)$ | `F (h • j) (h • y) i a = F j y (cast i) (cast a)` | yes |
| For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, $s$, $\Theta$, $W$, $e_j$ | `∀ N, ∀ V v s Θ W e, N < card V ∧ D10 v ∧ …` | NO: conclusion: formal quantifies universally over V, v, s, Θ, W, e (∀), printed asserts that they exist (∃) |
| $W(y)$ in the class $\Theta^{-1}(y)$, continuous in $y$ | D6 (premises of D7): `Continuous W`, `D18 (W y) = Θ.symm y` | yes |
| the lists $e_j$ are pairwise disjoint | `∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))` | yes |
| (i) $\Theta(s(g)c)=g\,\Theta(c)$ | D6 (third premise of D7): `D13 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| (ii) $g$ takes the vertex $a$ of $W(y)$ to the vertex $s(g)a$ of $W(gy)$ | D6 (fourth premise of D7): `ρ g (W y a) = W (g • y) (s g a)` | yes |
| (iii) $e_{hj}=s(h)e_j$, vertex by vertex | `e (h • j) i = s h (e j (cast i))` | yes |
| (iii) in every realization $w$ the list $e_j$ is a marked face with the shape $F_j(\Theta([w]))$ | `∀ w : D15 v, ∀ j, D9 (F j (Θ (D18 w))) w (e j)`; D9 = injective list, its range is a face, injective linear map with positive factors | yes |
| (iv) in every realization a projective map that fixes each vertex is the identity | `D17 v`: each `g` with `g (1, w a) = k a • (1, w a)` for all a is a scalar map | yes |

## I011: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $4$-polytope | `v : V → Fin 4 → ℝ`, `D7 v` | yes |
| an affine reflection takes the set of vertices of a realization $w$ onto itself; the component of $[w]$ is compact | `D1 v`: `∃ w T, D4 T ∧ T '' range w = range w ∧ IsCompact (connectedComponent [w])` | yes |
| $P$ is projectively unique | `D2 v`: `∃ c, ∀ c', c' = c` | yes |
| $P$ has at most nine vertices | `Nat.card V ≤ 9` | yes |
| The product of two triangles shows that nine is attained | `∀ p q : Fin 3 → Fin 2 → ℝ, D7 p → D7 q → D7 (D3 p q) ∧ card (Fin 3 × Fin 3) = 9 ∧ D1 (D3 p q)` | yes |

## I012: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $d$-polytope, $d\ge1$ | `D6 v`; `d ≥ 1` follows from D2 T, which gives `a ≠ 0` in `ℝ^d` | yes |
| $T$ an affine reflection that takes the set of vertices of a realization $w$ onto itself | `w : D8 v`, `D2 T`, `T '' range w = range w` | yes |
| $s\in\operatorname{Aut}(P)$ the automorphism with $T(w_a)=w_{s(a)}$ | `∃! s, (∀ a, T (w a) = w (s a)) ∧ s ∈ D1 v ∧ …` | yes |
| If the connected component of $[w]$ is compact, one of the following holds | `IsCompact (connectedComponent (D10 w)) → … ∨ …` | yes |
| (i) a facet $A$ with $s(A)\ne A$ such that each vertex is in $A$ or in $s(A)$ | `∃ A, (D5 v A ∧ D5 v (s '' A) ∧ s '' A ≠ A) ∨ A ∪ s '' A = univ` | NO: alternative (i): formal has 's(A) ≠ A ∨ A ∪ s(A) = all vertices', printed needs both (AND) |
| (ii) a vertex $a$ with $s(a)\ne a$ such that each facet contains $a$ or $s(a)$ | `∃ a, s a ≠ a ∧ ∀ Z, D5 v Z → a ∈ Z ∨ s a ∈ Z` | yes |

## I013: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| (i) $X\subset\mathbb R^n$ non-empty, finitely many $f_i=0$ and $h_j>0$, and $k$ inequalities $g_j\ge0$, rational coefficients | `E P : Finset (MvPolynomial (Fin n) ℚ)`, `g : Fin k → MvPolynomial (Fin n) ℚ`, `X = {x \| …}`, `X.Nonempty` | yes |
| (i) each $d\ge\max(4,k+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong X$ | `max 4 (k+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ X)` | yes |
| (ii) $\mathcal K$ a complex of dimension at most $n$, $\mathcal L$ a subcomplex, $\|\mathcal K\|\ne\|\mathcal L\|$ | `D3 K`, `D3 L`, `L ⊆ K`, `∀ F ∈ K, F.card ≤ n + 1`, `D10 K ≠ D10 L` | yes |
| (ii) each $d\ge\max(4,n+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong\|\mathcal K\|-\|\mathcal L\|$ | `max 4 (n+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ D10 K \ D10 L)` | yes |
| (iii) each polytope of any dimension: $\mathcal M_0(P)$ is locally compact | `∀ d V v, D5 v → LocallyCompactSpace (D9 v)` | yes |
| (iii) homeomorphic to a bounded semialgebraic set over $\mathbb Q$ that is open in its closure | `∃ κ T, D7 T ∧ IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧ Nonempty (D9 v ≃ₜ T)`; D7 = finite union of basic sets | yes |
| (iv) a non-empty space is homeomorphic to $\mathcal M_0(P)$ for some polytope $P$ of some dimension | `∀ X [Nonempty X], (∃ d V v, D5 v ∧ Nonempty (X ≃ₜ D9 v)) ↔ …` | yes |
| (iv) if and only if it is homeomorphic to $\|\mathcal K\|-\|\mathcal L\|$ for a complex and a subcomplex | `∃ ι K L, D3 K ∧ D3 L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ D10 K \ D10 L)` | yes |

## I014: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $G$ finite, acts on a non-empty basic set $S$ by basic maps, $d\ge4$ | `4 ≤ d`, `[Finite G]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection | `∃ ρ : G →* D11 d, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices, an isomorphism $s$, a homeomorphism $\Theta$ | `∀ N, ∃ V v (s : G ≃* D2 v) (Θ : D14 v ≃ₜ S) (Θ₀ : …), N < card V ∧ D7 v` | yes |
| $\Theta(s(g)c)=g\,\Theta(c)$ | `∀ g w w', D10 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$ | `Θ₀ : D15 v ≃ₜ D12 G S` with `Θ₀ (D17 w) = Quot.mk _ (Θ (D16 w))` | yes |
| This is so if $G$ is isomorphic to a subgroup of $SO(d)$ | `(∃ ρ, Injective ρ ∧ ∀ g, det (ρ g) = 1) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| or of $O(d-1)$ | `(∃ ρ : G →* D11 (d - 1), Injective ρ) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| and for each finite group $G$ if $d>\|G\|$ | `Nat.card G < d → ∃ ρ, Injective ρ ∨ ∀ g, ¬D9 (ρ g)` | NO: clause for d > \|G\|: formal has 'ρ injective ∨ no reflection', printed needs both (AND) |

## I015: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $d$-polytope, $d\ge1$ | `D6 v`; `d ≥ 1` follows from D2 T, which gives `a ≠ 0` in `ℝ^d` | yes |
| $T$ an affine reflection that takes the set of vertices of a realization $w$ onto itself | `w : D8 v`, `D2 T`, `T '' range w = range w` | yes |
| $s\in\operatorname{Aut}(P)$ the automorphism with $T(w_a)=w_{s(a)}$ | `∃! s, (∀ a, T (w a) = w (s a)) ∧ s ∈ D1 v ∧ …` | yes |
| If the connected component of $[w]$ is compact, one of the following holds | `IsCompact (connectedComponent (D10 w)) → … ∨ …` | yes |
| (i) a facet $A$ with $s(A)\ne A$ such that each vertex is in $A$ or in $s(A)$ | `∃ A, D5 v A ∧ D5 v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = univ`; D5 = maximal proper face | yes |
| (ii) a vertex $a$ with $s(a)\ne a$ such that each facet contains $a$ or $s(a)$ | `∃ a, s a ≠ a ∧ ∀ Z, D5 v Z → a ∈ Z ∨ s a ∈ Z` | yes |

Notation: extra brackets around `s '' A` only; same meaning.

## I016: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $\rho\in O(d)$, $\rho^2=1\ne\rho$ | `4 ≤ d`, `r : D6 d`, `r * r = 1`, `r ≠ 1` | yes |
| a polytope of dimension less than $d$ | `∀ k < d, ∀ g : I → Fin k → ℝ, D4 g` | yes |
| $A,B$ two realizations with rational coordinates | `A B : D7 g`, `∀ i a, ∃ q : ℚ, A i a = q`, the same for B | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices | `∀ N, ∃ V v …, N < card V ∧ D4 v` | yes |
| exactly two automorphisms $1$ and $s$ | `s ≠ 1 ∧ ∀ σ, D1 v v σ ↔ σ = 1 ∨ σ = s` | yes |
| exactly two classes with names | `c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂` | yes |
| disjoint lists $e$ and $s(e)$ | `∀ i, e₂ i = s (e₁ i)`, `Disjoint (range e₁) (range e₂)` | yes |
| in one class $e$, $s(e)$ are marked faces with the shapes $A$, $B$ | `∀ w, D9 w = c₁ → D3 A w e₁ ∧ D3 B w e₂` | yes |
| in the other class with the shapes $B$, $A$ | `∀ w, D9 w = c₂ → D3 B w e₁ ∧ D3 A w e₂` | yes |
| realizations $w,w'$ in the two different classes with $\rho(w_a)=w'_{s(a)}$ | `D9 w₁ = c₁ ∧ D9 w₂ = c₂ ∧ ∀ a, r (w₁ a) = w₂ (s a)` | yes |

## I017: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $G$ finite, acts on a non-empty basic set $S$ by basic maps, $d\ge4$ | `4 ≤ d`, `[Finite G]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection | `∃ ρ : G →* D11 d, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices, an isomorphism $s$, a homeomorphism $\Theta$ | `∀ N, ∃ V v (s : G ≃* D2 v) (Θ : D14 v ≃ₜ S) (Θ₀ : …), N < card V ∧ D7 v` | yes |
| $\Theta(s(g)c)=g\,\Theta(c)$ | `∀ g w w', D10 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$ | `Θ₀ : D15 v ≃ₜ D12 G S` with `Θ₀ (D17 w) = Quot.mk _ (Θ (D16 w))` | yes |
| This is so if $G$ is isomorphic to a subgroup of $SO(d)$ | `(∃ ρ, Injective ρ ∧ ∀ g, det (ρ g) = 1) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| or of $O(d-1)$ | `(∃ ρ : G →* D11 (d - 1), Injective ρ) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| and for each finite group $G$ if $d>\|G\|$ | `Nat.card G < d → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |

Notation: writes `Fintype.card V > N` for `N < card V`; same meaning.

## I018: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $4$-polytope | `v : V → Fin 4 → ℝ`, `D7 v` | yes |
| an affine reflection takes the set of vertices of a realization $w$ onto itself; the component of $[w]$ is compact | `D1 v`: `∃ w T, D4 T ∧ T '' range w = range w ∧ IsCompact (connectedComponent [w])` | yes |
| $P$ is projectively unique | `D2 v`: `∃ c, ∀ c', c' = c` | yes |
| $P$ has at most nine vertices | `Nat.card V ≤ 9` | yes |
| The product of two triangles shows that nine is attained | `∀ p q : Fin 3 → Fin 2 → ℝ, D7 p → D7 q → D7 (D3 p q) ∧ card (Fin 3 × Fin 3) = 9 ∧ D1 (D3 p q)` | yes |

Notation: writes `9 ≥ Nat.card V` for `Nat.card V ≤ 9`; same meaning.

## I019: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $\rho\in O(d)$, $\rho^2=1\ne\rho$ | `4 ≤ d`, `r : D6 d`, `r * r = 1`, `r ≠ 1` | yes |
| a polytope of dimension less than $d$ | `∀ k < d, ∀ g : I → Fin k → ℝ, D4 g` | yes |
| $A,B$ two realizations with rational coordinates | `A B : D7 g`, `∀ i a, ∃ q : ℚ, A i a = q`, the same for B | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices | `∀ N, ∃ V v …, N < card V ∧ D4 v` | yes |
| exactly two automorphisms $1$ and $s$ | `s ≠ 1 ∧ ∀ σ, D1 v v σ ↔ σ = 1 ∨ σ = s` | yes |
| exactly two classes with names | `c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂` | yes |
| disjoint lists $e$ and $s(e)$ | `∀ i, e₂ i = s (e₁ i)`, `Disjoint (range e₁) (range e₂)` | yes |
| in one class $e$, $s(e)$ are marked faces with the shapes $A$, $B$ | `∀ w, D9 w = c₁ → D3 A w e₁ ∧ D3 B w e₂` | yes |
| in the other class with the shapes $B$, $A$ | `∀ w, D9 w = c₂ → D3 B w e₁ ∧ D3 A w e₂` | yes |
| realizations $w,w'$ in the two different classes with $\rho(w_a)=w'_{s(a)}$ | `D9 w₁ = c₁ ∧ D9 w₂ = c₂ ∧ ∀ a, r (w₁ a) = w₂ (s a)` | yes |

Notation: extra brackets around `s a` only; same meaning.

## I020: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $G$ finite, acts on a non-empty basic set $S$ by basic maps, $d\ge4$ | `4 ≤ d`, `[Finite G]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| $G$ is isomorphic to a subgroup of $O(d)$ that contains no reflection | `∃ ρ : G →* D11 d, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices, an isomorphism $s$, a homeomorphism $\Theta$ | `∀ N, ∃ V v (s : G ≃* D2 v) (Θ : D14 v ≃ₜ S) (Θ₀ : …), N < card V ∧ D7 v` | yes |
| $\Theta(s(g)c)=g\,\Theta(c)$ | `∀ g w w', D10 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| $\Theta$ induces a homeomorphism $\mathcal M_0(P)\to S/G$ | `Θ₀ : D15 v ≃ₜ D12 G S` with `Θ₀ (D17 w) = Quot.mk _ (Θ (D16 w))` | yes |
| This is so if $G$ is isomorphic to a subgroup of $SO(d)$ | `(∃ ρ, Injective ρ ∧ ∀ g, det (ρ g) = 1) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| or of $O(d-1)$ | `(∃ ρ : G →* D11 (d - 1), Injective ρ) → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |
| and for each finite group $G$ if $d>\|G\|$ | `Nat.card G < d → ∃ ρ, Injective ρ ∧ ∀ g, ¬D9 (ρ g)` | yes |

## I021: MISMATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $4$-polytope | `v : V → Fin 4 → ℝ`, `D7 v` | yes |
| an affine reflection takes the set of vertices of a realization $w$ onto itself; the component of $[w]$ is compact | `D1 v`: `∃ w T, D4 T ∧ T '' range w = range w ∧ IsCompact (connectedComponent [w])` | yes |
| $P$ is projectively unique | `D2 v`: `∃ c, ∀ c', c' = c` | yes |
| $P$ has at most nine vertices | `Nat.card V < 9` | NO: vertex bound: formal has fewer than nine vertices (< 9), printed has at most nine (≤ 9) |
| The product of two triangles shows that nine is attained | `∀ p q : Fin 3 → Fin 2 → ℝ, D7 p → D7 q → D7 (D3 p q) ∧ card (Fin 3 × Fin 3) = 9 ∧ D1 (D3 p q)` | yes |

## I022: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$ | `4 ≤ d` | yes |
| $G$ a finite subgroup of $O(d)$ | `[Group G] [Finite G] (ρ : G →* D7 d)`, `Function.Injective ρ`; D7 d = linear isometries of Euclidean space | yes |
| $k\ge1$ | `1 ≤ k` | yes |
| $k$ is even or $G$ contains no reflection | `Even k ∨ ∀ g, ¬D6 (ρ g)`; D6 = reflection in the hyperplane orthogonal to some `a ≠ 0` | yes |
| For each $N$ a $d$-polytope with more than $N$ vertices | `∀ N, ∃ V v, N < card V ∧ D4 v` | yes |
| exactly $k$ projective classes with names | `Nat.card (D9 v) = k` (finite, since `1 ≤ k`) | yes |
| an automorphism group isomorphic to $G$ | `Nonempty (G ≃* D1 v)`; D1 = permutations that keep faces in both directions | yes |

Notation: extra brackets around a binder only; same meaning.

## I023: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $d\ge4$, $G$ a finite subgroup of $O(d)$ | `4 ≤ d`, `[Finite G] (ρ : G →* D14 d)`, `Function.Injective ρ` | yes |
| $G$ acts on a non-empty basic set $S$ by basic maps | `[MulAction G S]`, `D3 S`, `S.Nonempty`, `D1 G S` | yes |
| (1.1) no element of $G$ that is a reflection fixes a point of $S$ | `∀ g, D12 (ρ g) → ∀ y, g • y ≠ y` | yes |
| $G$ acts on a finite set $J$, can be empty; only $1$ fixes an element | `[Finite J] [MulAction G J]`, `∀ h j, h • j = j → h = 1` | yes |
| $\Phi_j$ a polytope of dimension less than $d$ | `r j < d`, `D10 (φ j)` | yes |
| $F_j(y)$ realizations of $\Phi_j$, coordinates basic maps on $S$ | `F : (j : J) → S → D15 (φ j)`; `D4 (fun y _ => F j y i a)` for all j, i, a | yes |
| $\Phi_{hj}=\Phi_j$ | `eI`, `er` and `φ (h • j) i a = φ j (cast i) (cast a)` | yes |
| (1.2) $F_{hj}(hy)=F_j(y)$ | `F (h • j) (h • y) i a = F j y (cast i) (cast a)` | yes |
| For each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, $s$, $\Theta$, $W$, $e_j$ | `∀ N, ∃ V v (s : G ≃* D2 v) (Θ : D16 v ≃ₜ S) (W : S → D15 v) (e : (j : J) → I j → V), N < card V ∧ D10 v` | yes |
| $W(y)$ in the class $\Theta^{-1}(y)$, continuous in $y$ | D6 (premises of D7): `Continuous W`, `D18 (W y) = Θ.symm y` | yes |
| the lists $e_j$ are pairwise disjoint | `∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))` | yes |
| (i) $\Theta(s(g)c)=g\,\Theta(c)$ | D6 (third premise of D7): `D13 (s g) w w' → Θ [w'] = g • Θ [w]` | yes |
| (ii) $g$ takes the vertex $a$ of $W(y)$ to the vertex $s(g)a$ of $W(gy)$ | D6 (fourth premise of D7): `ρ g (W y a) = W (g • y) (s g a)` | yes |
| (iii) $e_{hj}=s(h)e_j$, vertex by vertex | `e (h • j) i = s h (e j (cast i))` | yes |
| (iii) in every realization $w$ the list $e_j$ is a marked face with the shape $F_j(\Theta([w]))$ | `∀ w : D15 v, ∀ j, D9 (F j (Θ (D18 w))) w (e j)`; D9 = injective list, its range is a face, injective linear map with positive factors | yes |
| (iv) in every realization a projective map that fixes each vertex is the identity | `D17 v`: each `g` with `g (1, w a) = k a • (1, w a)` for all a is a scalar map | yes |

Notation: writes `Fintype.card V > N` for `N < card V`; same meaning.

## I024: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ a $d$-polytope, $d\ge1$ | `D6 v`; `d ≥ 1` follows from D2 T, which gives `a ≠ 0` in `ℝ^d` | yes |
| $T$ an affine reflection that takes the set of vertices of a realization $w$ onto itself | `w : D8 v`, `D2 T`, `T '' range w = range w` | yes |
| $s\in\operatorname{Aut}(P)$ the automorphism with $T(w_a)=w_{s(a)}$ | `∃! s, (∀ a, T (w a) = w (s a)) ∧ s ∈ D1 v ∧ …` | yes |
| If the connected component of $[w]$ is compact, one of the following holds | `IsCompact (connectedComponent (D10 w)) → … ∨ …` | yes |
| (i) a facet $A$ with $s(A)\ne A$ such that each vertex is in $A$ or in $s(A)$ | `∃ A, D5 v A ∧ D5 v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = univ`; D5 = maximal proper face | yes |
| (ii) a vertex $a$ with $s(a)\ne a$ such that each facet contains $a$ or $s(a)$ | `∃ a, s a ≠ a ∧ ∀ Z, D5 v Z → a ∈ Z ∨ s a ∈ Z` | yes |

## I025: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $T_m$, $m\ge1$ | `∀ m, 1 ≤ m →`; D8 m = `Fin m × [0,1)` with the points 0 identified | yes |
| (i) $m$ odd: no polytope of any dimension has an open subset of $\mathcal M(P)$ homeomorphic to $T_m$ | `Odd m → ∀ d V v, D3 v → ∀ U, IsOpen U → IsEmpty (U ≃ₜ D8 m)` | yes |
| In particular $\mathcal M(P)$ is never homeomorphic to $[0,1]$ | `∀ d V v, D3 v → IsEmpty (D6 v ≃ₜ Set.Icc 0 1)` | yes |
| (ii) $m$ even, each $d\ge4$, each $N$: a $d$-polytope with more than $N$ vertices and $\mathcal M(P)\cong T_m$ | `Even m → ∀ d, 4 ≤ d → ∀ N, ∃ V v, N < card V ∧ D3 v ∧ Nonempty (D6 v ≃ₜ D8 m)` | yes |
| (iii) every $m$, each $d\ge4$, each $N$: there is $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong T_m$ | `∀ d, 4 ≤ d → ∀ N, (∃ V v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ D8 m))` | yes |
| (iii) and there is $P'$ with more than $N$ vertices and $\mathcal M_0(P')\cong[0,1]$ | `∃ V v, N < card V ∧ D3 v ∧ Nonempty (D7 v ≃ₜ Set.Icc 0 1)` | yes |

Notation: writes `d ≥ 4` for `4 ≤ d` in part (ii); same meaning.

## I026: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| (i) $X\subset\mathbb R^n$ non-empty, finitely many $f_i=0$ and $h_j>0$, and $k$ inequalities $g_j\ge0$, rational coefficients | `E P : Finset (MvPolynomial (Fin n) ℚ)`, `g : Fin k → MvPolynomial (Fin n) ℚ`, `X = {x \| …}`, `X.Nonempty` | yes |
| (i) each $d\ge\max(4,k+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong X$ | `max 4 (k+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ X)` | yes |
| (ii) $\mathcal K$ a complex of dimension at most $n$, $\mathcal L$ a subcomplex, $\|\mathcal K\|\ne\|\mathcal L\|$ | `D3 K`, `D3 L`, `L ⊆ K`, `∀ F ∈ K, F.card ≤ n + 1`, `D10 K ≠ D10 L` | yes |
| (ii) each $d\ge\max(4,n+1)$, each $N$: $P$ with more than $N$ vertices and $\mathcal M_0(P)\cong\|\mathcal K\|-\|\mathcal L\|$ | `max 4 (n+1) ≤ d → ∀ N, ∃ V v, N < card V ∧ D5 v ∧ Nonempty (D9 v ≃ₜ D10 K \ D10 L)` | yes |
| (iii) each polytope of any dimension: $\mathcal M_0(P)$ is locally compact | `∀ d V v, D5 v → LocallyCompactSpace (D9 v)` | yes |
| (iii) homeomorphic to a bounded semialgebraic set over $\mathbb Q$ that is open in its closure | `∃ κ T, D7 T ∧ IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧ Nonempty (D9 v ≃ₜ T)`; D7 = finite union of basic sets | yes |
| (iv) a non-empty space is homeomorphic to $\mathcal M_0(P)$ for some polytope $P$ of some dimension | `∀ X [Nonempty X], (∃ d V v, D5 v ∧ Nonempty (X ≃ₜ D9 v)) ↔ …` | yes |
| (iv) if and only if it is homeomorphic to $\|\mathcal K\|-\|\mathcal L\|$ for a complex and a subcomplex | `∃ ι K L, D3 K ∧ D3 L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ D10 K \ D10 L)` | yes |

Notation: writes `Fintype.card V > N` for `N < card V` in part (ii); same meaning.

## I027: MATCH

| Printed clause | Formal part | Agrees |
|---|---|---|
| $P$ and $W(y)$ as in the theorem | `D3 ρ v s Θ W` (continuity, class, (i), (ii)) and `D12 v` (iv); the other hypotheses of the theorem are not assumed, so the formal statement is at least as general | yes |
| a projective map that is defined on $\operatorname{conv}W(y)$ | `g` a linear bijection of `ℝ × ℝ^d`, `∀ x ∈ convexHull (range (W y)), (g (1, x)).1 ≠ 0` | yes |
| takes the set of vertices of $W(y)$ onto itself | `(fun x => (g (1,x)).1⁻¹ • (g (1,x)).2) '' range (W y) = range (W y)` | yes |
| if and only if | `↔` | yes |
| it is an element $g\in G$ with $gy=y$ | `∃ h, h • y = y ∧ ∃ c ≠ 0, ∀ t x, g (t, x) = c • (t, ρ h x)` | yes |
